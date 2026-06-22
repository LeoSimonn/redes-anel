import java.io.*;
import java.net.*;
import java.nio.charset.StandardCharsets;
import java.util.*;
import java.util.concurrent.*;
import java.util.zip.CRC32;

/*
 * ============================================================================
 *  RESUMO DAS CORREÇÕES NESTA VERSÃO (justificativas)
 * ----------------------------------------------------------------------------
 *  1. Módulo de erro estava invertido: o CRC era calculado DEPOIS de
 *     corromper a mensagem, então sempre batia e o NAK nunca acontecia. Agora o
 *     CRC é calculado sobre a mensagem ORIGINAL e a corrupção é aplicada nos
 *     bytes da mensagem MANTENDO o CRC original -> destino detecta divergência
 *     e marca NAK. (ver gerarPacoteDados / corromperMensagem / calcularCRC32)
 *
 *  2. HELLO agora é enviado em BROADCAST (e não unicast para quem
 *     descobriu), como exige o enunciado e como é necessário para interoperar
 *     com aplicações de outros grupos. (ver case "10")
 *
 *  3. Retransmissão por NAK na origem: a mensagem agora é
 *     retransmitida APENAS UMA VEZ, com o texto ORIGINAL SEM ERRO, trocando
 *     NAK por maquinainexistente na próxima passagem do token. Se vier NAK de
 *     novo, a mensagem é descartada. (ver flags forcarSemErro/jaRetransmitiu)
 *
 *  4. O timer do controlador agora é reiniciado no momento em que o
 *     token é repassado adiante, e o config recomendado usa timeout > volta
 *     completa do anel, evitando falsos timeouts. (ver enviarTokenParaSucessor)
 *
 *  5. Acesso à fila de mensagens e ao mapa da rede agora é
 *     sincronizado (eram coleções não thread-safe usadas por 3 threads).
 *
 *  6. O processamento do turno do token (que dorme N segundos) foi
 *     movido para um executor de thread única, para NÃO bloquear a thread que
 *     recebe pacotes. (ver tokenExecutor)
 *
 *  7. Mitigado o caso de uma máquina alfabeticamente menor
 *     entrar depois e gerar um segundo token: só gera token inicial quem ainda
 *     não viu nenhum token circulando. (ver tokenJaCirculou)
 *
 *  8. CRC32 passou a usar charset UTF-8 explícito.
 *
 *  Observação: o config tem uma linha extra de IP (2ª linha) em relação ao
 *  formato oficial de 5 linhas do enunciado. Isso é uma escolha prática para
 *  funcionar em máquinas com várias interfaces de rede e deve ser documentada
 *  no relatório.
 * ============================================================================
 */
public class TokenRingNode {
    // ---------------- Variáveis de Configuração ----------------
    private static String meuApelido;
    private static int tempoDelaySeconds;
    private static int probabilidadeErro;
    private static double timeoutTokenSecs;
    private static double tempoMinimoTokensSecs;
    private static final int PORTA = 6000;
    private static String meuIp;
    private static InetAddress ENDERECO_BROADCAST; // (2) endereço de broadcast

    // ---------------- Topologia em Anel ----------------
    private static final TreeMap<String, InetAddress> rede = new TreeMap<>();
    private static volatile String apelidoSucessor = null;
    private static volatile InetAddress ipSucessor = null;

    // ---------------- Estruturas de Dados ----------------
    private static final Queue<MensagemFila> filaMensagens = new LinkedList<>();
    private static DatagramSocket socket;

    // (6) Executor de thread única: serializa os turnos do token e libera a
    // thread de recepção (que antes ficava bloqueada no Thread.sleep).
    private static final ExecutorService tokenExecutor = Executors.newSingleThreadExecutor();

    // ---------------- Controle de Token ----------------
    private static volatile boolean souControladorToken = false;
    private static volatile boolean descartarProximoToken = false; // retirada manual (comando R)
    private static volatile boolean tokenJaCirculou = false;       // (7) já vi algum token?
    private static volatile long ultimoTempoRecebimentoToken = System.currentTimeMillis();

    public static void main(String[] args) {
        try {
            carregarConfiguracao();
            ENDERECO_BROADCAST = InetAddress.getByName("255.255.255.255");
            socket = new DatagramSocket(PORTA);
            socket.setBroadcast(true);

            // Inicia thread para receber pacotes
            new Thread(TokenRingNode::escutarRede).start();

            // Adiciona a si mesmo na rede
            synchronized (rede) {
                rede.put(meuApelido, InetAddress.getByName(meuIp));
            }
            System.out.println("[INICIO] Iniciando Nó " + meuApelido + " | Esperando formar anel...");

            // Envia DISCOVER em broadcast (formato: 10:<apelido>:<ip>)
            String discoverMsg = "10:" + meuApelido + ":" + meuIp;
            enviarPacote(discoverMsg, ENDERECO_BROADCAST);

            // Inicia interface do usuário
            interfaceUsuario();

        } catch (Exception e) {
            System.err.println("Erro na inicialização: " + e.getMessage());
        }
    }

    private static void carregarConfiguracao() throws IOException {
        BufferedReader reader = new BufferedReader(new FileReader("config.txt"));
        meuApelido = reader.readLine().trim();
        meuIp = reader.readLine().trim(); // IP da máquina (2ª linha — extensão prática do formato)
        tempoDelaySeconds = Integer.parseInt(reader.readLine().trim());
        probabilidadeErro = Integer.parseInt(reader.readLine().trim());
        timeoutTokenSecs = Double.parseDouble(reader.readLine().trim().replace(",", "."));
        tempoMinimoTokensSecs = Double.parseDouble(reader.readLine().trim().replace(",", "."));
        reader.close();
    }

    private static void atualizarSucessor() {
        synchronized (rede) {
            if (rede.size() < 2) return;

            List<String> apelidos = new ArrayList<>(rede.keySet());
            int meuIndex = apelidos.indexOf(meuApelido);
            int nextIndex = (meuIndex + 1) % apelidos.size();
            apelidoSucessor = apelidos.get(nextIndex);
            ipSucessor = rede.get(apelidoSucessor);
            System.out.println("[SUCESSOR] " + apelidoSucessor);

            // (7) A primeira máquina (índice 0) gera o token inicial e vira controladora,
            // mas SOMENTE se ainda não houver token circulando. Isso evita que uma
            // máquina que entra depois e é alfabeticamente menor gere um 2º token.
            if (meuIndex == 0 && !souControladorToken && !tokenJaCirculou) {
                System.out.println("[SISTEMA] Sou a primeira máquina do anel. Gerando o token inicial...");
                souControladorToken = true;
                ultimoTempoRecebimentoToken = System.currentTimeMillis();
                iniciarWatchdogToken();
                tokenExecutor.submit(TokenRingNode::processarTurnoToken);
            }
        }
    }

    private static void iniciarWatchdogToken() {
        new Thread(() -> {
            while (souControladorToken) {
                try {
                    Thread.sleep(1000);
                    long diff = System.currentTimeMillis() - ultimoTempoRecebimentoToken;

                    // Problema 1 do enunciado: TOKEN PERDIDO (timeout)
                    if (diff > (long) (timeoutTokenSecs * 1000)) {
                        System.out.println("[CONTROLE-FALHA] Timeout do token (" + diff + "ms). Token perdido! Gerando um novo...");
                        ultimoTempoRecebimentoToken = System.currentTimeMillis();
                        tokenExecutor.submit(TokenRingNode::processarTurnoToken);
                    }
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                }
            }
        }).start();
    }

    private static void escutarRede() {
        try {
            byte[] buffer = new byte[2048];
            while (true) {
                DatagramPacket pct = new DatagramPacket(buffer, buffer.length);
                socket.receive(pct);

                String dadosRecebidos = new String(pct.getData(), 0, pct.getLength(), StandardCharsets.UTF_8);
                String[] partes = dadosRecebidos.split(":");
                String codigo = partes[0];
                System.out.println("[RECEBIDO] " + dadosRecebidos);

                switch (codigo) {
                    case "10": // DISCOVER
                        String origemDesc = partes[1];
                        InetAddress ipDesc = InetAddress.getByName(partes[2]);
                        if (!origemDesc.equals(meuApelido)) {
                            synchronized (rede) { rede.put(origemDesc, ipDesc); }
                            atualizarSucessor();
                            // (2) Responde HELLO em BROADCAST, conforme o enunciado
                            System.out.println("[HELLO] Respondendo DISCOVER de " + origemDesc + " com HELLO (broadcast).");
                            enviarPacote("20:" + meuApelido + ":" + meuIp, ENDERECO_BROADCAST);
                        }
                        break;

                    case "20": // HELLO
                        String origemHello = partes[1];
                        InetAddress ipHello = InetAddress.getByName(partes[2]);
                        if (!origemHello.equals(meuApelido)) {
                            synchronized (rede) { rede.put(origemHello, ipHello); }
                            atualizarSucessor();
                        }
                        break;

                    case "1000": // TOKEN
                        tokenJaCirculou = true; // (7)

                        if (descartarProximoToken) {
                            System.out.println("[MANUAL] Token recebido e removido da rede propositalmente.");
                            descartarProximoToken = false;
                            break;
                        }

                        if (souControladorToken) {
                            long agora = System.currentTimeMillis();
                            long tempoDesdeUltimo = agora - ultimoTempoRecebimentoToken;

                            // Problema 2 do enunciado: MÚLTIPLOS TOKENS (chegou rápido demais)
                            if (tempoDesdeUltimo < (long) (tempoMinimoTokensSecs * 1000)) {
                                System.out.println("[CONTROLE-FALHA] Token chegou rápido demais (" + tempoDesdeUltimo + "ms). Há múltiplos tokens! Removendo este excedente.");
                                break; // Descarta este token e não repassa
                            }
                            ultimoTempoRecebimentoToken = agora;
                        }

                        if (apelidoSucessor != null) {
                            System.out.println("[TOKEN] Recebido. Analisando fila...");
                            // (6) processa fora da thread de recepção
                            tokenExecutor.submit(TokenRingNode::processarTurnoToken);
                        }
                        break;

                    case "2000": // DADOS
                        processarPacoteDados(dadosRecebidos);
                        break;
                }
            }
        } catch (Exception e) {
            e.printStackTrace();
        }
    }

    private static void processarTurnoToken() {
        try {
            Thread.sleep(tempoDelaySeconds * 1000L);

            MensagemFila msg;
            synchronized (filaMensagens) {
                msg = filaMensagens.peek(); // peek: só remove após retorno com ACK/inexistente
            }

            if (msg == null) {
                // Fila vazia: apenas repassa o token
                enviarTokenParaSucessor();
            } else {
                // Há mensagem: envia o dado. O token só seguirá quando o dado retornar à origem.
                String pacote = gerarPacoteDados(msg);
                System.out.println("[ENVIO] Enviando dado para " + apelidoSucessor + " | Destino: " + msg.destino);
                enviarPacote(pacote, ipSucessor);
            }
        } catch (Exception e) {
            e.printStackTrace();
        }
    }

    // (4) Centraliza o repasse do token e reinicia o timer do controlador no
    // momento em que o token sai daqui — referência correta para o timeout.
    private static void enviarTokenParaSucessor() {
        try {
            if (souControladorToken) {
                ultimoTempoRecebimentoToken = System.currentTimeMillis();
            }
            System.out.println("-> Repassando token para " + apelidoSucessor);
            enviarPacote("1000", ipSucessor);
        } catch (Exception e) {
            e.printStackTrace();
        }
    }

    private static void processarPacoteDados(String pacoteCompleto) throws Exception {
        String[] p = pacoteCompleto.split(":", 6); // limita a 6 -> a mensagem pode conter ':'
        String origem = p[1];
        String destino = p[2];
        String controle = p[3];
        long crcRecebido = Long.parseLong(p[4]);
        String mensagem = p[5];

        // ---------------- NA ORIGEM: o pacote deu a volta no anel ----------------
        if (origem.equals(meuApelido)) {
            System.out.println("[RETORNO] Pacote retornou à origem. Status: " + controle);

            if (controle.equals("ACK")) {
                System.out.println("[ACK] Mensagem entregue corretamente. Removendo da fila.");
                synchronized (filaMensagens) { filaMensagens.poll(); }

            } else if (controle.equals("maquinainexistente")) {
                if (!destino.equals("BROADCAST")) {
                    System.out.println("[AVISO] Máquina " + destino + " inexistente/desligada. Removendo da fila.");
                } else {
                    System.out.println("[BROADCAST] Pacote percorreu todo o anel. Removendo da fila.");
                }
                synchronized (filaMensagens) { filaMensagens.poll(); }

            } else if (controle.equals("NAK")) {
                // (3) Retransmite APENAS UMA VEZ, com a mensagem original e sem erro.
                synchronized (filaMensagens) {
                    MensagemFila head = filaMensagens.peek();
                    if (head != null && head.jaRetransmitiu) {
                        System.out.println("[RETRANSMISSÃO] NAK novamente após a retransmissão. A mensagem só é retransmitida uma vez; descartando.");
                        filaMensagens.poll();
                    } else if (head != null) {
                        head.forcarSemErro = true; // próxima geração não injeta erro
                        System.out.println("[RETRANSMISSÃO] Erro de CRC (NAK). A mensagem original (sem erro) será retransmitida na próxima passagem do token.");
                    }
                }
            }

            enviarTokenParaSucessor(); // após tratar o retorno, o token segue
            return;
        }

        // ---------------- NO DESTINO (ou BROADCAST) ----------------
        if (destino.equals(meuApelido) || destino.equals("BROADCAST")) {
            System.out.println(">>> MENSAGEM de " + origem + ": " + mensagem);

            if (destino.equals(meuApelido)) {
                // Recalcula o CRC sobre a mensagem RECEBIDA e compara com o CRC recebido
                long crcCalculado = calcularCRC32(mensagem);
                if (crcCalculado == crcRecebido) {
                    controle = "ACK";
                    System.out.println("[CRC] OK -> marcando ACK.");
                } else {
                    controle = "NAK";
                    System.out.println("[CRC] Falha (recebido " + crcRecebido + ", calculado " + crcCalculado + ") -> marcando NAK.");
                }
            }
            // BROADCAST: mantém 'maquinainexistente' (conforme o enunciado).
        }

        // Repassa o pacote para a próxima máquina do anel
        String pacoteRepasse = "2000:" + origem + ":" + destino + ":" + controle + ":" + crcRecebido + ":" + mensagem;
        enviarPacote(pacoteRepasse, ipSucessor);
    }

    private static String gerarPacoteDados(MensagemFila msg) {
        String original = msg.texto;

        // (1) CRC calculado sobre a mensagem ORIGINAL e CORRETA
        long crc = calcularCRC32(original);

        String mensagemEnviada = original;
        boolean injetar = !msg.forcarSemErro && (new Random().nextInt(100) < probabilidadeErro);
        if (injetar) {
            // (1) Corrompe os dados MANTENDO o CRC original -> destino detecta erro (NAK)
            mensagemEnviada = corromperMensagem(original);
            System.out.println("[FALHA] Módulo de inserção de falhas: erro inserido artificialmente na mensagem.");
        }

        if (msg.forcarSemErro) {
            // (3) Esta é a retransmissão garantida sem erro exigida após um NAK
            msg.forcarSemErro = false;
            msg.jaRetransmitiu = true;
            System.out.println("[RETRANSMISSÃO] Reenviando a mensagem original sem erro.");
        }

        return "2000:" + meuApelido + ":" + msg.destino + ":maquinainexistente:" + crc + ":" + mensagemEnviada;
    }

    // (1) Inverte 1 bit de um caractere da mensagem para simular um erro de
    // transmissão. O CRC enviado é o da mensagem original, então o destino,
    // ao recalcular, encontrará divergência e marcará NAK.
    private static String corromperMensagem(String msg) {
        if (msg.isEmpty()) return "?";
        char[] caracteres = msg.toCharArray();
        int idx = new Random().nextInt(caracteres.length);
        caracteres[idx] = (char) (caracteres[idx] ^ 0x01);
        return new String(caracteres);
    }

    private static void interfaceUsuario() {
        Scanner scanner = new Scanner(System.in);
        System.out.println("\nComandos disponíveis:");
        System.out.println("- Enviar Msg: <DESTINO> <MENSAGEM> (Ex: C Olá, mundo)");
        System.out.println("- Enviar p/ todos: BROADCAST <MENSAGEM>");
        System.out.println("- Retirar token do anel: R (remove o próximo token que chegar)");
        System.out.println("- Injetar token forçado: G (gera um token novo)");

        while (true) {
            String entrada = scanner.nextLine();

            if (entrada.equalsIgnoreCase("R")) {
                descartarProximoToken = true;
                System.out.println("[AÇÃO] O próximo token a chegar será removido do anel.");

            } else if (entrada.equalsIgnoreCase("G")) {
                if (apelidoSucessor == null) {
                    System.out.println("[ERRO] Você está sozinho na rede. Abra outras máquinas primeiro!");
                } else {
                    System.out.println("[AÇÃO] Gerando um novo token manualmente...");
                    try {
                        enviarPacote("1000", ipSucessor);
                    } catch (Exception e) { /* ignora */ }
                }

            } else {
                String[] partes = entrada.split(" ", 2);
                if (partes.length == 2) {
                    String dest = partes[0].toUpperCase();

                    if (apelidoSucessor == null) {
                        System.out.println("[AVISO] O anel ainda não foi formado. Inicie outras máquinas antes de enviar mensagens!");
                        continue;
                    }

                    if (!dest.equals("BROADCAST") && !rede.containsKey(dest)) {
                        System.out.println("[ALERTA LOCAL] A máquina '" + dest + "' não está mapeada no anel no momento.");
                        System.out.println("A mensagem será enviada mesmo assim para cumprir o protocolo de maquinainexistente.");
                    }

                    synchronized (filaMensagens) {
                        if (filaMensagens.size() < 10) {
                            filaMensagens.add(new MensagemFila(dest, partes[1]));
                            System.out.println("[FILA] (" + filaMensagens.size() + "/10) aguardando o token.");
                        } else {
                            System.out.println("[FILA] Erro: Fila cheia!");
                        }
                    }
                } else {
                    System.out.println("[ERRO] Formato inválido. Use: <DESTINO> <MENSAGEM>");
                }
            }
        }
    }

    private static void enviarPacote(String dados, InetAddress ip) throws Exception {
        System.out.println("[ENVIADO] " + dados + " -> " + ip);
        if (ip != null) {
            byte[] buffer = dados.getBytes(StandardCharsets.UTF_8);
            DatagramPacket pct = new DatagramPacket(buffer, buffer.length, ip, PORTA);
            socket.send(pct);
        }
    }

    // (8) CRC32 padrão com charset UTF-8 explícito (para interoperar com outros grupos)
    private static long calcularCRC32(String input) {
        CRC32 crc = new CRC32();
        crc.update(input.getBytes(StandardCharsets.UTF_8));
        return crc.getValue();
    }

    static class MensagemFila {
        String destino;
        String texto;
        boolean forcarSemErro = false;  // (3) após NAK, força retransmissão sem erro
        boolean jaRetransmitiu = false; // (3) garante retransmissão única

        MensagemFila(String destino, String texto) {
            this.destino = destino;
            this.texto = texto;
        }
    }
}
