import socket, sys, json, struct, threading, os, random, math, time
from typing import List, Tuple, Dict

# -------------------------
# Utilities: framed JSON messages
# -------------------------
def send_json(sock: socket.socket, obj: dict):
    b = json.dumps(obj).encode()
    sock.sendall(len(b).to_bytes(4, "big") + b)

def recv_json(sock: socket.socket):
    raw = recv_all(sock, 4)
    if not raw:
        return None
    l = int.from_bytes(raw, "big")
    data = recv_all(sock, l)
    if not data:
        return None
    return json.loads(data.decode())

def recv_all(sock: socket.socket, n: int):
    data = bytearray()
    while len(data) < n:
        try:
            part = sock.recv(n - len(data))
        except:
            return None
        if not part:
            return None
        data.extend(part)
    return bytes(data)

# -------------------------
# Helper: get local IP of active interface (no user input)
# -------------------------
def get_local_ip():
    """Return the local IP address for the active outbound interface."""
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        # doesn't actually send data; used to determine outbound interface IP
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
    except Exception:
        ip = "127.0.0.1"
    finally:
        s.close()
    return ip

# -------------------------
# RSA from scratch
# -------------------------
def is_probable_prime(n:int, k:int=8)->bool:
    if n < 2:
        return False
    small_primes = [2,3,5,7,11,13,17,19,23,29]
    for p in small_primes:
        if n % p == 0:
            return n == p
    d = n-1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for _ in range(k):
        a = random.randrange(2, n-1)
        x = pow(a, d, n)
        if x == 1 or x == n-1:
            continue
        for __ in range(s-1):
            x = (x*x) % n
            if x == n-1:
                break
        else:
            return False
    return True

def gen_prime(bits:int)->int:
    while True:
        candidate = random.getrandbits(bits) | (1 << (bits-1)) | 1
        if is_probable_prime(candidate):
            return candidate

def egcd(a:int,b:int):
    if b==0:
        return (a,1,0)
    g,x1,y1 = egcd(b, a%b)
    return (g, y1, x1 - (a//b)*y1)

def modinv(a:int,m:int):
    g,x,y = egcd(a,m)
    if g != 1:
        raise ValueError("no inverse")
    return x % m

def rsa_generate(bits:int=512) -> Tuple[Tuple[int,int], Tuple[int,int]]:
    p = gen_prime(bits//2)
    q = gen_prime(bits//2)
    while q == p:
        q = gen_prime(bits//2)
    n = p * q
    phi = (p-1)*(q-1)
    e = 65537
    if math.gcd(e, phi) != 1:
        e = 3
        while math.gcd(e, phi) != 1:
            e += 2
    d = modinv(e, phi)
    return (n,e), (n,d)

def rsa_encrypt_bytes(msg: bytes, pubkey: Tuple[int,int]) -> int:
    n,e = pubkey
    m_int = int.from_bytes(msg, "big")
    if m_int >= n:
        raise ValueError("Message too large for modulus")
    return pow(m_int, e, n)

def rsa_decrypt_int(c: int, privkey: Tuple[int,int]) -> bytes:
    n,d = privkey
    m_int = pow(c, d, n)
    length = (m_int.bit_length() + 7) // 8
    if length == 0:
        length = 1
    return m_int.to_bytes(length, "big")

# -------------------------
# DES implementation (ECB) - from user's code (compact)
# -------------------------
IP = [
    58,50,42,34,26,18,10,2,
    60,52,44,36,28,20,12,4,
    62,54,46,38,30,22,14,6,
    64,56,48,40,32,24,16,8,
    57,49,41,33,25,17,9,1,
    59,51,43,35,27,19,11,3,
    61,53,45,37,29,21,13,5,
    63,55,47,39,31,23,15,7
]
FP = [
    40,8,48,16,56,24,64,32,
    39,7,47,15,55,23,63,31,
    38,6,46,14,54,22,62,30,
    37,5,45,13,53,21,61,29,
    36,4,44,12,52,20,60,28,
    35,3,43,11,51,19,59,27,
    34,2,42,10,50,18,58,26,
    33,1,41,9,49,17,57,25
]
E = [
    32,1,2,3,4,5,
    4,5,6,7,8,9,
    8,9,10,11,12,13,
    12,13,14,15,16,17,
    16,17,18,19,20,21,
    20,21,22,23,24,25,
    24,25,26,27,28,29,
    28,29,30,31,32,1
]
S_BOX = [
    [
        [14,4,13,1,2,15,11,8,3,10,6,12,5,9,0,7],
        [0,15,7,4,14,2,13,1,10,6,12,11,9,5,3,8],
        [4,1,14,8,13,6,2,11,15,12,9,7,3,10,5,0],
        [15,12,8,2,4,9,1,7,5,11,3,14,10,0,6,13]
    ],
    [
        [15,1,8,14,6,11,3,4,9,7,2,13,12,0,5,10],
        [3,13,4,7,15,2,8,14,12,0,1,10,6,9,11,5],
        [0,14,7,11,10,4,13,1,5,8,12,6,9,3,2,15],
        [13,8,10,1,3,15,4,2,11,6,7,12,0,5,14,9]
    ],
    [
        [10,0,9,14,6,3,15,5,1,13,12,7,11,4,2,8],
        [13,7,0,9,3,4,6,10,2,8,5,14,12,11,15,1],
        [13,6,4,9,8,15,3,0,11,1,2,12,5,10,14,7],
        [1,10,13,0,6,9,8,7,4,15,14,3,11,5,2,12]
    ],
    [
        [7,13,14,3,0,6,9,10,1,2,8,5,11,12,4,15],
        [13,8,11,5,6,15,0,3,4,7,2,12,1,10,14,9],
        [10,6,9,0,12,11,7,13,15,1,3,14,5,2,8,4],
        [3,15,0,6,10,1,13,8,9,4,5,11,12,7,2,14]
    ],
    [
        [2,12,4,1,7,10,11,6,8,5,3,15,13,0,14,9],
        [14,11,2,12,4,7,13,1,5,0,15,10,3,9,8,6],
        [4,2,1,11,10,13,7,8,15,9,12,5,6,3,0,14],
        [11,8,12,7,1,14,2,13,6,15,0,9,10,4,5,3]
    ],
    [
        [12,1,10,15,9,2,6,8,0,13,3,4,14,7,5,11],
        [10,15,4,2,7,12,9,5,6,1,13,14,0,11,3,8],
        [9,14,15,5,2,8,12,3,7,0,4,10,1,13,11,6],
        [4,3,2,12,9,5,15,10,11,14,1,7,6,0,8,13]
    ],
    [
        [4,11,2,14,15,0,8,13,3,12,9,7,5,10,6,1],
        [13,0,11,7,4,9,1,10,14,3,5,12,2,15,8,6],
        [1,4,11,13,12,3,7,14,10,15,6,8,0,5,9,2],
        [6,11,13,8,1,4,10,7,9,5,0,15,14,2,3,12]
    ],
    [
        [13,2,8,4,6,15,11,1,10,9,3,14,5,0,12,7],
        [1,15,13,8,10,3,7,4,12,5,6,11,0,14,9,2],
        [7,11,4,1,9,12,14,2,0,6,10,13,15,3,5,8],
        [2,1,14,7,4,10,8,13,15,12,9,0,3,5,6,11]
    ]
]
P = [
    16,7,20,21,29,12,28,17,
    1,15,23,26,5,18,31,10,
    2,8,24,14,32,27,3,9,
    19,13,30,6,22,11,4,25
]
PC1 = [
    57,49,41,33,25,17,9,
    1,58,50,42,34,26,18,
    10,2,59,51,43,35,27,
    19,11,3,60,52,44,36,
    63,55,47,39,31,23,15,
    7,62,54,46,38,30,22,
    14,6,61,53,45,37,29,
    21,13,5,28,20,12,4
]
PC2 = [
    14,17,11,24,1,5,3,28,15,6,21,10,
    23,19,12,4,26,8,16,7,27,20,13,2,
    41,52,31,37,47,55,30,40,51,45,33,48,
    44,49,39,56,34,53,46,42,50,36,29,32
]
SHIFTS = [1,1,2,2,2,2,2,2,1,2,2,2,2,2,2,1]

def bytes_to_bits(data: bytes) -> List[int]:
    bits = []
    for b in data:
        for i in reversed(range(8)):
            bits.append((b >> i) & 1)
    return bits

def bits_to_bytes(bits: List[int]) -> bytes:
    assert len(bits) % 8 == 0
    out = bytearray()
    for i in range(0, len(bits), 8):
        val = 0
        for j in range(8):
            val = (val << 1) | bits[i+j]
        out.append(val)
    return bytes(out)

def permute(bits: List[int], table: List[int]) -> List[int]:
    return [bits[i-1] for i in table]

def left_rotate(lst: List[int], n: int) -> List[int]:
    n %= len(lst)
    return lst[n:] + lst[:n]

def generate_subkeys(key8: bytes) -> List[List[int]]:
    key_bits = bytes_to_bits(key8)
    permuted = permute(key_bits, PC1)
    C = permuted[:28]
    D = permuted[28:]
    subkeys = []
    for shift in SHIFTS:
        C = left_rotate(C, shift)
        D = left_rotate(D, shift)
        CD = C + D
        subkeys.append(permute(CD, PC2))
    return subkeys

def feistel(R: List[int], K: List[int]) -> List[int]:
    ER = permute(R, E)
    xor_res = [a ^ b for a,b in zip(ER, K)]
    s_out = []
    for i in range(8):
        block6 = xor_res[i*6:(i+1)*6]
        row = (block6[0] << 1) | block6[5]
        col = (block6[1] << 3) | (block6[2] << 2) | (block6[3] << 1) | block6[4]
        val = S_BOX[i][row][col]
        for j in reversed(range(4)):
            s_out.append((val >> j) & 1)
    return permute(s_out, P)

def des_block_encrypt(block8: bytes, subkeys: List[List[int]]) -> bytes:
    bits = bytes_to_bits(block8)
    bits = permute(bits, IP)
    L = bits[:32]
    R = bits[32:]
    for i in range(16):
        f_out = feistel(R, subkeys[i])
        L, R = R, [l ^ f for l,f in zip(L, f_out)]
    preoutput = R + L
    cipher_bits = permute(preoutput, FP)
    return bits_to_bytes(cipher_bits)

def des_block_decrypt(block8: bytes, subkeys: List[List[int]]) -> bytes:
    return des_block_encrypt(block8, list(reversed(subkeys)))

def pkcs7_pad(data: bytes, block_size: int = 8) -> bytes:
    pad_len = block_size - (len(data) % block_size)
    if pad_len == 0:
        pad_len = block_size
    return data + bytes([pad_len])*pad_len

def pkcs7_unpad(data: bytes, block_size: int = 8) -> bytes:
    if not data or len(data) % block_size != 0:
        raise ValueError("Invalid padded data length")
    pad_len = data[-1]
    if pad_len < 1 or pad_len > block_size:
        raise ValueError("Invalid padding")
    if data[-pad_len:] != bytes([pad_len])*pad_len:
        raise ValueError("Invalid padding bytes")
    return data[:-pad_len]

def des_encrypt_ecb(plaintext: bytes, key8: bytes) -> bytes:
    subkeys = generate_subkeys(key8)
    padded = pkcs7_pad(plaintext, 8)
    out = bytearray()
    for i in range(0, len(padded), 8):
        out += des_block_encrypt(padded[i:i+8], subkeys)
    return bytes(out)

def des_decrypt_ecb(ciphertext: bytes, key8: bytes) -> bytes:
    if len(ciphertext) % 8 != 0:
        raise ValueError("Ciphertext length must be multiple of 8")
    subkeys = generate_subkeys(key8)
    out = bytearray()
    for i in range(0, len(ciphertext), 8):
        out += des_block_decrypt(ciphertext[i:i+8], subkeys)
    return pkcs7_unpad(bytes(out), 8)

# -------------------------
# Server: directory + forwarder
# -------------------------
def run_server(host="0.0.0.0", port=50000):
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    # bind to all interfaces so clients can connect (0.0.0.0)
    s.bind((host, port))
    s.listen(5)

    # detect local IP and display to user (important: show user which IP to connect)
    local_ip = get_local_ip()
    print(f"[SERVER] listening on {host}:{port}")
    print(f"[SERVER] connect clients to -> {local_ip}:{port}")
    clients = {}  # name -> (conn, (n,e))
    lock = threading.Lock()

    def broadcast_directory():
        with lock:
            directory = {name: {"n": str(k[1][0]), "e": str(k[1][1])} for name,k in clients.items()}
            for name,(conn,_pk) in list(clients.items()):
                try:
                    send_json(conn, {"type":"directory", "you":name, "directory": directory})
                except:
                    pass

    def handle_client(conn, addr):
        name = None
        try:
            while True:
                msg = recv_json(conn)
                if msg is None:
                    break
                t = msg.get("type")
                if t == "register":
                    name = msg.get("name")
                    n = int(msg.get("n"))
                    e = int(msg.get("e"))
                    with lock:
                        clients[name] = (conn, (n,e))
                        print(f"[SERVER] registered {name} from {addr}")
                    broadcast_directory()
                elif t == "send_key":
                    to = msg.get("to")
                    cipher = msg.get("cipher")
                    sender = msg.get("from")
                    with lock:
                        if to in clients:
                            to_conn = clients[to][0]
                            send_json(to_conn, {"type":"recv_key", "from": sender, "cipher": cipher})
                            send_json(conn, {"type":"ok", "message": f"forwarded to {to}"})
                            print(f"[SERVER] forwarded DES-key ciphertext from {sender} to {to}")
                        else:
                            send_json(conn, {"type":"error", "message": f"{to} not online"})
                elif t == "msg":
                    to = msg.get("to")
                    payload = msg.get("payload")
                    sender = msg.get("from")
                    with lock:
                        if to in clients:
                            to_conn = clients[to][0]
                            send_json(to_conn, {"type":"msg", "from": sender, "payload": payload})
                        else:
                            send_json(conn, {"type":"error", "message": f"{to} not online"})
                elif t == "exit":
                    # client requested disconnect
                    break
                else:
                    send_json(conn, {"type":"error", "message":"unknown type"})
        except Exception as e:
            print("[SERVER] exception:", e)
        finally:
            with lock:
                if name and name in clients and clients[name][0] == conn:
                    del clients[name]
                    print(f"[SERVER] removed {name}")
                    broadcast_directory()
            try:
                conn.close()
            except:
                pass

    try:
        while True:
            conn, addr = s.accept()
            threading.Thread(target=handle_client, args=(conn, addr), daemon=True).start()
    except KeyboardInterrupt:
        print("[SERVER] shutting down (Ctrl+C pressed). Notifying clients...")
        with lock:
            for nm,(c,_k) in list(clients.items()):
                try:
                    send_json(c, {"type":"server_shutdown", "message":"server shutting down"})
                    c.close()
                except:
                    pass
    finally:
        s.close()

# -------------------------
# Client
# -------------------------
def run_client(server_addr, server_port):
    print("[CLIENT] Generating RSA keypair (this may take a few seconds)...")
    bits_s = input("Enter RSA bits (Enter for 512): ").strip()
    bits = 512 if bits_s == "" else int(bits_s)
    pub, priv = rsa_generate(bits)
    n,e = pub
    print("[CLIENT] RSA keypair generated.")
    name = input("Enter client name (unique): ").strip()
    if not name:
        print("Name required"); return

    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        s.connect((server_addr, server_port))
    except Exception as ex:
        print("Failed to connect to server:", ex)
        return
    print(f"[CLIENT] connected to server {server_addr}:{server_port}")

    # per-peer DES keys storage (peer_name -> bytes or None)
    des_keys: Dict[str, bytes] = {}
    known_directory = {}

    stop = threading.Event()

    def receiver():
        nonlocal known_directory
        while not stop.is_set():
            msg = recv_json(s)
            if msg is None:
                print("\n[CLIENT] Disconnected from server.")
                stop.set()
                break
            t = msg.get("type")
            if t == "directory":
                known_directory = msg.get("directory", {})
                print("\n[CLIENT] Directory updated:")
                for nm,kv in known_directory.items():
                    print(f" - {nm}  e={kv['e']}  n(first40)={kv['n'][:40]}...")
                print("")
            elif t == "recv_key":
                frm = msg.get("from")
                cipher_str = msg.get("cipher")
                c_int = int(cipher_str)
                try:
                    key_bytes = rsa_decrypt_int(c_int, priv)
                    # store key under sender
                    des_keys[frm] = key_bytes
                    print(f"\n[CLIENT] Received DES key from {frm}: {key_bytes.hex()}")
                    print("You can now chat with", frm)
                except Exception as ex:
                    print("Failed to RSA-decrypt received key:", ex)
            elif t == "msg":
                frm = msg.get("from")
                payload = msg.get("payload")  # hex string
                if frm not in des_keys:
                    print(f"\n[CLIENT] Received message from {frm} but no DES key known. Can't decrypt.")
                else:
                    try:
                        cipher_bytes = bytes.fromhex(payload)
                        plain = des_decrypt_ecb(cipher_bytes, des_keys[frm])
                        print(f"\n[{frm}] {plain.decode(errors='ignore')}")
                    except Exception as ex:
                        print(f"\n[CLIENT] Failed to decrypt msg from {frm}:", ex)
            elif t == "ok":
                print("[SERVER] OK:", msg.get("message"))
            elif t == "error":
                print("[SERVER] ERROR:", msg.get("message"))
            elif t == "server_shutdown":
                print("\n[SERVER] is shutting down:", msg.get("message"))
                stop.set()
                break
            else:
                print("[CLIENT] Unknown message type from server:", t)

    threading.Thread(target=receiver, daemon=True).start()

    # register public key
    send_json(s, {"type":"register", "name": name, "n": str(n), "e": str(e)})

    try:
        while not stop.is_set():
            cmd = input("Enter command ([list],[sendkey],[chat],[exit]): ").strip().lower()
            if cmd == "list":
                if not known_directory:
                    print("Directory not available yet.")
                else:
                    print("Directory:")
                    for nm,kv in known_directory.items():
                        print(f" - {nm}")
            elif cmd == "sendkey":
                to = input("Send DES key to (recipient name): ").strip()
                if to == name:
                    print("Cannot send to yourself.")
                    continue
                # get recipient pubkey (prefer directory)
                if to in known_directory:
                    rec_n = int(known_directory[to]["n"])
                    rec_e = int(known_directory[to]["e"])
                    recipient_pub = (rec_n, rec_e)
                else:
                    print("Recipient not in directory. You may paste n and e manually.")
                    ns = input("recipient n (decimal): ").strip()
                    es = input("recipient e (decimal): ").strip()
                    if not ns or not es:
                        print("Missing recipient public key.")
                        continue
                    recipient_pub = (int(ns), int(es))
                # generate DES key
                new_des = os.urandom(8)
                des_keys[to] = new_des  # we already have it
                print("Generated DES key (hex):", new_des.hex())
                # RSA encrypt
                try:
                    c_int = rsa_encrypt_bytes(new_des, recipient_pub)
                except Exception as ex:
                    print("RSA encrypt error:", ex)
                    continue
                send_json(s, {"type":"send_key", "from": name, "to": to, "cipher": str(c_int)})
                print("Encrypted DES key sent to server for forwarding.")
            elif cmd == "chat":
                to = input("Chat with (recipient): ").strip()
                if to == name:
                    print("Can't chat with yourself.")
                    continue
                if to not in des_keys:
                    print("No DES key for this peer. Use 'sendkey' first (you or peer must exchange keys).")
                    continue
                # chat loop with one recipient until leaving
                print(f"Start chatting with {to}. Type '/back' to return to main menu.")
                while True:
                    line = input(f"[you -> {to}] ")
                    if line.strip() == "/back":
                        break
                    if line.strip() == "":
                        continue
                    try:
                        cipher_bytes = des_encrypt_ecb(line.encode(), des_keys[to])
                        payload_hex = cipher_bytes.hex()
                        send_json(s, {"type":"msg", "from": name, "to": to, "payload": payload_hex})
                    except Exception as ex:
                        print("Failed to encrypt/send message:", ex)
            elif cmd == "exit":
                send_json(s, {"type":"exit", "from": name})
                print("Exiting.")
                stop.set()
                break
            else:
                print("Unknown command.")
    except KeyboardInterrupt:
        stop.set()
    finally:
        try: s.close()
        except: pass

# -------------------------
# Entrypoint
# -------------------------
def parse_addr_arg(arg):
    # support "ip:port" or separate args
    if ":" in arg:
        ip, port = arg.split(":",1)
        return ip, int(port)
    else:
        return arg, None

if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python DES_RSA_Chat.py [server|client] [host] [port]")
        sys.exit(1)
    mode = sys.argv[1].lower()
    if mode == "server":
        # Server only needs a port (optional). IP is auto-detected and printed.
        if len(sys.argv) >= 3:
            try:
                port = int(sys.argv[2])
            except:
                print("Port must be a number. Example: python DES_RSA_Chat.py server 1234")
                sys.exit(1)
        else:
            # interactive prompt if port not provided
            port_s = input("Enter port for server (e.g. 1234): ").strip()
            if port_s == "":
                port = 50000
            else:
                try:
                    port = int(port_s)
                except:
                    print("Invalid port. Using 50000.")
                    port = 50000
        host_bind = "0.0.0.0"
        print("Starting server...")
        run_server(host_bind, port)
    elif mode == "client":
        if len(sys.argv) == 3:
            ip, p = parse_addr_arg(sys.argv[2])
            if p is None:
                port = 50000
            else:
                port = p
            server_ip = ip
        elif len(sys.argv) >= 4:
            server_ip = sys.argv[2]
            port = int(sys.argv[3])
        else:
            print("Usage client: python DES_RSA_Chat.py client <server_ip[:port] or server_ip port>")
            sys.exit(1)
        run_client(server_ip, port)
    else:
        print("Unknown mode. Use 'server' or 'client'.")
