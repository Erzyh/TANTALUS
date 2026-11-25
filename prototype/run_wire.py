"""Wire runs: what a real client receives over the network, with and without containment.

One account of the ring incident (``coalition`` scenario) is a real, unmodified
Luanti client.  It connects to the headless server through a UDP relay on
127.0.0.1 that records every datagram with its arrival time.  Nothing is
injected or altered.  The same seeds are run in the null world (no gate, the
duplicate is real), under TANTALUS and under isolation, and the commands the
server sent to the client are compared seed by seed.

    python prototype/run_wire.py run x1 4 20      # account, sessions per condition, seeds per session
    python prototype/run_wire.py analyse

Server, relay and client all bind to 127.0.0.1; no person plays.
"""

from __future__ import annotations

import json
import os
import pickle
import select
import socket
import struct
import subprocess
import sys
import threading
import time

import run_prototype as rp

HERE = rp.HERE
OUT = os.path.join(HERE, "wire")
SERVER_PORT = 30123
RELAY_PORT = 30124
CLIENT_CONF = os.path.join(rp.RUNTIME, "wire_client.conf")
SERVER_CONF = os.path.join(rp.RUNTIME, "wire_server.conf")
CONDITIONS = {"null": (False, "off"), "tantalus": (True, "tantalus"), "isolation": (True, "isolation")}
PROTO = 0x4F457403


class Relay(threading.Thread):
    """Forwards datagrams between one client and the server and records them."""

    def __init__(self) -> None:
        super().__init__(daemon=True)
        self.front = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.front.bind(("127.0.0.1", RELAY_PORT))
        self.back = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.back.bind(("127.0.0.1", 0))
        self.client = None
        self.log: list[tuple[float, int, bytes]] = []   # (time, 0 client->server / 1 server->client, datagram)
        self.stop = False

    def run(self) -> None:
        server = ("127.0.0.1", SERVER_PORT)
        while not self.stop:
            ready, _, _ = select.select([self.front, self.back], [], [], 0.2)
            for s in ready:
                try:
                    data, addr = s.recvfrom(65535)
                except OSError:
                    continue
                t = time.perf_counter()
                if s is self.front:
                    self.client = addr
                    self.log.append((t, 0, data))
                    self.back.sendto(data, server)
                elif self.client:
                    self.log.append((t, 1, data))
                    self.front.sendto(data, self.client)
        self.front.close()
        self.back.close()


def session(cond: str, account: str, first_seed: int, seeds: int, tag: str, honest: int = 12,
            near: bool = False) -> dict:
    gate, mode = CONDITIONS[cond]
    world = rp.build_world(f"wire_{tag}", "coalition", rp.CASES["coalition"]["buggy"], gate,
                           {"shadow": mode, "honest": honest, "seeds": seeds, "first_seed": first_seed, "rounds": 30,
                            "bias": 60, "locality": 90, "wire": 1, "wire_account": account, "wire_near": int(near), "audit": 0})
    log = os.path.join(world, "server.log")
    relay = Relay()
    relay.start()
    server = subprocess.Popen([rp.LUANTI, "--server", "--world", world, "--config", SERVER_CONF, "--logfile", log,
                               "--quiet"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(4)
    client = subprocess.Popen([rp.LUANTI, "--go", "--address", "127.0.0.1", "--port", str(RELAY_PORT),
                               "--name", account, "--password", "wire", "--config", CLIENT_CONF,
                               "--logfile", os.path.join(world, "client.log"), "--quiet"],
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        server.wait(timeout=60 + seeds * 12)
    except subprocess.TimeoutExpired:
        server.kill()
    time.sleep(0.5)
    client.kill()
    relay.stop = True
    relay.join()
    res_path = os.path.join(world, "results.json")
    res = json.load(open(res_path)) if os.path.exists(res_path) else {"failed": True}
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, f"{tag}.pkl"), "wb") as f:
        pickle.dump({"cond": cond, "account": account, "first_seed": first_seed, "seeds": seeds,
                     "packets": relay.log, "result": res}, f)
    return res


# ------------------------------------------------------------------ transport parsing

def commands(packets: list[tuple[float, int, bytes]], direction: int = 1) -> list[tuple[float, int, bytes]]:
    """(arrival time, command id, payload) of every command sent in one direction, in arrival order.
    Transport framing is removed: acknowledgements and pings are dropped, a retransmitted
    reliable packet is taken once, and split packets are reassembled."""
    out = []
    seen: set[tuple[int, int]] = set()
    parts: dict[tuple[int, int], dict[int, bytes]] = {}
    for t, d, data in packets:
        if d != direction or len(data) < 8 or struct.unpack(">I", data[:4])[0] != PROTO:
            continue
        channel = data[6]
        body = data[7:]
        if body[0] == 3:                      # reliable: sequence number, then the wrapped packet
            seq = struct.unpack(">H", body[1:3])[0]
            if (channel, seq) in seen:
                continue
            seen.add((channel, seq))
            body = body[3:]
        if body[0] == 0:                      # control (ack, ping, peer id, disconnect)
            continue
        if body[0] == 1:                      # original
            payload = body[1:]
        elif body[0] == 2:                    # split
            seq, count, num = struct.unpack(">HHH", body[1:7])
            chunks = parts.setdefault((channel, seq), {})
            chunks[num] = body[7:]
            if len(chunks) < count:
                continue
            payload = b"".join(chunks[i] for i in range(count))
            del parts[(channel, seq)]
        else:
            continue
        if len(payload) >= 2:
            out.append((t, struct.unpack(">H", payload[:2])[0], payload[2:]))
    return out


CHAT = 0x2F


def incidents(cmds: list[tuple[float, int, bytes]]) -> dict[int, list[list[tuple[float, int, bytes]]]]:
    """Commands grouped by seed and round.  Every round ends with the marker chat message
    "r <seed> <round>", which the harness sends in every condition."""
    by_seed: dict[int, list] = {}
    cur: list = []
    started = False
    for t, c, p in cmds:
        if c == CHAT:
            # version u8, type u8, sender (u16 length, UTF-16), message (u16 length, UTF-16), time u64
            n = 4 + 2 * struct.unpack(">H", p[2:4])[0]
            text = p[n + 2:n + 2 + 2 * struct.unpack(">H", p[n:n + 2])[0]].decode("utf-16-be", errors="ignore")
            if text == "wire start":
                started, cur = True, []
                continue
            words = text.split()
            if started and len(words) >= 3 and words[0] == "r" and words[1].isdigit() and words[2].isdigit():
                cur.append((t, c, b"marker"))
                by_seed.setdefault(int(words[1]), []).append(cur)
                cur = []
                continue
        if started:
            cur.append((t, c, p))
    return by_seed


def load(tag: str) -> dict:
    with open(os.path.join(OUT, tag + ".pkl"), "rb") as f:
        d = pickle.load(f)
    d["by_seed"] = incidents(commands(d["packets"]))
    return d


def main_run(account: str, sessions: int, seeds: int) -> None:
    plan = []
    for k in range(sessions):
        first = 1 + k * seeds
        plan += [("null", first, f"{account}_null_a{k}"), ("tantalus", first, f"{account}_tantalus_{k}"),
                 ("null", first, f"{account}_null_b{k}")]
    plan.append(("isolation", 1, f"{account}_isolation_0"))
    for cond, first, tag in plan:
        t0 = time.time()
        res = session(cond, account, first, seeds, tag)
        print(tag, "failed" if res.get("failed") else res.get("summary"), res.get("errors") or "",
              f"{time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "run":
        main_run(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
    else:
        import wire_analyse
        wire_analyse.main()
