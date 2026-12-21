#!/usr/bin/env python3
"""Run T-3037 4-arm G_6 escape-rule intervention (4,800 runs, 76.8B adds) on fresh blocks 12000..12399."""
import json
import subprocess
import time

JS = (8, 16, 32, 64)
SALTS = [(i, int.from_bytes(f"SALT_{930 + i}".encode("ascii"), "big")) for i in range(3)]


def main():
    t0 = time.monotonic()
    curves = json.load(open("/home/rou/src/ecdlp-helium/curves44_t2037.json"))["curves"]
    assert len(curves) == 20
    jobs = []
    jid = 0
    for arm in (0, 1, 2, 3):
        for ji, J in enumerate(JS):
            base = 12000 + 100 * ji
            for ci, c in enumerate(curves):
                for k in range(5):
                    table = base + 5 * ci + k
                    for sidx, sc in SALTS:
                        jobs.append(f"{jid} {arm} {ci} {J} {table} {sidx} {c['r']} {c['lambda']} {sc:x}")
                        jid += 1
    assert len(jobs) == 4800
    pr = subprocess.run(
        ["/home/rou/src/ecdlp-helium/g6_escape_engine", "14"],
        input="\n".join(jobs) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    with open("/home/rou/src/ecdlp-helium/t3037_rows.txt", "w") as f:
        f.write(pr.stdout)
    n = len(pr.stdout.strip().splitlines())
    assert n == 4800, n
    print(f"T-3037 RUN COMPLETE: {n}/4800 runs (76.8B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
