#!/usr/bin/env python3
"""Run T-3038 adaptive trapping threshold & P=7_(2,2) vs P=6_(1,2) scaling (2,400 runs, 38.4B adds)."""
import json
import subprocess
import time

JS = (8, 12, 16, 20, 24, 32)
SALTS = [(i, int.from_bytes(f"SALT_{940 + i}".encode("ascii"), "big")) for i in range(4)]


def main():
    t0 = time.monotonic()
    curves = json.load(open("/home/rou/src/ecdlp-helium/curves44_t2037.json"))["curves"]
    assert len(curves) == 20
    jobs = []
    jid = 0
    for ji, J in enumerate(JS):
        base = 13000 + 100 * ji
        for ci, c in enumerate(curves):
            for k in range(5):
                table = base + 5 * ci + k
                for sidx, sc in SALTS:
                    jobs.append(f"{jid} {ci} {J} {table} {sidx} {c['r']} {c['lambda']} {sc:x}")
                    jid += 1
    assert len(jobs) == 2400
    pr = subprocess.run(
        ["/home/rou/src/ecdlp-helium/g6_p128_engine", "14"],
        input="\n".join(jobs) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    with open("/home/rou/src/ecdlp-helium/t3038_rows.txt", "w") as f:
        f.write(pr.stdout)
    n = len(pr.stdout.strip().splitlines())
    assert n == 2400, n
    print(f"T-3038 RUN COMPLETE: {n}/2400 runs (38.4B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
