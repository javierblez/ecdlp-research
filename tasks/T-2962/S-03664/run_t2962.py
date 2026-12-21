#!/usr/bin/env python3
"""Run T-2962 prospective P6_(1,2) vs P6_(2,2) resolution across J=16..112 (3,000 runs, 48B adds)."""
import json
import subprocess
import time

JS = (16, 24, 36, 48, 60, 64, 72, 80, 96, 112)
SALTS = [(i, int.from_bytes(f"SALT_{900 + i}".encode("ascii"), "big")) for i in range(3)]


def main():
    t0 = time.monotonic()
    curves = json.load(open("/home/rou/src/ecdlp-helium/curves44_t2037.json"))["curves"]
    assert len(curves) == 20
    jobs = []
    jid = 0
    for ji, J in enumerate(JS):
        base = 10000 + 100 * ji
        for ci, c in enumerate(curves):
            for k in range(5):
                table = base + 5 * ci + k
                for sidx, sc in SALTS:
                    jobs.append(f"{jid} {ci} {J} {table} {sidx} {c['r']} {c['lambda']} {sc:x}")
                    jid += 1
    assert len(jobs) == 3000
    pr = subprocess.run(
        ["/home/rou/src/ecdlp-helium/g6_p128_engine", "14"],
        input="\n".join(jobs) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    with open("/home/rou/src/ecdlp-helium/t2962_rows.txt", "w") as f:
        f.write(pr.stdout)
    n = len(pr.stdout.strip().splitlines())
    assert n == 3000, n
    print(f"T-2962 RUN COMPLETE: {n}/3000 runs (48.0B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
