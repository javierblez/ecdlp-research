#!/usr/bin/env python3
"""Fresh prospective run for Proposal C (blocks 20000..20399, SALT_990..992, 4,800 runs, 76.8B adds)."""
import json
import subprocess
import time

JS = (8, 16, 32, 64)
ARMS = (0, 1, 3, 5)
SALTS = [(i, int.from_bytes(f"SALT_{990 + i}".encode("ascii"), "big")) for i in range(3)]


def main():
    t0 = time.monotonic()
    curves = json.load(open("/home/rou/src/ecdlp-helium/curves44_t2037.json"))["curves"]
    assert len(curves) == 20
    jobs = []
    jid = 0
    for arm in ARMS:
        for ji, J in enumerate(JS):
            base = 20000 + 100 * ji
            for ci, c in enumerate(curves):
                for k in range(5):
                    table = base + 5 * ci + k
                    for sidx, sc in SALTS:
                        jobs.append(f"{jid} {arm} {ci} {J} {table} {sidx} {c['r']} {c['lambda']} {sc:x}")
                        jid += 1
    assert len(jobs) == 4800
    pr = subprocess.run(
        ["/home/rou/src/ecdlp-helium/g6_escape_sf2_engine", "14"],
        input="\n".join(jobs) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    open("/home/rou/src/ecdlp-helium/sf_escape2_rows.txt", "w").write(pr.stdout)
    n = len(pr.stdout.strip().splitlines())
    assert n == 4800
    print(f"SF_ESCAPE2 RUN COMPLETE: {n}/4800 runs (76.8B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
