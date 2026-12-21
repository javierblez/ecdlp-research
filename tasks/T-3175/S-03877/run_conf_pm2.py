#!/usr/bin/env python3
"""Fresh prospective run for Proposal B (CONFPM2_TARGET_{ci}_{ti}, 5,760 verified 44-bit solves)."""
import concurrent.futures
import hashlib
import json
import subprocess
import time

JS = (64, 256, 1024)
DBS = (9, 14, 16)
EMS = (0, 2, 3, 6)


def derive_secret(ci, ti, r):
    h = hashlib.sha256(f"CONFPM2_TARGET_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def run_shard(lines):
    pr = subprocess.run(
        ["/home/rou/src/ecdlp-helium/g6_confluent_pm2"],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    return pr.stdout.strip().splitlines()


def main():
    t0 = time.monotonic()
    curves = [c for c in json.load(open("/home/rou/src/ecdlp-helium/pm_j0_curves.json")) if c["bits"] == 44]
    assert len(curves) == 20
    jobs = []
    jid = 0
    for ci, c in enumerate(curves):
        for ti in range(8):
            sec = derive_secret(ci, ti, c["r"])
            sj = int.from_bytes(hashlib.sha256(f"CONFPM2_SJ_{ci}_{ti}".encode()).digest()[:8], "big")
            sw = int.from_bytes(hashlib.sha256(f"CONFPM2_SW_{ci}_{ti}".encode()).digest()[:8], "big")
            for jtab in JS:
                for db in DBS:
                    for em in EMS:
                        jobs.append(
                            f"{jid} {ci} {ti} 44 {jtab} {db} {em} {c['c']} {c['p']} {c['b']} {c['r']} "
                            f"{c['px']} {c['py']} {c['beta']} {c['lam']} {sec} {sj:x} {sw:x}"
                        )
                        jid += 1
    assert len(jobs) == 5760
    shards = [jobs[w::14] for w in range(14)]
    out_lines = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=14) as ex:
        for res in ex.map(run_shard, shards):
            out_lines.extend(res)
    out_lines.sort(key=lambda l: int(l.split()[0]))
    assert len(out_lines) == 5760
    open("/home/rou/src/ecdlp-helium/conf_pm2_rows.txt", "w").write("\n".join(out_lines) + "\n")
    solved = sum(1 for l in out_lines if int(l.split()[7]) == 1)
    tot_adds = sum(int(l.split()[8]) for l in out_lines)
    print(f"CONF_PM2 RUN COMPLETE: {solved}/5760 solved ({tot_adds/1e9:.2f}B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
