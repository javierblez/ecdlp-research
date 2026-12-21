#!/usr/bin/env python3
"""Run T-3105 paired 44-bit G_6 DP Pollard-rho escape comparison (2,880 verified solves) across 14 workers."""
import concurrent.futures
import hashlib
import json
import subprocess
import time


def derive_secret(ci, ti, r):
    h = hashlib.sha256(f"T3105_TARGET_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def run_shard(lines):
    pr = subprocess.run(
        ["/home/rou/src/ecdlp-helium/g6_pm_escape", "0", "0"],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    return pr.stdout.strip().splitlines()


def main():
    t0 = time.monotonic()
    all_c = json.load(open("/home/rou/src/ecdlp-helium/pm_j0_curves.json"))
    curves = [c for c in all_c if c["bits"] == 44]
    assert len(curves) == 20
    jobs = []
    jid = 0
    for ci, c in enumerate(curves):
        for ti in range(16):
            sec = derive_secret(ci, ti, c["r"])
            sj = int.from_bytes(hashlib.sha256(f"T3105_SJ_{ci}_{ti}".encode()).digest()[:8], "big")
            sw = int.from_bytes(hashlib.sha256(f"T3105_SW_{ci}_{ti}".encode()).digest()[:8], "big")
            for db in (9, 14, 16):
                for em in (0, 2, 1):
                    jobs.append(
                        f"{jid} {ci} {ti} 44 {db} {em} {c['c']} {c['p']} {c['b']} {c['r']} "
                        f"{c['px']} {c['py']} {c['beta']} {c['lam']} {sec} {sj:x} {sw:x}"
                    )
                    jid += 1
    assert len(jobs) == 2880
    n_workers = 14
    shards = [jobs[w::n_workers] for w in range(n_workers)]
    out_lines = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as ex:
        for res in ex.map(run_shard, shards):
            out_lines.extend(res)
    out_lines.sort(key=lambda l: int(l.split()[0]))
    assert len(out_lines) == 2880, len(out_lines)
    with open("/home/rou/src/ecdlp-helium/t3105_rows.txt", "w") as f:
        f.write("\n".join(out_lines) + "\n")
    solved = sum(1 for l in out_lines if int(l.split()[6]) == 1)
    tot_adds = sum(int(l.split()[7]) for l in out_lines)
    print(f"T-3105 RUN COMPLETE: {solved}/2880 solved ({tot_adds/1e9:.2f}B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
