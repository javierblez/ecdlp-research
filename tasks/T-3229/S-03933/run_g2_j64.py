#!/usr/bin/env python3
"""Fresh prospective run for generic G_2 negation-map Pollard-rho at J=64 (2,880 verified solves)."""
import concurrent.futures
import hashlib
import json
import subprocess
import time

DBS = (9, 12, 14)
EMS = (0, 3, 6)


def derive_secret(ci, ti, r):
    h = hashlib.sha256(f"G2J64_TARGET_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def main():
    t0 = time.monotonic()
    curves = [c for c in json.load(open("/home/rou/src/ecdlp-helium/pm_j0_curves.json")) if c["bits"] == 44]
    assert len(curves) == 20
    lines = []
    jid = 0
    for ci, c in enumerate(curves):
        for ti in range(16):
            sec = derive_secret(ci, ti, c["r"])
            sj = int.from_bytes(hashlib.sha256(f"G2J64_SJ_{ci}_{ti}".encode()).digest()[:8], "big")
            sw = int.from_bytes(hashlib.sha256(f"G2J64_SW_{ci}_{ti}".encode()).digest()[:8], "big")
            for db in DBS:
                for em in EMS:
                    lines.append(
                        f"{jid} {ci} {ti} 44 64 {db} {em} {c['c']} {c['p']} {c['b']} {c['r']} "
                        f"{c['px']} {c['py']} {c['beta']} {c['lam']} {sec} {sj:x} {sw:x}"
                    )
                    jid += 1
    assert len(lines) == 2880
    def run_sh(sh):
        return subprocess.run(
            ["/home/rou/src/ecdlp-helium/g2_g6_pm", "2"],
            input="\n".join(sh) + "\n", text=True, capture_output=True, check=True,
        ).stdout.strip().splitlines()
    out = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=14) as ex:
        for r in ex.map(run_sh, [lines[w::14] for w in range(14)]):
            out.extend(r)
    out.sort(key=lambda l: int(l.split()[0]))
    assert len(out) == 2880
    open("/home/rou/src/ecdlp-helium/g2_j64_rows.txt", "w").write("\n".join(out) + "\n")
    solved = sum(1 for l in out if int(l.split()[7]) == 1)
    adds = sum(int(l.split()[8]) for l in out)
    print(f"G2_J64 RUN COMPLETE: {solved}/2880 solved ({adds/1e9:.2f}B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
