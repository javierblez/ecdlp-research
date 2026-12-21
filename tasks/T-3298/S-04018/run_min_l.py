#!/usr/bin/env python3
"""Fresh prospective run for L=1 vs L=4 vs L=16 confluent escape across 9 |G|*J >= 32 cells (4,320 solves)."""
import concurrent.futures
import hashlib
import json
import subprocess
import time

CELLS = ((2, 16), (2, 32), (2, 64), (4, 8), (4, 16), (4, 32), (6, 8), (6, 16), (6, 32))
LS = (1, 4, 16)


def derive_secret(gord, ci, ti, r):
    h = hashlib.sha256(f"MINL_TARGET_{gord}_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def main():
    t0 = time.monotonic()
    j0 = [c for c in json.load(open("/home/rou/src/ecdlp-helium/pm_j0_curves.json")) if c["bits"] == 44]
    j1728 = json.load(open("/home/rou/src/ecdlp-helium/pm_j1728_curves.json"))
    all_out = []
    for gord, jt in CELLS:
        clist = j1728 if gord == 4 else j0
        for L in LS:
            lines = []
            for ci, c in enumerate(clist):
                for ti in range(8):
                    sec = derive_secret(gord, ci, ti, c["r"])
                    sj = int.from_bytes(hashlib.sha256(f"MINL_SJ_{gord}_{ci}_{ti}".encode()).digest()[:8], "big")
                    sw = int.from_bytes(hashlib.sha256(f"MINL_SW_{gord}_{ci}_{ti}".encode()).digest()[:8], "big")
                    if gord == 4:
                        lines.append(f"0 {ci} {ti} {jt} 12 6 {c['c']} {c['p']} {c['a']} {c['r']} {c['px']} {c['py']} {c['i_p']} {c['lam']} {sec} {sj:x} {sw:x}")
                    else:
                        lines.append(f"0 {ci} {ti} 44 {jt} 12 6 {c['c']} {c['p']} {c['b']} {c['r']} {c['px']} {c['py']} {c['beta']} {c['lam']} {sec} {sj:x} {sw:x}")
            def run_sh(sh, g=gord, l=L):
                cmd = ["/home/rou/src/ecdlp-helium/g4_tinyj_pm", str(l)] if g == 4 else ["/home/rou/src/ecdlp-helium/g_tinyj_pm_cap", str(g), str(l)]
                pr = subprocess.run(cmd, input="\n".join(sh) + "\n", text=True, capture_output=True, check=True)
                res = []
                for row in pr.stdout.strip().splitlines():
                    p = row.split()
                    if g == 4:
                        res.append(f"4 {p[1]} {p[2]} {p[3]} {l} {p[6]} {p[7]} {p[8]} {p[9]} {p[10]} {p[11]}")
                    else:
                        res.append(f"{g} {p[1]} {p[2]} {p[4]} {l} {p[7]} {p[8]} {p[9]} {p[12]} {p[13]} {p[14]}")
                return res
            with concurrent.futures.ThreadPoolExecutor(max_workers=14) as ex:
                for r in ex.map(run_sh, [lines[w::14] for w in range(14)]):
                    all_out.extend(r)
    all_out.sort(key=lambda l: tuple(map(int, l.split()[:5])))
    assert len(all_out) == 4320, len(all_out)
    open("/home/rou/src/ecdlp-helium/min_l_rows.txt", "w").write("\n".join(all_out) + "\n")
    solved = sum(1 for l in all_out if int(l.split()[5]) == 1)
    adds = sum(int(l.split()[6]) for l in all_out)
    print(f"MIN_L RUN COMPLETE: {solved}/4320 solved ({adds/1e9:.2f}B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
