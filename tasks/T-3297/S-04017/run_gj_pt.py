#!/usr/bin/env python3
"""Fresh prospective run for |G|*J >= 32 phase transition (1,920 instances, 100M-add cap, DB=12)."""
import concurrent.futures
import hashlib
import json
import subprocess
import time

PAIRS = ((2, 8), (2, 16), (4, 8), (6, 8), (2, 32), (4, 16))
EMS = (0, 6)  # em0=baseline last_idx+1, em6=2-register L=1 confluent hist-avoiding


def derive_secret(gord, jt, ci, ti, r):
    h = hashlib.sha256(f"GJPT_TARGET_{gord}_{jt}_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def main():
    t0 = time.monotonic()
    j0 = [c for c in json.load(open("/home/rou/src/ecdlp-helium/pm_j0_curves.json")) if c["bits"] == 44]
    j1728 = json.load(open("/home/rou/src/ecdlp-helium/pm_j1728_curves.json"))
    assert len(j0) == 20 and len(j1728) == 20
    all_out = []
    for gord, jt in PAIRS:
        clist = j1728 if gord == 4 else j0
        for em in EMS:
            lines = []
            for ci, c in enumerate(clist):
                for ti in range(8):
                    sec = derive_secret(gord, jt, ci, ti, c["r"])
                    sj = int.from_bytes(hashlib.sha256(f"GJPT_SJ_{gord}_{jt}_{ci}_{ti}".encode()).digest()[:8], "big")
                    sw = int.from_bytes(hashlib.sha256(f"GJPT_SW_{gord}_{jt}_{ci}_{ti}".encode()).digest()[:8], "big")
                    if gord == 4:
                        lines.append(f"0 {ci} {ti} {jt} 12 {em} {c['c']} {c['p']} {c['a']} {c['r']} {c['px']} {c['py']} {c['i_p']} {c['lam']} {sec} {sj:x} {sw:x}")
                    else:
                        lines.append(f"0 {ci} {ti} 44 {jt} 12 {em} {c['c']} {c['p']} {c['b']} {c['r']} {c['px']} {c['py']} {c['beta']} {c['lam']} {sec} {sj:x} {sw:x}")
            assert len(lines) == 160
            def run_sh(sh, g=gord):
                cmd = ["/home/rou/src/ecdlp-helium/g4_tinyj_pm", "1"] if g == 4 else ["/home/rou/src/ecdlp-helium/g_tinyj_pm_cap", str(g), "1"]
                pr = subprocess.run(cmd, input="\n".join(sh) + "\n", text=True, capture_output=True, check=True)
                res = []
                for l in pr.stdout.strip().splitlines():
                    p = l.split()
                    if g == 4:
                        # id ci ti jt db em sol adds rk esc l2 caps
                        res.append(f"4 {p[1]} {p[2]} {p[3]} {p[5]} {p[6]} {p[7]} {p[8]} {p[9]} {p[10]} {p[11]}")
                    else:
                        # id ci ti bits jt db em sol adds rk dpe dph esc l2 caps uh
                        res.append(f"{g} {p[1]} {p[2]} {p[4]} {p[6]} {p[7]} {p[8]} {p[9]} {p[12]} {p[13]} {p[14]}")
                return res
            with concurrent.futures.ThreadPoolExecutor(max_workers=14) as ex:
                for r in ex.map(run_sh, [lines[w::14] for w in range(14)]):
                    all_out.extend(r)
    all_out.sort(key=lambda l: tuple(map(int, l.split()[:5])))
    assert len(all_out) == 1920, len(all_out)
    open("/home/rou/src/ecdlp-helium/gj_pt_rows.txt", "w").write("\n".join(all_out) + "\n")
    solved = sum(1 for l in all_out if int(l.split()[5]) == 1)
    adds = sum(int(l.split()[6]) for l in all_out)
    print(f"GJ_PT RUN COMPLETE: {solved}/1920 solved ({adds/1e9:.2f}B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
