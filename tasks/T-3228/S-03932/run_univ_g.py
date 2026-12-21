#!/usr/bin/env python3
"""Fresh prospective run for Universal G_2 / G_4 / G_6 DP Pollard-rho scaling law (8,640 solves)."""
import concurrent.futures
import hashlib
import json
import subprocess
import time

JS = (64, 256)
DBS = (9, 12, 14)
EMS = (0, 2, 6)


def derive_secret(gord, ci, ti, r):
    h = hashlib.sha256(f"UNIVG_TARGET_{gord}_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def main():
    t0 = time.monotonic()
    j0 = [c for c in json.load(open("/home/rou/src/ecdlp-helium/pm_j0_curves.json")) if c["bits"] == 44]
    j1728 = json.load(open("/home/rou/src/ecdlp-helium/pm_j1728_curves.json"))
    assert len(j0) == 20 and len(j1728) == 20

    all_out = []
    # G_2 and G_6 via g2_g6_pm
    for gord in (2, 6):
        lines = []
        jid = 0
        for ci, c in enumerate(j0):
            for ti in range(8):
                sec = derive_secret(gord, ci, ti, c["r"])
                sj = int.from_bytes(hashlib.sha256(f"UNIVG_SJ_{gord}_{ci}_{ti}".encode()).digest()[:8], "big")
                sw = int.from_bytes(hashlib.sha256(f"UNIVG_SW_{gord}_{ci}_{ti}".encode()).digest()[:8], "big")
                for jt in JS:
                    for db in DBS:
                        for em in EMS:
                            lines.append(
                                f"{jid} {ci} {ti} 44 {jt} {db} {em} {c['c']} {c['p']} {c['b']} {c['r']} "
                                f"{c['px']} {c['py']} {c['beta']} {c['lam']} {sec} {sj:x} {sw:x}"
                            )
                            jid += 1
        assert len(lines) == 2880
        def run_g26(sh, g=gord):
            pr = subprocess.run(
                ["/home/rou/src/ecdlp-helium/g2_g6_pm", str(g)],
                input="\n".join(sh) + "\n", text=True, capture_output=True, check=True,
            )
            res = []
            for l in pr.stdout.strip().splitlines():
                p = l.split()
                # id ci ti bits jt db em solved adds rk dpe dph esc l2 caps uh
                res.append(f"{g} {p[1]} {p[2]} {p[4]} {p[5]} {p[6]} {p[7]} {p[8]} {p[9]} {p[12]} {p[13]} {p[14]}")
            return res
        with concurrent.futures.ThreadPoolExecutor(max_workers=14) as ex:
            for r in ex.map(run_g26, [lines[w::14] for w in range(14)]):
                all_out.extend(r)

    # G_4 via g4_confluent_pm
    lines4 = []
    jid = 0
    for ci, c in enumerate(j1728):
        for ti in range(8):
            sec = derive_secret(4, ci, ti, c["r"])
            sj = int.from_bytes(hashlib.sha256(f"UNIVG_SJ_4_{ci}_{ti}".encode()).digest()[:8], "big")
            sw = int.from_bytes(hashlib.sha256(f"UNIVG_SW_4_{ci}_{ti}".encode()).digest()[:8], "big")
            for jt in JS:
                for db in DBS:
                    for em in EMS:
                        lines4.append(
                            f"{jid} {ci} {ti} {jt} {db} {em} {c['c']} {c['p']} {c['a']} {c['r']} "
                            f"{c['px']} {c['py']} {c['i_p']} {c['lam']} {sec} {sj:x} {sw:x}"
                        )
                        jid += 1
    assert len(lines4) == 2880
    def run_g4(sh):
        pr = subprocess.run(
            ["/home/rou/src/ecdlp-helium/g4_confluent_pm"],
            input="\n".join(sh) + "\n", text=True, capture_output=True, check=True,
        )
        res = []
        for l in pr.stdout.strip().splitlines():
            p = l.split()
            # id ci ti jt db em solved adds rk esc l2 caps
            res.append(f"4 {p[1]} {p[2]} {p[3]} {p[4]} {p[5]} {p[6]} {p[7]} {p[8]} {p[9]} {p[10]} {p[11]}")
        return res
    with concurrent.futures.ThreadPoolExecutor(max_workers=14) as ex:
        for r in ex.map(run_g4, [lines4[w::14] for w in range(14)]):
            all_out.extend(r)

    all_out.sort(key=lambda l: tuple(map(int, l.split()[:6])))
    assert len(all_out) == 8640, len(all_out)
    open("/home/rou/src/ecdlp-helium/univ_g_rows.txt", "w").write("\n".join(all_out) + "\n")
    solved = sum(1 for l in all_out if int(l.split()[6]) == 1)
    adds = sum(int(l.split()[7]) for l in all_out)
    print(f"UNIV_G RUN COMPLETE: {solved}/8640 solved ({adds/1e9:.2f}B adds) in {time.monotonic()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
