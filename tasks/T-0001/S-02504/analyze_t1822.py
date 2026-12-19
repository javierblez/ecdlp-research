#!/usr/bin/env python3
"""T-1822 analysis: per-cell stats, paired restart/continuous ratio-of-sums with
cluster bootstrap CIs over the 8 curves, tested against sqrt(1+x) and flat.
Stdlib only, deterministic. Prints one JSON line."""
import json, math, random, collections, sys, gzip, base64, os

POL = {0: "continuous", 1: "restart_dp", 2: "restart_dp_cycle"}
MS = (256, 1024)
DBS = (10, 12, 14)

def main():
    if not os.path.exists("runs_t1822.tsv"):
        with open("runs_t1822.tsv.gz.b64") as f:
            data = gzip.decompress(base64.b64decode(f.read()))
        open("runs_t1822.tsv", "wb").write(data)
    rows = []
    seen = set()
    dups = 0
    for l in open("runs_t1822.tsv"):
        f = l.split()
        if len(f) != 51 or f[0] != "t1822":
            dups += 1
            continue
        key = (int(f[1]), int(f[2]), int(f[3]), int(f[4]))
        if key in seen:
            dups += 1
            continue
        seen.add(key)
        rows.append(dict(pol=int(f[1]), J=int(f[2]), DB=int(f[3]), inst=int(f[4]),
                         curve=int(f[5]), ok=int(f[6]), r=int(f[7]), seed=int(f[8]),
                         solved=int(f[9]), kout=int(f[10]), adds=int(f[11]),
                         dps=int(f[12]), entries=int(f[13]), useless=int(f[14]),
                         escapes=int(f[15]), capped=int(f[16]), restarts=int(f[17]),
                         degen=int(f[18]), dp_end=int(f[49]), cyc_re=int(f[50])))
    inst = json.load(open("inst48_t1822.json"))["instances"]
    out = {"rows": len(rows), "dup_or_malformed_dropped": dups, "ok_rows": sum(1 for r in rows if r["ok"] == 1)}

    # aggregates per cell
    cells = {}
    for r in rows:
        key = (r["pol"], r["J"], r["DB"])
        cells.setdefault(key, []).append(r)
    agg = {}
    for (pol, J, DB), rs in sorted(cells.items()):
        tot = sum(x["adds"] for x in rs)
        agg[(POL[pol], J, DB)] = {
            "n": len(rs),
            "ok": sum(x["ok"] for x in rs),
            "fully_solved_sessions": sum(1 for x in rs if x["solved"] == 1),
            "additions_per_target": round(tot/len(rs), 1),
            "dps": sum(x["dps"] for x in rs),
            "dp_table_entries": sum(x["entries"] for x in rs),
            "merges_degenerate": sum(x["useless"] for x in rs),
            "escapes": sum(x["escapes"] for x in rs),
            "cap_events": sum(x["capped"] for x in rs),
            "spawns_restarts": sum(x["restarts"] for x in rs),
            "trails_ended_at_dp": sum(x["dp_end"] for x in rs),
            "cycle_restarts": sum(x["cyc_re"] for x in rs),
            "per_instance_adds": [x["adds"] for x in rs],
        }
    out["cells"] = {f"{a}|J{b}|DB{c}": v for (a, b, c), v in sorted(agg.items())}

    # paired ratios: restart/continuous of sums, bootstrap over the 8 curves
    # instance i belongs to curve i//25; resample curve indices
    boot = {}
    rng = random.Random(0x1822)
    NCURVE = 8
    for pol in (1, 2):
        keyp = "restart_vs_cont" if pol == 1 else "pol2_vs_cont"
        for J in MS:
            for DB in DBS:
                if ("continuous", J, DB) not in agg or ((POL[pol], J, DB)) not in agg:
                    continue
                con = agg[("continuous", J, DB)]["per_instance_adds"]
                res = agg[(POL[pol], J, DB)]["per_instance_adds"]
                x = (2.0**DB)/(6.0*J)
                pair_ratio = sum(res)/max(sum(con), 1)
                # cluster bootstrap over curves
                by_c_con = [[con[i*25+k] for k in range(25)] for i in range(NCURVE)]
                by_c_res = [[res[i*25+k] for k in range(25)] for i in range(NCURVE)]
                sls = []
                for _ in range(500):
                    sc = sr = 0
                    for i in range(NCURVE):
                        ci = rng.randrange(NCURVE)
                        sc += sum(by_c_con[ci])
                        sr += sum(by_c_res[ci])
                    sls.append(sr/max(sc, 1))
                sls.sort()
                boot[f"{keyp}|J{J}|DB{DB}"] = {
                    "x": round(x, 4),
                    "ratio": round(pair_ratio, 4),
                    "ci": [round(sls[int(0.025*500)], 4), round(sls[min(int(0.975*500), 499)], 4)],
                    "sqrt1x_pred": round(math.sqrt(1+x), 4),
                    "flat_pred": 1.0,
                }
    out["restart_vs_continuous"] = boot
    # cycle-restart arm ratios

    n_cells_ok = all(v["n"] == 200 and v["ok"] == 200 for v in out["cells"].values())
    out["ok"] = (out["rows"] == 2000 and out["ok_rows"] == 2000 and len(out["cells"]) == 10 and n_cells_ok)
    print(json.dumps(out))

if __name__ == "__main__":
    main()
