#!/usr/bin/env python3
"""T-2130 pre-registration: freeze candidate pool and multi-source persistence score P from shipped
S-02659 T-2067 rows (seeds 0=start0, 1=salt205, 2=salt206) BEFORE running target salts 209/210.
No target-salt (209/210) data is read or present in this script."""
import base64, csv, hashlib, io, json, lzma, os, time

HERE = os.path.dirname(os.path.abspath(__file__))
ART = os.path.join(HERE, "..", "T-2090", "S-02659_art")
FRESH = list(range(118, 708))

inp = list(csv.DictReader(open(os.path.join(ART, "inputs2067.tsv"), encoding="utf-8")))
fresh = [r for r in inp if r["origin"] == "fresh"]
assert len(fresh) == 590 and sorted(int(r["idx"]) for r in fresh) == FRESH
geo = {int(r["idx"]): r for r in fresh}

raw = lzma.decompress(base64.b85decode(open(os.path.join(ART, "rows2067.lzma.b85"), "rb").read())).decode("ascii")
ship = list(csv.DictReader(io.StringIO(raw)))
assert len(ship) == 2124
hm = {0: {}, 1: {}, 2: {}}
label = {0: {}, 1: {}, 2: {}}
for r in ship:
    i = int(r["idx"])
    if i not in geo:
        continue
    s = int(r["seed"])
    if s not in (0, 1, 2):
        continue
    J = int(r["J"])
    l4 = sum(int(r["lag2_w%d" % t]) for t in range(0, 4))
    l8 = sum(int(r["lag2_w%d" % t]) for t in range(0, 8))
    l16 = sum(int(r["lag2_w%d" % t]) for t in range(0, 16))
    hm[s][i] = (l8 - l4) / 4_000_000.0
    prod = J * l16
    label[s][i] = "deep" if prod > 32_000_000 else ("clean" if prod <= 3_200_000 else "mild")
for s in (0, 1, 2):
    assert sorted(hm[s]) == FRESH

def midranks(vals):
    order = sorted(vals.keys(), key=lambda i: vals[i])
    rk = {}; pos = 0; n = len(order)
    while pos < n:
        end = pos
        while end + 1 < n and vals[order[end + 1]] == vals[order[pos]]:
            end += 1
        avg = 0.5 * ((pos + 1) + (end + 1))
        for k in range(pos, end + 1):
            rk[order[k]] = avg
        pos = end + 1
    return rk

rk = {s: midranks(hm[s]) for s in (0, 1, 2)}
rows = []
for i in FRESH:
    src_mild = sum(1 for s in (0, 1, 2) if label[s][i] == "mild")
    pool = src_mild >= 1
    P = rk[0][i] + rk[1][i] + rk[2][i]
    C = 0.5 * (rk[0][i] + rk[1][i])  # frozen T-2090 composite (same definition)
    rows.append({"idx": i, "curve": int(geo[i]["curve"]), "J": int(geo[i]["J"]), "table": int(geo[i]["table"]),
                 "hm_start0": hm[0][i], "hm_salt205": hm[1][i], "hm_salt206": hm[2][i],
                 "label_start0": label[0][i], "label_salt205": label[1][i], "label_salt206": label[2][i],
                 "n_source_mild": src_mild, "pool": int(pool),
                 "rank_start0": rk[0][i], "rank_salt205": rk[1][i], "rank_salt206": rk[2][i],
                 "P": P, "C": C})
rows.sort(key=lambda d: d["idx"])
cols = ["idx", "curve", "J", "table", "hm_start0", "hm_salt205", "hm_salt206",
        "label_start0", "label_salt205", "label_salt206", "n_source_mild", "pool",
        "rank_start0", "rank_salt205", "rank_salt206", "P", "C"]
with open(os.path.join(HERE, "frozen_candidate2130.csv"), "w", newline="") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(cols)
    for d in rows:
        w.writerow([repr(d[c]) if isinstance(d[c], float) else d[c] for c in cols])
sha = hashlib.sha256(open(os.path.join(HERE, "frozen_candidate2130.csv"), "rb").read()).hexdigest()
open(os.path.join(HERE, "frozen_candidate2130.sha256"), "w", newline="\n").write(sha + "  frozen_candidate2130.csv\n")
pool = [d for d in rows if d["pool"]]
freeze = {
    "task": "T-2130", "frozen_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    "source": "S-02659 shipped rows2067.lzma.b85 seeds 0=start0, 1=salt205, 2=salt206 (sha256 of rows2067.lzma.b85: 9e281b505e0c5d8bc11a42524790e77e0f224eddd31a2fd0150d0d2e95bd04d8)",
    "definitions": {
        "source_labels": "prod=J*lag2_16m; deep if prod>32e6, clean if prod<=3.2e6, else persistent mild",
        "h_mid": "(lag2_8m-lag2_4m)/4e6",
        "ranks": "ascending midrank over all 590 fresh rows per source salt",
        "pool": "fresh rows persistent mild in >=1 of start0/salt205/salt206",
        "P": "rank_start0 + rank_salt205 + rank_salt206",
        "n_source_mild": "count of source salts in which the row is persistent mild",
        "C": "0.5*(rank_start0 + rank_salt205) = frozen T-2090 composite",
        "target_salts": {"salt209": "0x53414c545f323039", "salt210": "0x53414c545f323130"},
        "note": "salt209/210 runs not started before this file was written; no target labels enter P, C, pool or n_source_mild"
    },
    "frozen_candidate_sha256": sha,
    "n_fresh": len(rows), "pool_size": len(pool),
    "source_mild_counts": {("start0", "salt205", "salt206")[s]: sum(1 for i in FRESH if label[s][i] == "mild") for s in (0, 1, 2)},
    "pool_n_source_mild_hist": {str(k): sum(1 for d in pool if d["n_source_mild"] == k) for k in (1, 2, 3)},
    "pool_rows": [d["idx"] for d in pool]
}
json.dump(freeze, open(os.path.join(HERE, "frozen_composite2130.json"), "w"), indent=1)
print("frozen", freeze["frozen_at_utc"], "sha256", sha, "pool", len(pool), "source mild", freeze["source_mild_counts"], "hist", freeze["pool_n_source_mild_hist"])
