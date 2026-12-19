#!/usr/bin/env python3
"""T-2090 pre-registration: freeze the two-source composite C BEFORE any target-salt run.

Reads ONLY:
  - S-02659_art/inputs2067.tsv (fresh-row geometry; 590 rows, table ids 40..139)
  - S-02659_art/rows2067.lzma.b85 (shipped T-2067 rows; seeds 0=start0, 1=salt205)
No target-salt (207/208) data is read or present in this script.
Outputs frozen_composite.json, frozen_scores.csv, frozen_sha256.txt.
"""
import base64, csv, hashlib, io, json, lzma, os, time

HERE = os.path.dirname(os.path.abspath(__file__))
ART = os.path.join(HERE, "S-02659_art")

inp = list(csv.DictReader(open(os.path.join(ART, "inputs2067.tsv"), encoding="utf-8")))
fresh = [r for r in inp if r["origin"] == "fresh"]
assert len(fresh) == 590
fresh_idx = sorted(int(r["idx"]) for r in fresh)
assert fresh_idx == list(range(118, 708))
assert len(set(r["table"] for r in fresh)) == 100
assert sorted(set(int(r["table"]) for r in fresh)) == list(range(40, 140))
assert len(set((r["curve"], r["J"], r["table"]) for r in fresh)) == 590

raw = lzma.decompress(base64.b85decode(open(os.path.join(ART, "rows2067.lzma.b85"), "rb").read())).decode("ascii")
shipped = list(csv.DictReader(io.StringIO(raw)))
assert len(shipped) == 2124

def l4(r): return sum(int(r[f"lag2_w{w}"]) for w in range(0, 4))
def l8(r): return sum(int(r[f"lag2_w{w}"]) for w in range(0, 8))

hm = {0: {}, 1: {}}
for r in shipped:
    i = int(r["idx"])
    if i not in fresh_idx:
        continue
    s = int(r["seed"])
    if s not in (0, 1):
        continue
    hm[s][i] = (l8(r) - l4(r)) / 4_000_000.0
for s in (0, 1):
    assert sorted(hm[s].keys()) == fresh_idx

def midranks(vals):
    """Ascending ranks 1..n; ties receive the mean of the occupied ranks."""
    order = sorted(vals.keys(), key=lambda i: vals[i])
    rk = {}
    pos = 0
    n = len(order)
    while pos < n:
        end = pos
        while end + 1 < n and vals[order[end + 1]] == vals[order[pos]]:
            end += 1
        avg = 0.5 * ((pos + 1) + (end + 1))
        for k in range(pos, end + 1):
            rk[order[k]] = avg
        pos = end + 1
    return rk

# rank_590 defined over the 590 fresh rows with average ranks for ties.
rA = midranks(hm[0])
rB = midranks(hm[1])
rows = []
for i in fresh_idx:
    src = next(r for r in fresh if int(r["idx"]) == i)
    C = 0.5 * (rA[i] + rB[i])
    rows.append({"idx": i, "curve": int(src["curve"]), "J": int(src["J"]),
                 "table": int(src["table"]), "r": int(src["r"]), "lam": int(src["lam"]),
                 "hm_start0": hm[0][i], "hm_salt205": hm[1][i],
                 "rank_start0": rA[i], "rank_salt205": rB[i], "C": C})
rows.sort(key=lambda d: d["idx"])

with open(os.path.join(HERE, "frozen_scores.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["idx", "curve", "J", "table", "hm_start0", "hm_salt205", "rank_start0", "rank_salt205", "C"])
    for d in rows:
        w.writerow([d["idx"], d["curve"], d["J"], d["table"], repr(d["hm_start0"]), repr(d["hm_salt205"]),
                    repr(d["rank_start0"]), repr(d["rank_salt205"]), repr(d["C"])])

tieA = sum(1 for i in fresh_idx if sum(1 for j in fresh_idx if hm[0][j] == hm[0][i]) > 1)
uniqC = len(set(d["C"] for d in rows))
freeze = {
    "task": "T-2090",
    "frozen_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    "definition": {
        "fresh_rows": 590, "fresh_idx": "118..707 in inputs2067.tsv (origin=fresh)",
        "source_A": "shipped T-2067 seed 0 (start0) rows, all 590 fresh rows",
        "source_B": "shipped T-2067 seed 1 (salt205) rows, all 590 fresh rows",
        "h_mid": "(sum(lag2_w[4..7]))/4e6 = (lag2_8m - lag2_4m)/4e6",
        "rank_590": "ascending rank 1..590 over the 590 fresh rows; ties get the mean of occupied ranks (midrank)",
        "C": "0.5*(rank_590(h_mid_start0) + rank_590(h_mid_salt205))",
        "target_salts": {"salt207": "0x53414c545f323037", "salt208": "0x53414c545f323038"},
        "note": "No target-salt (207/208) data entered this freeze. Target runs were not started before this file was written."
    },
    "source_descriptive": {
        "hm_start0_distinct_values": len(set(hm[0].values())),
        "hm_start0_rows_in_tie_groups": tieA,
        "C_distinct_values": uniqC,
        "n_rows": len(rows)
    }
}
with open(os.path.join(HERE, "frozen_composite.json"), "w") as f:
    json.dump(freeze, f, indent=1)
h = hashlib.sha256(open(os.path.join(HERE, "frozen_scores.csv"), "rb").read()).hexdigest()
with open(os.path.join(HERE, "frozen_sha256.txt"), "w") as f:
    f.write(h + "  frozen_scores.csv\n")
print("frozen", freeze["frozen_at_utc"], "rows", len(rows), "sha256", h)
print("source_descriptive", freeze["source_descriptive"])
print("C range", min(d["C"] for d in rows), max(d["C"] for d in rows))
