#!/usr/bin/env python3
"""Pure-stdlib verifier for T-5012. Certifies the Sidon sets and recomputes spectra."""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))

def dft_M(S, r):
    m = len(S)
    best = 0.0
    twopi = 2.0 * math.pi
    half = (r - 1) // 2
    for k in range(1, half + 1):
        re = 0.0
        im = 0.0
        for a in S:
            ang = twopi * ((k * a) % r) / r
            re += math.cos(ang)
            im += math.sin(ang)
        v = re * re + im * im
        if v > best:
            best = v
    return math.sqrt(best) / m

def is_sidon(S, r):
    if len(set(S)) != len(S):
        return False
    if any(a < 0 or a >= r for a in S):
        return False
    seen = set()
    for i, a in enumerate(S):
        for b in S[i + 1:]:
            d = (a - b) % r
            nd = (-d) % r
            if d in seen or nd in seen:
                return False
            seen.add(d)
            seen.add(nd)
    return True

def distinct_residues(S, r):
    return len(S) == len(set(S)) and all(0 <= a < r for a in S)

def main():
    data = json.load(open(os.path.join(HERE, "data.json")))
    runs = data["runs"]
    cells = data["cells"]
    if len(runs) != 24 or len(cells) != 12:
        raise SystemExit("panel size")
    small = 0
    large = 0
    drops = []
    for row in runs:
        r = row["r"]
        B = row["sidon_set"]
        F = row["final_set"]
        G = row["free_ref_set"]
        if len(B) != row["m"] or len(F) != row["m"] or len(G) != row["m"]:
            raise SystemExit("set size")
        if not is_sidon(B, r):
            raise SystemExit("Sidon certificate failed")
        if not distinct_residues(F, r) or not distinct_residues(G, r):
            raise SystemExit("residue check failed")
        mb = dft_M(B, r)
        mf = dft_M(F, r)
        mg = dft_M(G, r)
        if abs(mb - row["M_B"]) > 1e-12 or abs(mf - row["M_final"]) > 1e-12 or abs(mg - row["M_free_ref"]) > 1e-12:
            raise SystemExit("spectrum mismatch")
        rel = (mb - mf) / mb
        if abs(rel - row["relative_drop"]) > 1e-12:
            raise SystemExit("relative drop mismatch")
        drops.append(rel)
        if rel < 0.005:
            small += 1
        if rel >= 0.01:
            large += 1
    by_cell = {}
    for row in runs:
        by_cell.setdefault((row["m"], row["r"]), []).append(row)
    for cell in cells:
        rows = by_cell[(cell["m"], cell["r"])]
        ms = min(row["M_B"] for row in rows)
        mf = min(row["M_free_ref"] for row in rows)
        if abs(ms - cell["M_sidon_cell"]) > 1e-12 or abs(mf - cell["M_free_cell"]) > 1e-12:
            raise SystemExit("cell spectrum mismatch")
        if abs((mf - ms) - cell["free_minus_sidon"]) > 1e-12:
            raise SystemExit("cell distance mismatch")
    if small >= 18:
        outcome = "supports"
    elif large >= 12:
        outcome = "refutes"
    else:
        outcome = "inconclusive"
    result = {
        "ok": True,
        "outcome": outcome,
        "runs": 24,
        "drops_below_0.5pct": small,
        "drops_at_least_1pct": large,
        "max_relative_drop": max(drops),
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(result, separators=(",", ":")))

if __name__ == "__main__":
    main()
