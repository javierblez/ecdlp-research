#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2263:
External validation of pure prefix gate B (J*lag2_8m >= 2^24) and gate A (J*lag2_4m >= 2^23)
on 8,700 rows from six verified G6 packs (T-2147, T-2159, T-2164, T-2187, T-2196, T-2186), J=8..512.

Reads only shipped rows_t2263.lzma.b85 and provenance_t2263.json (no peer code executed);
recomputes all pooled, per-pack, per-(pack,salt), and per-J confusion matrices, exact margins,
zero-error threshold interval, A-implies-B relation, cutoff sensitivities, and verdict.

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import base64
import hashlib
import json
import lzma
import struct
from pathlib import Path

PACKS = ["T-2147", "T-2159", "T-2164", "T-2187", "T-2196", "T-2186"]
PACK_SIZES = [1500, 900, 1500, 1200, 1200, 2400]
SALTS = {
    "T-2147": ["start0", "salt213", "salt214"],
    "T-2159": ["start0", "salt215", "salt216"],
    "T-2164": ["start0", "salt215", "salt216"],
    "T-2187": ["start0", "salt139", "salt140"],
    "T-2196": ["start0", "salt219", "salt220"],
    "T-2186": ["salt219", "salt220", "salt221", "salt222", "salt223", "salt224", "salt225", "salt226"],
}

DEEP_TH = 32_000_000
MAG_TH = 4_000_000
CUT_A = 1 << 23  # 8,388,608
CUT_B = 1 << 24  # 16,777,216


def r6(x):
    return round(x, 6) if x is not None else None


def confusion(rs, pred):
    tp = fn = fp = tn = 0
    for r in rs:
        d = r["deep"]
        p = pred(r)
        if d and p:
            tp += 1
        elif d and not p:
            fn += 1
        elif not d and p:
            fp += 1
        else:
            tn += 1
    prec = tp / (tp + fp) if (tp + fp) else None
    rec = tp / (tp + fn) if (tp + fn) else None
    return {
        "n": len(rs),
        "deep": tp + fn,
        "tp": tp,
        "fn": fn,
        "fp": fp,
        "tn": tn,
        "precision": r6(prec),
        "recall": r6(rec),
    }


def main():
    here = Path(__file__).resolve().parent
    prov = json.loads((here / "provenance_t2263.json").read_text())
    assert prov["task"] == "T-2263" and prov["rows"] == 8700 and prov["magic"] == "T2263D01"

    pack_bytes = (here / prov["pack"]).read_bytes()
    assert len(pack_bytes) == prov["bytes"]
    assert hashlib.sha256(pack_bytes).hexdigest() == prov["sha256"]

    raw = lzma.decompress(base64.b85decode(pack_bytes))
    magic, nrows = struct.unpack_from("<8sQ", raw, 0)
    assert magic == b"T2263D01" and nrows == 8700
    assert len(raw) == 16 + 8700 * 22

    rows = []
    pos = 16
    pack_counts = {p: 0 for p in PACKS}
    for _ in range(nrows):
        pc, rp, J, cv, tb, l4, l8, l16, det, sc = struct.unpack_from("<BHHBHIIIBB", raw, pos)
        pos += 22
        assert 0 <= pc < 6
        pack = PACKS[pc]
        assert 0 <= rp < PACK_SIZES[pc]
        assert J in (8, 16, 32, 64, 128, 256, 512)
        assert 0 <= cv < 20 and tb > 0
        assert 0 <= l4 <= l8 <= l16 <= 16_000_000
        assert 0 <= det <= 64
        assert 0 <= sc < len(SALTS[pack])
        prod = J * l16
        rows.append({
            "pack": pack,
            "row_pos": rp,
            "J": J,
            "curve": cv,
            "table": tb,
            "l4": l4,
            "l8": l8,
            "l16": l16,
            "det": det,
            "salt": SALTS[pack][sc],
            "prod": prod,
            "deep": prod > DEEP_TH,
        })
        pack_counts[pack] += 1

    assert pos == len(raw) and len(rows) == 8700
    assert [pack_counts[p] for p in PACKS] == PACK_SIZES

    # Verify per-pack provenance invariants
    for pp in prov["packs"]:
        p = pp["pack"]
        prs = [r for r in rows if r["pack"] == p]
        assert len(prs) == pp["rows"]
        assert sorted(set(r["J"] for r in prs)) == pp["J"]
        assert sorted(set(r["curve"] for r in prs)) == list(range(20))
        assert [r["row_pos"] for r in prs] == list(range(pp["rows"]))

    # Headline totals
    deep_rows = [r for r in rows if r["deep"]]
    nondeep_rows = [r for r in rows if not r["deep"]]
    n_deep = len(deep_rows)
    n_det6 = sum(1 for r in rows if r["det"] >= 6)
    assert n_deep == 850 and n_det6 == 1186

    # Gate predicates (A and B are pure prefix gates: no l16 and no detP)
    pred_F = lambda r: r["det"] >= 6 and r["l16"] >= MAG_TH
    pred_A = lambda r: r["J"] * r["l4"] >= CUT_A
    pred_B = lambda r: r["J"] * r["l8"] >= CUT_B

    conf_F = confusion(rows, pred_F)
    conf_A = confusion(rows, pred_A)
    conf_B = confusion(rows, pred_B)

    assert (conf_F["tp"], conf_F["fn"], conf_F["fp"], conf_F["tn"]) == (734, 116, 0, 7850)
    assert (conf_B["tp"], conf_B["fn"], conf_B["fp"], conf_B["tn"]) == (850, 0, 0, 7850)
    assert (conf_A["tp"], conf_A["fn"], conf_A["fp"], conf_A["tn"]) == (848, 2, 0, 7850)

    # A implies B exact joint table
    a1b1 = sum(1 for r in rows if pred_A(r) and pred_B(r))
    a1b0 = sum(1 for r in rows if pred_A(r) and not pred_B(r))
    a0b1 = sum(1 for r in rows if (not pred_A(r)) and pred_B(r))
    a0b0 = sum(1 for r in rows if (not pred_A(r)) and (not pred_B(r)))
    assert (a1b1, a1b0, a0b1, a0b0) == (848, 0, 2, 7850)

    # Two named J=64 Gate-A FN rows
    fn_A_rows = [r for r in deep_rows if not pred_A(r)]
    assert len(fn_A_rows) == 2
    fn_A_summary = [
        {
            "pack": r["pack"],
            "row_pos": r["row_pos"],
            "J": r["J"],
            "curve": r["curve"],
            "table": r["table"],
            "salt": r["salt"],
            "l4": r["l4"],
            "l8": r["l8"],
            "l16": r["l16"],
            "detP": r["det"],
        }
        for r in fn_A_rows
    ]
    assert fn_A_summary[0]["pack"] == "T-2164" and fn_A_summary[0]["J"] == 64
    assert (fn_A_summary[0]["l4"], fn_A_summary[0]["l8"], fn_A_summary[0]["l16"]) == (85011, 1418344, 4085011)
    assert fn_A_summary[1]["pack"] == "T-2186" and fn_A_summary[1]["J"] == 64
    assert (fn_A_summary[1]["l4"], fn_A_summary[1]["l8"], fn_A_summary[1]["l16"]) == (33122, 1366455, 4033122)

    # Per-pack, per-J, and per-(pack, salt) checks
    per_pack = {}
    for p in PACKS:
        rs = [r for r in rows if r["pack"] == p]
        cB = confusion(rs, pred_B)
        cA = confusion(rs, pred_A)
        cF = confusion(rs, pred_F)
        assert cB["fn"] == 0 and cB["fp"] == 0
        per_pack[p] = {
            "n": len(rs),
            "deep": cB["deep"],
            "B_tp_fn_fp_tn": [cB["tp"], cB["fn"], cB["fp"], cB["tn"]],
            "A_tp_fn_fp_tn": [cA["tp"], cA["fn"], cA["fp"], cA["tn"]],
            "F_tp_fn_fp_tn": [cF["tp"], cF["fn"], cF["fp"], cF["tn"]],
        }

    per_J = {}
    expected_J_deep = {8: (121, 900), 16: (173, 900), 32: (399, 2300), 64: (139, 2000), 128: (15, 1400), 256: (3, 600), 512: (0, 600)}
    for J in (8, 16, 32, 64, 128, 256, 512):
        rs = [r for r in rows if r["J"] == J]
        cB = confusion(rs, pred_B)
        cA = confusion(rs, pred_A)
        cF = confusion(rs, pred_F)
        assert (cB["deep"], len(rs)) == expected_J_deep[J]
        assert cB["fn"] == 0 and cB["fp"] == 0
        per_J[str(J)] = {
            "n": len(rs),
            "deep": cB["deep"],
            "B_tp_fn_fp": [cB["tp"], cB["fn"], cB["fp"]],
            "A_tp_fn_fp": [cA["tp"], cA["fn"], cA["fp"]],
            "F_tp_fn_fp": [cF["tp"], cF["fn"], cF["fp"]],
        }

    ps_count = 0
    ps_B_perfect = 0
    ps_A_fn_groups = []
    for p in PACKS:
        for sname in SALTS[p]:
            rs = [r for r in rows if r["pack"] == p and r["salt"] == sname]
            assert len(rs) > 0
            ps_count += 1
            cB = confusion(rs, pred_B)
            cA = confusion(rs, pred_A)
            if cB["fn"] == 0 and cB["fp"] == 0:
                ps_B_perfect += 1
            if cA["fn"] > 0:
                ps_A_fn_groups.append(f"{p}:{sname}")
    assert ps_count == 23 and ps_B_perfect == 23
    assert ps_A_fn_groups == ["T-2164:salt216", "T-2186:salt225"]

    # Exact separation margins & threshold interval
    b_nd_max = max(r["J"] * r["l8"] for r in nondeep_rows)
    b_dp_min = min(r["J"] * r["l8"] for r in deep_rows)
    a_nd_max = max(r["J"] * r["l4"] for r in nondeep_rows)
    a_dp_min = min(r["J"] * r["l4"] for r in deep_rows)
    prod_nd_max = max(r["prod"] for r in nondeep_rows)
    prod_dp_min = min(r["prod"] for r in deep_rows)
    l16_l8_min = min(r["l16"] / r["l8"] for r in deep_rows)

    assert b_nd_max == 15_999_752 and b_dp_min == 18_184_144
    assert b_nd_max < CUT_B <= b_dp_min
    assert a_nd_max == 7_999_744 and a_dp_min == 2_119_808
    assert prod_nd_max == 31_999_744 and prod_dp_min == 36_469_872
    assert abs(l16_l8_min - 2.000002625) < 1e-9

    # Cutoff sensitivity for Gate B around 2^24
    sens = {}
    for label, fac in [("0.85x", 0.85), ("0.90x", 0.90), ("0.95x", 0.95), ("1.00x", 1.00), ("1.05x", 1.05), ("1.10x", 1.10), ("1.15x", 1.15)]:
        th = fac * CUT_B
        c = confusion(rows, lambda r, t=th: r["J"] * r["l8"] >= t)
        sens[label] = [c["tp"], c["fn"], c["fp"], c["tn"]]
    assert sens["0.95x"] == [850, 0, 22, 7828]
    assert sens["1.00x"] == [850, 0, 0, 7850]
    assert sens["1.10x"] == [818, 32, 0, 7850]

    # Explicit verdict: supports if Gate B has 0 FN & 0 FP everywhere and 2^24 lies strictly inside zero-error interval
    verdict = "supports" if (conf_B["fn"] == 0 and conf_B["fp"] == 0 and b_nd_max < CUT_B <= b_dp_min and ps_B_perfect == 23) else "refutes"
    assert verdict == "supports"

    out = {
        "task": "T-2263",
        "verdict": verdict,
        "all_checks_passed": True,
        "rows_total": 8700,
        "deep_total": n_deep,
        "detP_ge_6_total": n_det6,
        "packs_count": 6,
        "pack_salt_groups_count": ps_count,
        "pack_salt_groups_B_perfect": ps_B_perfect,
        "fixed_gate": conf_F,
        "gate_B": conf_B,
        "gate_A": conf_A,
        "gate_B_saves_fixed_FN": conf_F["fn"] - conf_B["fn"],
        "A_implies_B_joint": {"11": a1b1, "10": a1b0, "01": a0b1, "00": a0b0},
        "A_implies_B": (a1b0 == 0),
        "gate_A_FN_rows": fn_A_summary,
        "margins": {
            "B_nondeep_max_Jl8": b_nd_max,
            "B_deep_min_Jl8": b_dp_min,
            "B_cutoff_2pow24": CUT_B,
            "B_rel_interval_5dp": [round(b_nd_max / CUT_B, 5), round(b_dp_min / CUT_B, 5)],
            "A_nondeep_max_Jl4": a_nd_max,
            "A_deep_min_Jl4": a_dp_min,
            "A_cutoff_2pow23": CUT_A,
            "prod_nondeep_max": prod_nd_max,
            "prod_deep_min": prod_dp_min,
            "deep_l16_over_l8_min": round(l16_l8_min, 7),
        },
        "gate_B_sensitivity_tp_fn_fp_tn": sens,
        "per_pack": per_pack,
        "per_J": per_J,
        "gate_A_FN_pack_salt_groups": ps_A_fn_groups,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
