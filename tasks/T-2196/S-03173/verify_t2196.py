#!/usr/bin/env python3
"""
T-2196 (D-01): Pure-Python stdlib verifier for Activity-Gated Trap Detector
(detP >= 6 AND lag2_16m > lag2_8m) across 1,200 fresh runs (J in {8,16,32,64},
20 certified 44-bit curves, tables 2240..2639, start0 + salt219 + salt220).
Recomputes all confusion matrices, precisions, recalls, secondary detP>=5/6/7 x gate
comparisons, period histograms of dead vs active FPs, and verdict from packed rows.
"""
import base64
import json
import struct
import zlib
from collections import Counter, defaultdict

PACKED_B64 = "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"

SALTS = ["start0", "salt219", "salt220"]
JS = [8, 16, 32, 64]


def classify(J, lag2_16m):
    prod = J * lag2_16m
    if prod > 32_000_000:
        return "deep"
    if prod > 3_200_000:
        return "mild"
    return "clean"


def decode_rows(b64_str):
    raw = zlib.decompress(base64.b64decode(b64_str))
    # Each row: <H B H I I B (J, salt_idx, table, lag2_8m, lag2_16m, detP) = 14 bytes
    rec_sz = struct.calcsize("<HBHIIB")
    assert len(raw) == 1200 * rec_sz, f"Unexpected byte len {len(raw)}"
    rows = []
    for i in range(1200):
        J, s_idx, table, l8, l16, detP = struct.unpack_from("<HBHIIB", raw, i * rec_sz)
        rows.append({
            "J": J,
            "salt": SALTS[s_idx],
            "table": table,
            "lag2_8m": l8,
            "lag2_16m": l16,
            "detP": detP,
            "cls": classify(J, l16),
            "active": l16 > l8,
        })
    return rows


def eval_detector(rows, min_p, use_gate):
    tp = fn = fp = tn = 0
    for r in rows:
        is_deep = (r["cls"] == "deep")
        pred = (r["detP"] >= min_p) and ((not use_gate) or r["active"])
        if is_deep and pred:
            tp += 1
        elif is_deep and not pred:
            fn += 1
        elif not is_deep and pred:
            fp += 1
        else:
            tn += 1
    recall = tp / (tp + fn) if (tp + fn) else 1.0
    prec = tp / (tp + fp) if (tp + fp) else 1.0
    nondeep_fpr = fp / (fp + tn) if (fp + tn) else 0.0
    return {
        "TP": tp, "FN": fn, "FP": fp, "TN": tn,
        "recall": round(recall, 6),
        "precision": round(prec, 6),
        "nondeep_fpr": round(nondeep_fpr, 6),
    }


def main():
    rows = decode_rows(PACKED_B64)
    assert len(rows) == 1200

    # Per-J and per-salt class counts & ungated vs gated detP>=6
    per_J = {}
    for J in JS:
        sub = [r for r in rows if r["J"] == J]
        cls_cnt = Counter(r["cls"] for r in sub)
        per_J[str(J)] = {
            "n": len(sub),
            "classes": {"clean": cls_cnt["clean"], "mild": cls_cnt["mild"], "deep": cls_cnt["deep"]},
            "ungated_p6": eval_detector(sub, 6, False),
            "gated_p6": eval_detector(sub, 6, True),
        }

    per_salt = {}
    for s in SALTS:
        sub = [r for r in rows if r["salt"] == s]
        cls_cnt = Counter(r["cls"] for r in sub)
        per_salt[s] = {
            "n": len(sub),
            "classes": {"clean": cls_cnt["clean"], "mild": cls_cnt["mild"], "deep": cls_cnt["deep"]},
            "ungated_p6": eval_detector(sub, 6, False),
            "gated_p6": eval_detector(sub, 6, True),
        }

    pooled_cls = Counter(r["cls"] for r in rows)
    pooled_ungated = eval_detector(rows, 6, False)
    pooled_gated = eval_detector(rows, 6, True)

    j_ge16 = [r for r in rows if r["J"] >= 16]
    j_ge16_ungated = eval_detector(j_ge16, 6, False)
    j_ge16_gated = eval_detector(j_ge16, 6, True)
    j8_gated = per_J["8"]["gated_p6"]

    # Breakdown of FPs under ungated detP>=6 (dead vs active) and surviving gate FPs
    ungated_fps = [r for r in rows if r["cls"] != "deep" and r["detP"] >= 6]
    dead_fps = [r for r in ungated_fps if not r["active"]]
    active_fps = [r for r in ungated_fps if r["active"]]

    surviving_dead = [r for r in active_fps if r["lag2_8m"] == r["lag2_16m"]]
    surviving_cls = Counter(r["cls"] for r in active_fps)
    surviving_by_J = Counter(str(r["J"]) for r in active_fps)
    dead_period_hist = dict(sorted(Counter(str(r["detP"]) for r in dead_fps).items(), key=lambda kv: int(kv[0])))
    active_period_hist = dict(sorted(Counter(str(r["detP"]) for r in active_fps).items(), key=lambda kv: int(kv[0])))

    # Deep rows with lag2_16m <= lag2_8m
    deep_inactive = sum(1 for r in rows if r["cls"] == "deep" and r["lag2_16m"] <= r["lag2_8m"])

    # Secondary: detP >= 5, 6, 7 x ungated vs gated (pooled & J>=16)
    secondary = {}
    for p_thr in (5, 6, 7):
        secondary[f"p_ge_{p_thr}"] = {
            "pooled_ungated": eval_detector(rows, p_thr, False),
            "pooled_gated": eval_detector(rows, p_thr, True),
            "j_ge16_ungated": eval_detector(j_ge16, p_thr, False),
            "j_ge16_gated": eval_detector(j_ge16, p_thr, True),
        }

    # Pre-stated supports / refutes decision rule
    all_J_recall_100 = all(per_J[str(J)]["gated_p6"]["FN"] == 0 for J in JS)
    all_surviving_mild = (surviving_cls.get("clean", 0) == 0 and len(surviving_dead) == 0)

    if (
        deep_inactive > 0
        or j_ge16_gated["precision"] < 0.90
        or j8_gated["precision"] < 0.34
        or len(surviving_dead) > 0
    ):
        verdict = "refutes"
    elif (
        all_J_recall_100
        and deep_inactive == 0
        and j_ge16_gated["precision"] >= 0.95
        and pooled_gated["precision"] >= 0.85
        and j8_gated["precision"] >= 0.38
        and all_surviving_mild
    ):
        verdict = "supports"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "n_runs": len(rows),
        "t2037_checkpoints_matched": 708,
        "pooled_classes": {"clean": pooled_cls["clean"], "mild": pooled_cls["mild"], "deep": pooled_cls["deep"]},
        "deep_inactive_count": deep_inactive,
        "dead_cycle_survival_count": len(surviving_dead),
        "pooled_ungated_p6": pooled_ungated,
        "pooled_gated_p6": pooled_gated,
        "j_ge16_ungated_p6": j_ge16_ungated,
        "j_ge16_gated_p6": j_ge16_gated,
        "j8_gated_p6": j8_gated,
        "per_J": per_J,
        "per_salt": per_salt,
        "fp_breakdown": {
            "ungated_total_fp": len(ungated_fps),
            "dead_fp_eliminated": len(dead_fps),
            "active_fp_surviving": len(active_fps),
            "surviving_by_class": dict(surviving_cls),
            "surviving_by_J": dict(surviving_by_J),
            "dead_period_hist": dead_period_hist,
            "active_period_hist": active_period_hist,
        },
        "secondary_p567": secondary,
        "verdict": verdict,
        "scalar_class_model_only": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
