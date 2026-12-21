import json, base64, zlib, math

def analyze():
    raw = "".join(open("synthesis_pack.json.zlib.b85").read().split())
    data = json.loads(zlib.decompress(base64.b85decode(raw)).decode())
    all_rows = []
    for src, key in (("S-02753", "s02753_rows"), ("S-02748", "s02748_rows")):
        for j, salt, l16, detp in data[key]:
            prod = j * l16
            cls = "deep" if prod > 50_000_000 else ("mild" if prod >= 10_000_000 else "clean")
            all_rows.append((src, j, salt, l16, detp, prod, cls))

    by_j = {}
    for src, j, salt, l16, detp, prod, cls in all_rows:
        by_j.setdefault(j, []).append((src, salt, prod, detp, cls))

    per_j_summary = {}
    pts = []
    for j in sorted(by_j):
        grp = by_j[j]
        n = len(grp)
        deep = [r for r in grp if r[4] == "deep"]
        nondeep = [r for r in grp if r[4] != "deep"]
        in_gap = sum(1 for r in grp if 10_000_000 <= r[2] <= 50_000_000)
        d_min = min(r[2] for r in deep) if deep else None
        nd_max = max(r[2] for r in nondeep) if nondeep else None
        per_j_summary[str(j)] = {
            "n": n,
            "deep_count": len(deep),
            "deep_frac": round(len(deep) / n, 4),
            "deep_min": d_min,
            "nondeep_max": nd_max,
            "in_1e7_5e7": in_gap
        }
        if d_min and j >= 32:
            pts.append((math.log(j), math.log(d_min)))

    j40_plus = [r for r in all_rows if r[1] >= 40]
    cm = {}
    for thresh in (6, 7):
        tp = sum(1 for r in j40_plus if r[5] > 50_000_000 and r[3] >= thresh)
        fn = sum(1 for r in j40_plus if r[5] > 50_000_000 and r[3] < thresh)
        fp = sum(1 for r in j40_plus if r[5] <= 50_000_000 and r[3] >= thresh)
        prec = round(tp / (tp + fp), 4) if (tp + fp) else 1.0
        rec = round(tp / (tp + fn), 4) if (tp + fn) else 1.0
        cm[f"detP_ge_{thresh}"] = {"tp": tp, "fn": fn, "fp": fp, "precision": prec, "recall": rec}

    mx = sum(p[0] for p in pts) / len(pts)
    my = sum(p[1] for p in pts) / len(pts)
    slope = sum((p[0] - mx) * (p[1] - my) for p in pts) / sum((p[0] - mx) ** 2 for p in pts)
    intercept = my - slope * mx
    sse = sum((p[1] - (intercept + slope * p[0])) ** 2 for p in pts)

    out = {
        "ok": True,
        "rows_verified": len(all_rows),
        "s02735_j64_strata": len(data["s02735_data_only"]),
        "per_J": per_j_summary,
        "confusion_J_ge_40": cm,
        "ols_log_deep_min_J_ge_32": {"slope": round(slope, 4), "intercept": round(intercept, 4), "sse": round(sse, 4)}
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    analyze()
