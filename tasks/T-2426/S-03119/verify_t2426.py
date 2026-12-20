#!/usr/bin/env python3
"""T-2426 stdlib verifier: recomputes the fresh interpolated-J census analysis
(deep/mild/clean classes, Wilson CIs, salt ratios, AIC fits, pre-registered verdict)."""
import json, lzma, base64, math

def wilson(k, n, z=1.959963984540054):
    p = k/n; den = 1 + z*z/n
    c = (p + z*z/(2*n))/den
    rad = z*math.sqrt((p*(1-p) + z*z/(4*n))/n)/den
    return [round(max(0.0, c-rad), 4), round(min(1.0, c+rad), 4)]

def ols(X, y):
    n = len(y); k = len(X[0])
    A = [[sum(X[i][a]*X[i][b] for i in range(n)) for b in range(k)] for a in range(k)]
    b = [sum(X[i][a]*y[i] for i in range(n)) for a in range(k)]
    for i in range(k):
        piv = A[i][i]
        for j in range(i, k): A[i][j] /= piv
        b[i] /= piv
        for r in range(k):
            if r != i:
                f = A[r][i]
                for j in range(i, k): A[r][j] -= f*A[i][j]
                b[r] -= f*b[i]
    rss = sum((y[i] - sum(X[i][a]*b[a] for a in range(k)))**2 for i in range(n))
    return b, rss

def main():
    txt = open('rows_t2426.lzma.b85').read()
    pack = json.loads(lzma.decompress(base64.b85decode(''.join(txt.split()))).decode())
    assert pack["format"] == "T2426_PACK_V1" and pack["n_rows"] == 2400
    cols = pack["cols"]; rows = [dict(zip(cols, r)) for r in pack["rows"]]
    JS = [36,44,52,60,72,88,112,160]
    per = {}; per_salt = {}
    for J in JS:
        rr = [r for r in rows if r["J"] == J]
        prods = [r["J"]*r["lag2_16m"] for r in rr]
        deep = [p for p in prods if p > 32_000_000]
        mild = [p for p in prods if 3_200_000 < p <= 32_000_000]
        clean = [p for p in prods if p <= 3_200_000]
        per[J] = {"n": len(rr), "deep": len(deep), "mild": len(mild), "clean": len(clean),
                  "frac": round(len(deep)/len(rr), 4), "wilson": wilson(len(deep), len(rr)),
                  "deep_min": min(deep) if deep else None,
                  "nondeep_max": max([p for p in prods if p <= 32_000_000]) if len(deep) < len(rr) else None,
                  "in_1e7_5e7": sum(1 for p in prods if 10_000_000 <= p <= 50_000_000)}
        for s in (0,1,2):
            ss = [r for r in rr if r["salt"] == s]
            d = sum(1 for r in ss if r["J"]*r["lag2_16m"] > 32_000_000)
            per_salt[f"{J},{s}"] = d
    fracs = {J: per[J]["frac"] for J in JS}
    spike = {}
    for J,(lo,hi) in {52:(44,60), 60:(52,72), 72:(60,88)}.items():
        f = fracs[J]; m = max(fracs[lo], fracs[hi])
        spike[str(J)] = {"diff_pp": round(f-m, 4), "ratio": round(f/m, 3) if m > 0 else None,
                         "fires": bool(f-m >= 0.02 or (m > 0 and f/m >= 1.35))}
    salt_ratio = {}
    for J in (60, 72):
        ds = [per_salt[f"{J},{s}"] for s in (0,1,2)]
        mx, mn = max(ds), min(ds)
        salt_ratio[str(J)] = {"deep_by_salt": ds, "ratio": round(mx/mn, 3) if mn > 0 else None,
                              "fires": bool(mx >= 8 and (mn == 0 or mx/mn >= 1.5))}
    cond_a = any(v["fires"] for v in spike.values()) or any(v["fires"] for v in salt_ratio.values())
    xs = [math.log(J) for J in JS]
    ys = [math.log(max(fracs[J], 1e-9)) for J in JS]
    c1, rss1 = ols([[1.0, xs[i]] for i in range(8)], ys)
    c2, rss2 = ols([[1.0, xs[i], max(0.0, xs[i]-math.log(60))] for i in range(8)], ys)
    aic1 = 8*math.log(rss1/8) + 4; aic2 = 8*math.log(rss2/8) + 6
    cond_b = (aic1 - aic2) >= 4.0
    nonincr = all(fracs[JS[i+1]] <= fracs[JS[i]] + 0.01 for i in range(7))
    all_salt_lt = True
    for J in JS:
        ds = [per_salt[f"{J},{s}"] for s in (0,1,2)]
        mx, mn = max(ds), min(ds)
        if (mn > 0 and mx/mn >= 1.35) or (mn == 0 and mx > 0): all_salt_lt = False
    refute = nonincr and all_salt_lt and (aic1 <= aic2 + 2.0)
    supports = cond_a and cond_b
    verdict = "supports" if supports else ("refutes" if refute else "inconclusive")
    first_le2 = next((J for J in JS if fracs[J] <= 0.02), None)
    out = {"ok": True, "task": "T-2426", "rows": len(rows), "per_J": {str(J): per[J] for J in JS},
           "per_J_salt_deep": {f"{J},{s}": per_salt[f"{J},{s}"] for J in JS for s in (0,1,2)},
           "spike": spike, "salt_ratio": salt_ratio, "cond_a": cond_a,
           "aic_single": round(aic1, 3), "aic_broken_knot60": round(aic2, 3), "cond_b": cond_b,
           "nonincr_1pp": nonincr, "all_salt_ratio_lt_1.35": all_salt_lt,
           "verdict": verdict, "first_J_le_2pct": first_le2,
           "first_J_le_2pct_bucket": ("in {88,112}" if first_le2 in (88,112) else
               ("below 88" if first_le2 is not None and first_le2 < 88 else
                ("above 112" if first_le2 is not None else "not reached by J160")))}
    print(json.dumps(out, separators=(',', ':')))

if __name__ == '__main__':
    main()
