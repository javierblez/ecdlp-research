DATA = {"task":"T-1976","W":64,"rows":[{"f":"pm_k32_5","k":32,"p":4294967291,"c":5,"mul":14.784,"sqr":15.09,"inv":888.1,"madd":99.13,"dbl":121.9,"B":[923.1,482.5,270.1,162.4,108.6,81.8,74.7,68.0,64.7]},{"f":"mont_general_32","k":32,"p":2654435789,"c":0,"mul":10.215,"sqr":10.209,"inv":511.0,"madd":82.48,"dbl":87.0,"B":[532.4,280.5,161.8,100.6,70.2,55.1,47.6,44.0,42.0]},{"f":"pm_k44_17","k":44,"p":17592186044399,"c":17,"mul":14.107,"sqr":14.282,"inv":1193.8,"madd":101.01,"dbl":122.4,"B":[1277.7,667.1,365.6,215.8,140.0,102.4,83.5,74.1,69.4]},{"f":"mont_general_44","k":44,"p":10872568911929,"c":0,"mul":10.207,"sqr":10.205,"inv":683.6,"madd":71.42,"dbl":87.0,"B":[712.4,370.6,206.9,123.3,81.7,61.0,50.4,45.4,42.6]},{"f":"pm_k52_524289","k":52,"p":4503599626846207,"c":524289,"mul":14.149,"sqr":14.454,"inv":1431.8,"madd":100.6,"dbl":122.6,"B":[1453.9,752.1,405.5,231.4,144.3,100.9,78.8,68.4,69.5]},{"f":"mont_general_52","k":52,"p":2783377641436387,"c":0,"mul":10.152,"sqr":10.041,"inv":823.8,"madd":71.47,"dbl":87.1,"B":[853.1,441.0,241.9,140.8,90.5,65.4,52.6,46.4,43.2]}]}

import json, math

def isprime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else: return False
    return True

def analyze(doc):
    rows = doc["rows"]; assert len(rows) == 6 and sorted(set(r["k"] for r in rows)) == [32,44,52]
    out = []
    for r in rows:
        k, p, c = r["k"], r["p"], r["c"]
        assert p.bit_length() == k and isprime(p)
        if r["f"].startswith("pm"):
            assert c > 0 and p == (1 << k) - c and bin(c).count("1") == 2 and r["f"] == "pm_k%d_%d" % (k, c)
        else:
            assert c == 0 and bin(p - 2).count("1") >= k // 3 and r["f"] == "mont_general_%d" % k
        assert len(r["B"]) == 9 and all(v > 0 and math.isfinite(v) for v in [r["mul"],r["sqr"],r["inv"],r["madd"],r["dbl"]] + r["B"])
        e = p - 2; pop = bin(e).count("1"); alpha = (e.bit_length() - 1) + (pop - 1)
        M, S, I, madd, dbl = r["mul"], r["sqr"], r["inv"], r["madd"], r["dbl"]
        am = I / M; im_err = 100.0 * (alpha - am) / am
        assert abs(im_err) < 2.0
        pp = 7.0 * M + 4.0 * S; pr = madd / pp; pe = 100.0 * (pp - madd) / madd
        dp = 3.0 * M + 7.0 * S; dr = dbl / dp; de = 100.0 * (dp - dbl) / dbl
        assert 0.5 < pr < 0.8 and 0.75 < dr < 0.95
        bs = [1,2,4,8,16,32,64,128,256]; bm = {}
        for b, med in zip(bs, r["B"]):
            pred = (5.0 - 3.0 / b) * M + S + I / b
            ratio = med / pred
            assert 0.45 < ratio < 1.05
            bm[b] = (med, pred, ratio)
        b1 = bm[1][0]; full = alpha * M + 2.0 * M + S
        b1_err = 100.0 * (full - b1) / b1
        assert abs(b1_err) < 5.0
        sh_m = I / (I + 2.0 * M + S); sh_meas = I / b1
        sh_err = 100.0 * (sh_m - sh_meas) / sh_meas
        assert abs(sh_err) < 5.0
        sm = S / M; bstar = (alpha - 3.0) / 5.0; blastar = (am - 3.0) / (2.0 + 3.0 * sm)
        cyc = None
        for lo, hi in zip(bs, bs[1:]):
            if bm[lo][0] >= madd >= bm[hi][0]:
                t = (bm[lo][0] - madd) / (bm[lo][0] - bm[hi][0])
                cyc = 2.0 ** (math.log2(lo) + t * (math.log2(hi) - math.log2(lo)))
                break
        assert cyc is not None
        cr = cyc / blastar; assert 1.2 < cr < 2.2
        u = {b: 6.0 + (alpha - 3.0) / b for b in (1,16,64,256)}
        assert u[1] > 11.0 and u[64] < 11.0 and u[256] < 11.0
        out.append({"f": r["f"], "k": k, "p": p, "c": c, "alpha": alpha, "M": M, "S": S, "I": I,
                    "madd": madd, "dbl": dbl, "I_over_M": am, "I_M_err": im_err,
                    "proj_pred": pp, "proj_ratio": pr, "proj_err": pe,
                    "dbl_pred": dp, "dbl_ratio": dr, "dbl_err": de,
                    "B1": b1, "affB1_pred": full, "affB1_err": b1_err,
                    "share_model": sh_m, "share_meas": sh_meas, "share_err": sh_err,
                    "batch_ratios": [bm[b][2] for b in bs], "B": r["B"],
                    "Bstar_work": bstar, "Bstar_lat": blastar, "Bstar_cycles": cyc,
                    "cycles_over_work": cr, "units": u})
    for k in (32,44,52):
        pm = next(v for v in out if v["k"] == k and v["f"].startswith("pm"))
        mt = next(v for v in out if v["k"] == k and v["f"].startswith("mont"))
        assert 1.25 < pm["M"] / mt["M"] < 1.65
    return out

if __name__ == "__main__":
    analyze(DATA)
    print(json.dumps({"ok": True, "task": "T-1976", "fields": 6, "sizes": [32, 44, 52]}, separators=(",", ":")))
