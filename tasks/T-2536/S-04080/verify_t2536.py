#!/usr/bin/env python3
import base64, cmath, hashlib, json, math, statistics, time, zlib

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, t = n - 1, 0
    while d % 2 == 0:
        d //= 2
        t += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(t - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

MASK = (1 << 64) - 1

def splitmix(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return x, z ^ (z >> 31)

def rand_sets(r, m, n=100):
    st = (r * 1000003 + m) & MASK
    out = []
    for _ in range(n):
        seen = set()
        lst = []
        while len(lst) < m:
            st, z = splitmix(st)
            a = 1 + z % (r - 1)
            if a not in seen:
                seen.add(a)
                lst.append(a)
        out.append(sorted(lst))
    return out

def matched_sets(r, m, n=100):
    st = (r * 999983 + m) & MASK
    out = []
    for _ in range(n):
        seen = {0}
        lst = [0]
        while len(lst) < m:
            st, z = splitmix(st)
            a = 1 + z % (r - 1)
            if a not in seen:
                seen.add(a)
                lst.append(a)
        out.append(sorted(lst))
    return out

def is_sidon(S, r):
    seen = set()
    for i in S:
        for j in S:
            if i != j:
                d = (i - j) % r
                if d in seen:
                    return False
                seen.add(d)
    return True

def gaps(S, r):
    tab = [cmath.exp(2j * math.pi * t / r) for t in range(r)]
    best_c = 0.0
    best_r = 0.0
    for k in range(1, r):
        z = sum([tab[(k * a) % r] for a in S])
        best_c = max(best_c, abs(z))
        best_r = max(best_r, abs(z.real))
    m = len(S)
    return 1 - best_c / m, 1 - best_r / m

def wilson_lo(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1 + z * z / n
    ctr = (p + z * z / (2 * n)) / den
    hw = (z / den) * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return round(ctr - hw, 4)

def main():
    t0 = time.monotonic()
    raw = zlib.decompress(base64.b64decode(open("t2536_pack2.b64").read().strip()))
    sha = hashlib.sha256(raw).hexdigest()[:16]
    cells = json.loads(raw)
    assert len(cells) == 72
    primes = sorted({c["r"] for c in cells.values()})
    assert len(primes) == 24 and all(is_prime(r) for r in primes)
    for b in (10, 12, 14):
        assert sum(1 for r in primes if r.bit_length() == b) == 8
    feas = {k: c for k, c in cells.items() if c["feasible"]}
    for k, c in cells.items():
        if not c["feasible"]:
            continue
        r, m = c["r"], c["m"]
        assert len(c["sidon"]) == 10 and len(c["gr"][0]) == 100 and len(c["gm"][0]) == 100 and len(c["gs"][0]) == 10
        for S in c["sidon"]:
            assert len(S) == m and len(set(S)) == m and all(0 <= a < r for a in S)
            assert is_sidon(S, r)
    bound_ok = all(c["m"] * (c["m"] - 1) > c["r"] - 1 for c in cells.values() if not c["feasible"] and c["r"] < 993)
    n_pig = sum(1 for c in cells.values() if not c["feasible"] and c["m"] * (c["m"] - 1) > c["r"] - 1)
    n_search = sum(1 for c in cells.values() if not c["feasible"] and c["m"] * (c["m"] - 1) <= c["r"] - 1)
    spot = 0
    for k, c in feas.items():
        r = c["r"]
        rn = rand_sets(r, c["m"])
        mn = matched_sets(r, c["m"])
        assert all(S[0] == 0 and len(set(S)) == c["m"] for S in mn)
        jobs = [("gs", c["sidon"][i], i) for i in range(4)] + [("gm", mn[i], i) for i in range(4)] + [("gr", rn[i], i) for i in range(2)]
        for key, S, idx in jobs:
            g_c, g_r = gaps(S, r)
            ref = c[key]
            assert abs(g_c - ref[0][idx]) < 1e-7 and abs(g_r - ref[1][idx]) < 1e-7, (k, key, idx)
            spot += 1
    out = {"task": "T-2536", "ok": True, "no_sub_sqrt_claim": True, "sha": sha,
           "cells_total": 72, "cells_feasible": len(feas), "spot_recomputed": spot}
    def verdict(med, w10, w1, n):
        if w10 / n >= 0.75 and wilson_lo(w10, n) > 0.60:
            return "supports"
        if med <= 1.03 or w1 / n < 0.55:
            return "refutes"
        return "inconclusive"
    for arm, aname in (("gm", "matched_with_zero"), ("gr", "unmatched_nonzero")):
        for s, name in ((0, "directed"), (1, "symmetric")):
            ra = [statistics.median(c["gs"][s]) / statistics.median(c[arm][s]) for c in feas.values()]
            n = len(ra)
            w10 = sum(1 for x in ra if x >= 1.10)
            w1 = sum(1 for x in ra if x > 1.0)
            med = statistics.median(ra)
            out[aname + "_" + name] = {"median_ratio": round(med, 4), "cells_ge_1.10": w10, "cells_gt_1": w1,
                                       "frac_ge_1.10": round(w10 / n, 4), "wilson_lo_ge_1.10": wilson_lo(w10, n),
                                       "rule_verdict": verdict(med, w10, w1, n)}
    out["bound_infeasible_ok"] = bound_ok
    out["infeasible_pigeonhole"] = n_pig
    out["infeasible_search_failed"] = n_search
    vs = {out["matched_with_zero_directed"]["rule_verdict"], out["matched_with_zero_symmetric"]["rule_verdict"]}
    out["verdict"] = vs.pop() if len(vs) == 1 else "inconclusive"
    out["verify_s"] = round(time.monotonic() - t0, 2)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
