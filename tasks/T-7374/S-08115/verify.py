#!/usr/bin/env python3
# T-7374: pure-stdlib factor-base m=3 Semaev relation census; deterministic; prefix ECDLP_RESULT_JSON.
import json, math, random, sys, time
SEED = 30301
BITS = [16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18]

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n == q: return True
        if n % q == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def eneg(P, p): return None if P is None else (P[0], (-P[1]) % p)

def eadd(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow((2*y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def emul(k, P, a, p):
    R = None; Q = P
    while k:
        if k & 1: R = eadd(R, Q, a, p)
        Q = eadd(Q, Q, a, p); k >>= 1
    return R

def oncurve(P, a, b, p):
    if P is None: return True
    x, y = P
    return (y*y - (x*x % p * x + a*x + b)) % p == 0

def ptx(x, a, b, p):
    rhs = (x*x % p * x + a*x + b) % p
    if rhs == 0 or pow(rhs, (p - 1)//2, p) != 1: return None
    y = pow(rhs, (p + 1)//4, p)  # p == 3 mod 4
    return (x, y) if y*y % p == rhs else None

def bsgs_prime(P, a, p):
    s = math.isqrt(p); L = max(1, p + 1 - 2*s - 2); U = p + 1 + 2*s + 2
    W = U - L; S = math.isqrt(W) + 1; baby = {}; cur = None
    for j in range(S):
        if cur not in baby: baby[cur] = j
        cur = eadd(cur, P, a, p)
    step = cur; A = emul(L, P, a, p)
    for i in range(W//S + 2):
        j = baby.get(eneg(A, p))
        if j is not None:
            m = L + i*S + j
            if L <= m <= U and is_prime(m) and emul(m, P, a, p) is None: return m
        A = eadd(A, step, a, p)
    return None

def gen_curves():
    rng = random.Random(SEED); out = []
    for tb in BITS:
        while True:
            p = (rng.randrange(1 << (tb - 1), 1 << tb) & ~3) | 3
            if not is_prime(p): continue
            a = rng.randrange(p); b = rng.randrange(p)
            if (4*a*a*a + 27*b*b) % p == 0: continue
            P = None
            for _ in range(300):
                P = ptx(rng.randrange(p), a, b, p)
                if P is not None: break
            if P is None: continue
            r = bsgs_prime(P, a, p)
            if r is None or r == p: continue
            assert oncurve(P, a, b, p) and emul(r, P, a, p) is None and (r - (p + 1))**2 <= 4*p
            out.append({"bits": tb, "p": p, "a": a, "b": b, "r": r, "P": P}); break
    return out

def factor_base(p, a, b):
    # Points with x in [0,B), one canonical point per +-pair: |F| approx B/2.
    rng = random.Random(SEED + p)
    pts = []; best = None; x = 0
    while x < 4000:
        P = ptx(x, a, b, p)
        if P is not None:
            pts.append(P)
            M = len(pts)
            pred = M*(M - 1)*M/(3.0*p)
            diff = abs(pred - 120.0)
            if best is None or diff < best[0]:
                best = (diff, M, x + 1, pred)
            if pred > 135.0: break
        x += 1
    _, M, B, pred = best
    return pts[:M], B, M, pred, pts

def find_relations(pts, B, a, p):
    M = len(pts); seen = set(); pair_hits = 0
    for i in range(M):
        x1, y1 = pts[i]
        for j in range(i + 1, M):
            x2, y2 = pts[j]
            invdx = pow((x2 - x1) % p, -1, p)
            # S1 = Pi + Pj and S2 = Pi - Pj; only x-coordinate needed.
            lp = (y2 - y1) * invdx % p
            xp = (lp*lp - x1 - x2) % p
            lm = (-y2 - y1) * invdx % p
            xm = (lm*lm - x1 - x2) % p
            if xp < B:
                seen.add(tuple(sorted((x1, x2, xp)))); pair_hits += 1
            if xm < B:
                seen.add(tuple(sorted((x1, x2, xm)))); pair_hits += 1
    return seen, pair_hits

def f3(x1, x2, x3, a, b, p):
    return ((x1 - x2)**2 * x3*x3
            - 2 * (((x1*x2 + a) * (x1 + x2)) + 2*b) * x3
            + (x1*x2 - a)**2 - 4*b*(x1 + x2)) % p

def verify_triple(triple, xmap, a, b, p):
    x1, x2, x3 = triple
    P1, P2, P3 = xmap[x1], xmap[x2], xmap[x3]
    if f3(x1, x2, x3, a, b, p) != 0: return False, False
    pats = [(1,1,1),(1,-1,1),(-1,1,1),(-1,-1,1)]
    exact = False
    for s1, s2, s3 in pats:
        A = P1 if s1 == 1 else eneg(P1, p)
        Bp = P2 if s2 == 1 else eneg(P2, p)
        Cp = P3 if s3 == 1 else eneg(P3, p)
        if eadd(eadd(A, Bp, a, p), Cp, a, p) is None:
            exact = True; break
    return exact, True

def main():
    t0 = time.time(); curves = gen_curves()
    rows = []; tot_obs = 0; tot_pred = 0.0; fail_rel = 0; fail_f3 = 0; tot_hits = 0
    for ci, c in enumerate(curves):
        p, a, b, r = c["p"], c["a"], c["b"], c["r"]
        pts_all, B, M, pred, _ = factor_base(p, a, b)
        # pts_all has exactly M points with x < B (since B = x_last + 1)
        assert len(pts_all) == M and all(0 <= P[0] < B and oncurve(P, a, b, p) for P in pts_all)
        xmap = {P[0]: P for P in pts_all}; assert len(xmap) == M
        seen, pair_hits = find_relations(pts_all, B, a, p)
        bad = 0; badf = 0; pats_ok = 0
        for tr in seen:
            ex, f3ok = verify_triple(tr, xmap, a, b, p)
            if not ex: bad += 1
            if not f3ok: badf += 1
            if ex and f3ok: pats_ok += 1
        obs = len(seen); fail_rel += bad; fail_f3 += badf; tot_hits += pair_hits
        tot_obs += obs; tot_pred += pred
        rows.append({"index": ci, "p_bits": c["bits"], "p": p, "a": a, "b": b, "r": r,
                     "F_size": M, "B": B, "N_pred": pred, "observed": obs,
                     "ratio": obs / pred if pred else None, "pair_hits": pair_hits,
                     "verified_exact": pats_ok, "failed_exact": bad, "failed_f3": badf})
    ratio = tot_obs / tot_pred if tot_pred else 0.0
    z = (tot_obs - tot_pred) / math.sqrt(tot_pred) if tot_pred > 0 else 0.0
    all_checks = fail_rel == 0 and fail_f3 == 0
    if 0.85 <= ratio <= 1.15 and all_checks: verdict = "supports"
    elif (ratio < 0.75 or ratio > 1.25) and abs(z) > 3: verdict = "refutes"
    else: verdict = "inconclusive"
    out = {"ok": all_checks and len(curves) == 12, "task": "T-7374", "seed": SEED,
           "curves": len(curves), "p_bits": [c["bits"] for c in curves],
           "pooled_observed": tot_obs, "pooled_expected": tot_pred, "pooled_ratio": ratio,
           "twosign_expected": 2.0 * tot_pred, "twosign_ratio": tot_obs / (2.0 * tot_pred),
           "pooled_z": z, "failed_exact": fail_rel, "failed_f3": fail_f3,
           "pair_hits_raw": tot_hits, "verdict": verdict, "no_sub_sqrt_claim": True,
           "elapsed_s": round(time.time() - t0, 3), "rows": rows,
           "note": "one canonical point per +-pair (x-class), so |F| approx B/2; exact unordered x-triple dedup"}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
