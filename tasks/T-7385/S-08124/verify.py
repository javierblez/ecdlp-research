#!/usr/bin/env python3
# T-7385: pure-stdlib C3-orbit quotient 3-summand (f4) relation census on j=0 curves.
import json, math, random, sys, time
SEED = 728704
B = 25
NTARG = 400
BITS = [16, 16, 16, 17, 17, 17, 18, 18, 18, 18]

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

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if p % 4 == 3: return pow(a, (p + 1)//4, p)
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1)//2, p) != p - 1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1)//2, p)
    while t != 1:
        i, t2 = 1, t*t % p
        while t2 != 1:
            t2 = t2*t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r*b % p, t*b*b % p, b*b % p, i
    return r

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
    if k == 0 or P is None: return None
    R = None; Q = P
    while k:
        if k & 1: R = eadd(R, Q, a, p)
        Q = eadd(Q, Q, a, p); k >>= 1
    return R

def oncurve(P, a, b, p):
    if P is None: return True
    x, y = P
    return (y*y - (x*x % p * x + a*x + b)) % p == 0

def corners_traces(p):
    # 4p = A^2 + 27 B^2 (A == 1 mod 3): six traces +-|A|, +-|(A+9B)/2|, +-|(A-9B)/2|
    for b in range(1, math.isqrt(4*p//27) + 2):
        s = 4*p - 27*b*b
        if s < 0: continue
        a = math.isqrt(s)
        if a*a == s and a > 0:
            if a % 3 == 2: a = -a
            if a % 3 != 1: continue
            ms = sorted(set([abs(a), abs((a + 9*b)//2), abs((a - 9*b)//2)]))
            return (a, b, ms)
    return None

def find_b_P(p, r, a=0):
    # find b and nonzero P on y^2 = x^3 + b with [r]P = O; r prime => #E = r by Hasse uniqueness
    for b in range(1, p):
        P = None
        for x in range(p):
            rhs = (x*x*x + b) % p
            if rhs == 0 or pow(rhs, (p - 1)//2, p) != 1: continue
            y = sqrt_mod(rhs, p)
            if y*y % p != rhs or y == 0: continue
            P = (x, y); break
        if P is None: continue
        if emul(r, P, 0, p) is None:
            return b, P
    return None

def gen_curves():
    rng = random.Random(SEED); out = []
    for tb in BITS:
        while True:
            p = rng.randrange(1 << (tb - 1), 1 << tb) | 1
            if p % 3 != 1 or not is_prime(p): continue
            ct = corners_traces(p)
            if ct is None: continue
            A, Bc, ms = ct
            r = None
            for m in ms:
                for t in (m, -m):
                    cand = p + 1 - t
                    if cand > 3 and cand != p and is_prime(cand) and cand % 3 == 1 and (1 << (tb - 1)) <= cand < (1 << tb):
                        r = cand; break
                if r is not None: break
            if r is None: continue
            bp = find_b_P(p, r)
            if bp is None: continue
            b, P = bp
            assert oncurve(P, 0, b, p) and emul(r, P, 0, p) is None and (r - (p + 1))**2 <= 4*p
            assert A*A + 27*Bc*Bc == 4*p and A*A + 3*(3*Bc)*(3*Bc) == 4*p
            out.append({"bits": tb, "p": p, "b": b, "r": r, "P": P, "A": A, "Bc": Bc, "traces": ms}); break
    return out

def find_omega(p):
    h = 2
    while True:
        w = pow(h, (p - 1)//3, p)
        if w != 1:
            assert pow(w, 3, p) == 1 and (w*w + w + 1) % p == 0
            return w
        h += 1

def bsgs_dlog(Q, P, order, a, p):
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table: table[cur] = j
        cur = eadd(cur, P, a, p)
    factor = eneg(emul(m, P, a, p), p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            ans = (i*m + table[gamma]) % order
            if emul(ans, P, a, p) == Q: return ans
        gamma = eadd(gamma, factor, a, p)
    return None

def make_fx(p, b, rng):
    xs = []; used = set()
    while len(xs) < B:
        x = rng.randrange(1, p)
        if x in used: continue
        rhs = (x*x*x + b) % p
        if rhs == 0 or pow(rhs, (p - 1)//2, p) != 1: continue
        y = sqrt_mod(rhs, p)
        if y*y % p != rhs or y == 0: continue
        used.add(x); xs.append(x)
    pts = [(x, sqrt_mod((x*x*x + b) % p, p)) for x in xs]
    return xs, pts

def make_fu(p, b, omega, rng):
    orbits = []; used_u = set(); xs = []; pts = []; orb_of = {}; exp_of = {}
    while len(orbits) < B:
        x = rng.randrange(1, p)
        u = x*x % p * x % p
        if u == 0 or u in used_u: continue
        rhs = (u + b) % p
        if rhs == 0 or pow(rhs, (p - 1)//2, p) != 1: continue
        y = sqrt_mod(rhs, p)
        if y*y % p != rhs: continue
        roots = [x, omega*x % p, omega*omega % p * x % p]
        assert len(set(roots)) == 3 and all(z != 0 for z in roots)
        idx = len(orbits); orbits.append(u); used_u.add(u)
        for e, z in enumerate(roots):
            orb_of[len(xs)] = idx; exp_of[len(xs)] = e
            xs.append(z); pts.append((z, y))
    assert len(set(xs)) == 3*B
    return xs, pts, orbits, orb_of, exp_of

def build_pair_table(pts, p):
    N = len(pts); tab = {}
    for i in range(N):
        xi, yi = pts[i]
        for j in range(i + 1, N):
            xj, yj = pts[j]
            for si in (1, -1):
                P = (xi, yi) if si == 1 else (xi, (-yi) % p)
                for sj in (1, -1):
                    Q = (xj, yj) if sj == 1 else (xj, (-yj) % p)
                    S = eadd(P, Q, 0, p)
                    assert S is not None
                    tab.setdefault(S, []).append((i, j, si, sj))
    return tab

def target_hits(R, pts, tab, p):
    N = len(pts); hits = {}; fails = 0; trivial = 0; verifications = 0
    for k in range(N):
        xk, yk = pts[k]
        for sk in (1, -1):
            # T = R - sk*P_k
            if sk == 1:
                T = eadd(R, (xk, (-yk) % p), 0, p)
            else:
                T = eadd(R, (xk, yk), 0, p)
            if T is None: continue
            cand = tab.get(T)
            if not cand: continue
            for i, j, si, sj in cand:
                if i == k or j == k: continue
                key = tuple(sorted((i, j, k)))
                if key in hits: continue
                # exact closure + trivial-inverse-cancellation check
                Pi = (pts[i][0], pts[i][1] if si == 1 else (-pts[i][1]) % p)
                Pj = (pts[j][0], pts[j][1] if sj == 1 else (-pts[j][1]) % p)
                Pk = (pts[k][0], pts[k][1] if sk == 1 else (-pts[k][1]) % p)
                S = eadd(eadd(Pi, Pj, 0, p), Pk, 0, p)
                verifications += 1
                if S != R: fails += 1; continue
                if Pi is None or Pj is None or Pk is None or Pi == eneg(Pj, p) or Pi == eneg(Pk, p) or Pj == eneg(Pk, p):
                    trivial += 1; continue
                hits[key] = ((i, si), (j, sj), (k, sk))
    return hits, verifications, fails, trivial

def solve_linear(rows, B, r):
    # rows: list (sparse dict or dense list, rhs); return (rank, solution vector or None, inconsistent)
    basis = [None] * B
    rank = 0; inconsistent = 0
    for row, rhs in rows:
        v = [0]*B if isinstance(row, dict) else row[:]
        if isinstance(row, dict):
            for c, val in row.items(): v[c] = (v[c] + val) % r
        bb = rhs % r
        for pc in range(B):
            if v[pc] and basis[pc] is not None:
                f = v[pc]; br, bv = basis[pc]
                for c in range(pc, B): v[c] = (v[c] - f*br[c]) % r
                bb = (bb - f*bv) % r
        pc = next((c for c in range(B) if v[c]), None)
        if pc is None:
            if bb % r != 0: inconsistent += 1
            continue
        inv = pow(v[pc], -1, r)
        for c in range(B): v[c] = v[c]*inv % r
        bb = bb*inv % r
        for q in range(B):
            if basis[q] is not None and q != pc and basis[q][0][pc]:
                f = basis[q][0][pc]; br, bv = basis[q]
                for c in range(B): br[c] = (br[c] - f*v[c]) % r
                basis[q] = (br, (bv - f*bb) % r)
        basis[pc] = (v, bb); rank += 1
    if rank != B: return rank, None, inconsistent
    sol = [basis[c][1] for c in range(B)]
    return rank, sol, inconsistent

def bootstrap_ci(hu, hx, seed=7385, reps=5000):
    rng = random.Random(seed); n = len(hu); vals = []
    for _ in range(reps):
        su = sx = 0
        for _ in range(n):
            i = rng.randrange(n); su += hu[i]; sx += hx[i]
        if sx > 0: vals.append(su / sx)
    vals.sort()
    if not vals: return None
    lo = vals[int(0.025*(len(vals) - 1))]; hi = vals[int(0.975*(len(vals) - 1))]
    return [lo, hi]

def main():
    t0 = time.time(); curves = gen_curves()
    per = []; tot_hu = 0; tot_hx = 0; recoveries = 0; total_fail = 0; total_trivial = 0
    pred = math.comb(3*B, 3) / math.comb(B, 3)
    for ci, c in enumerate(curves):
        p, b, r, P = c["p"], c["b"], c["r"], c["P"]
        omega = find_omega(p); phiP = ((omega*P[0]) % p, P[1])
        assert oncurve(phiP, 0, b, p)
        lam = bsgs_dlog(phiP, P, r, 0, p)
        assert lam is not None and (lam*lam + lam + 1) % r == 0 and emul(lam, P, 0, p) == phiP
        rng_x = random.Random(SEED + 1009*ci + 11); rng_u = random.Random(SEED + 1009*ci + 23)
        rng_t = random.Random(SEED + 1009*ci + 37); rng_k = random.Random(SEED + 1009*ci + 53)
        fx_x, fx_pts = make_fx(p, b, rng_x)
        fu_x, fu_pts, orbits, orb_of, exp_of = make_fu(p, b, omega, rng_u)
        # build pair tables
        tab_x = build_pair_table(fx_pts, p); tab_u = build_pair_table(fu_pts, p)
        # 400 distinct deterministic targets R = [c]P
        cs = []; seen_c = set()
        while len(cs) < NTARG:
            cc = rng_t.randrange(1, r)
            if cc in seen_c: continue
            seen_c.add(cc); cs.append(cc)
        targets = [(cc, emul(cc, P, 0, p)) for cc in cs]
        hits_u = 0; hits_x = 0; ver_u = ver_x = 0; fail_u = fail_x = 0; triv_u = triv_x = 0
        u_relations = []  # (sparse row, rhs c)
        lam_pow = [1, lam, lam*lam % r]
        for cc, R in targets:
            hu, vu, fu_fail, tu = target_hits(R, fu_pts, tab_u, p)
            hx, vx, fx_fail, tx = target_hits(R, fx_pts, tab_x, p)
            hits_u += len(hu); hits_x += len(hx); ver_u += vu; ver_x += vx
            fail_u += fu_fail; fail_x += fx_fail; triv_u += tu; triv_x += tx
            for key, signs in hu.items():
                coeff = {}
                for idx, sgn in signs:
                    orb = orb_of[idx]; e = exp_of[idx]
                    val = (sgn * lam_pow[e]) % r
                    coeff[orb] = (coeff.get(orb, 0) + val) % r
                coeff = {q: v for q, v in coeff.items() if v % r}
                if coeff: u_relations.append((coeff, cc))
        total_fail += fail_u + fail_x; total_trivial += triv_u + triv_x
        tot_hu += hits_u; tot_hx += hits_x
        # solve B-column lambda-weighted linear system for factor-base logs
        rank, sol, incons = solve_linear(u_relations, B, r)
        # verify all equations and find fresh synthetic Q=[k]P decomposition
        eq_ok = 0
        if sol is not None:
            eq_ok = sum(1 for row, rhs in u_relations if sum(val*sol[q] for q, val in row.items()) % r == rhs % r)
            assert eq_ok == len(u_relations) and incons == 0
        recovered = False; k_try = None; k_rec = None; q_verts = None
        if sol is not None:
            for attempt in range(200):
                k = rng_k.randrange(1, r); Q = emul(k, P, 0, p)
                hq, vq, fq, tq = target_hits(Q, fu_pts, tab_u, p)
                if hq:
                    key = next(iter(hq)); signs = hq[key]
                    val = sum((sgn * lam_pow[exp_of[idx]]) * sol[orb_of[idx]] for idx, sgn in signs) % r
                    if (val == k) and (emul(val, P, 0, p) == Q):
                        recovered = True; k_try = k; k_rec = val; q_verts = signs
                    break
        if recovered: recoveries += 1
        per.append({"index": ci, "p_bits": c["bits"], "p": p, "b": b, "r": r, "P": [P[0], P[1]],
                    "cornacchia_A": c["A"], "cornacchia_B": c["Bc"], "cornacchia_B_std": 3*c["Bc"], "omega": omega, "lambda": lam,
                    "hits_Fx": hits_x, "hits_Fu": hits_u, "hits_ratio": hits_u/hits_x if hits_x else None,
                    "verifications_Fu": ver_u, "verifications_Fx": ver_x,
                    "failed_Fu": fail_u, "failed_Fx": fail_x, "trivial_cancel_Fu": triv_u, "trivial_cancel_Fx": triv_x,
                    "linear_rank": rank, "graded_relations": len(u_relations), "eq_consistent": eq_ok,
                    "recovered": recovered, "k_try": k_try, "k_rec": k_rec})
    ratio = tot_hu / tot_hx if tot_hx else None
    ci95 = bootstrap_ci([x["hits_Fu"] for x in per], [x["hits_Fx"] for x in per])
    rel_err = abs(ratio / pred - 1.0) if ratio is not None else None
    cond_band = ratio is not None and 25.0 <= ratio <= 34.0
    cond_agree = rel_err is not None and rel_err <= 0.10
    cond_rec = recoveries >= 5
    cond_clean = total_fail == 0 and total_trivial == 0
    verdict = "supports" if (cond_band and cond_agree and cond_rec and cond_clean) else "refutes"
    out = {"ok": cond_band and cond_agree and cond_rec and cond_clean and len(curves) == 10,
           "task": "T-7385", "seed": SEED, "curves": len(curves), "B": B, "targets_per_curve": NTARG,
           "targets_total": len(curves) * NTARG, "hits_Fx_total": tot_hx, "hits_Fu_total": tot_hu,
           "pooled_ratio": ratio, "prediction_comb": pred, "relative_error": rel_err,
           "paired_bootstrap_95ci": ci95, "paired_bootstrap_reps": 5000,
           "recoveries": recoveries, "total_failed_hits": total_fail, "total_trivial_cancellations": total_trivial,
           "verdict": verdict, "no_sub_sqrt_claim": True, "elapsed_s": round(time.time() - t0, 3),
           "barrier_note": "B=25 orbit columns cover 3B=75 x-coordinates: 3x factor-base shift; S_4 partial degree 4 -> 12 per u_i (3^3=27x Bezout blow-up), so no asymptotic exponent change and no o(sqrt(r)) claim.",
           "rows": per}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
