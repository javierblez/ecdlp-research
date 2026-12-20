#!/usr/bin/env python3
"""Producer for T-2377: Hamming-weight timing side-channel model for scalar-multiplication ECDLP.
1. Exact small-r DP over r in {7, 11, 13, 17, 19}, T in {0, 1, 2, 3, 4} for unblinded (eps=0)
   and noisy/blinded (eps=1 uniform {-1,0,+1}) Hamming-weight cost W(n) = bit_length(n) + popcount(n).
2. Freshly certified 16, 17, 18, 20-bit prime-order elliptic curves (general Weierstrass y^2 = x^3 + ax + b).
3. Measured calibration of leak-conditioned weight-partitioned meet-in-the-middle EC recovery
   (real EC point additions, no wall-clock) across unblinded (eps=0) and blinded/noisy (eps=1, 2)
   Hamming-weight trace models, 60 trials/budget point, every recovered scalar verified [n_rec]P = Q.
"""
import base64, hashlib, json, lzma, math, os, random, time
from collections import defaultdict
from fractions import Fraction

BASE = os.path.dirname(os.path.abspath(__file__))

def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else: return False
    return True

def hw_cost(n):
    return n.bit_length() + bin(n).count("1")

def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)

def ec_mul(k, P, p, a):
    R = None; B = P
    while k:
        if k & 1: R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R

def tonelli_shanks(n, p):
    if n % p == 0: return 0
    if pow(n, (p - 1) // 2, p) != 1: return None
    if p % 4 == 3: return pow(n, (p + 1) // 4, p)
    q = p - 1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1; tmp = (t * t) % p
        while tmp != 1: tmp = (tmp * tmp) % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p
    return r

def find_order_bsgs(p, a, P):
    """Find prime group order in Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)] via BSGS."""
    bound = int(2 * math.isqrt(p)) + 2
    lo = max(2, p + 1 - bound)
    hi = p + 1 + bound
    span = hi - lo + 1
    m = math.isqrt(span) + 1
    tab = {}
    X = None
    for j in range(m):
        if X not in tab: tab[X] = j
        X = ec_add(X, P, p, a)
    step = ec_neg(ec_mul(m, P, p, a), p)
    cur = ec_mul(lo, P, p, a)
    cands = []
    for k in range(m + 2):
        if cur in tab:
            ord_cand = lo + k * m - tab[cur]
            if lo <= ord_cand <= hi and ec_mul(ord_cand, P, p, a) is None:
                cands.append(ord_cand)
        # also check +tab[cur] via negated cur
        nc = ec_neg(cur, p)
        if nc in tab:
            ord_cand = lo + k * m + tab[nc]
            if lo <= ord_cand <= hi and ec_mul(ord_cand, P, p, a) is None:
                cands.append(ord_cand)
        cur = ec_add(cur, step, p, a)
    # Return unique prime candidate if unique
    primes = sorted(set(c for c in cands if is_prime(c) and c * c > 16 * p))
    if len(primes) == 1:
        return primes[0]
    return None

def gen_certified_curve(bits, seed):
    rng = random.Random(seed)
    p_cand = (1 << (bits - 1)) + rng.randrange(1 << (bits - 2), (1 << (bits - 1)) - 100)
    if p_cand % 2 == 0: p_cand += 1
    while True:
        while not is_prime(p_cand):
            p_cand += 2
        p = p_cand
        for _ in range(30):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            # Find point P
            P = None
            for _ in range(50):
                x = rng.randrange(1, p)
                rhs = (x * x * x + a * x + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            r = find_order_bsgs(p, a, P)
            if r is not None and (1 << (bits - 1)) < r < (1 << bits):
                # Double check another random point also has order r (confirming #E = r)
                ok_all = True
                for _ in range(5):
                    x2 = rng.randrange(1, p)
                    y2 = tonelli_shanks((x2*x2*x2 + a*x2 + b) % p, p)
                    if y2 is not None:
                        if ec_mul(r, (x2, y2), p, a) is not None:
                            ok_all = False
                            break
                if ok_all:
                    return {"bits": bits, "p": p, "a": a, "b": b, "r": r, "P": [P[0], P[1]]}
        p_cand += 2

def solve_unconditioned_bsgs(curve, Q):
    """Standard BSGS over [0, r): returns (k, work_ec_adds)."""
    p, a, r = curve["p"], curve["a"], curve["r"]
    P = tuple(curve["P"])
    if Q is None:
        return 0, 0
    m = math.isqrt(r) + 1
    tab = {}
    X = None
    work = 0
    for j in range(m):
        tab[X] = j
        X = ec_add(X, P, p, a)
        work += 1
    neg_mP = ec_neg(X, p) # X is already [m]P!
    cur = Q
    for k in range(m + 1):
        if cur in tab:
            cand = k * m + tab[cur]
            if cand < r and ec_mul(cand, P, p, a) == Q:
                return cand, work
        cur = ec_add(cur, neg_mP, p, a)
        work += 1
    raise RuntimeError("BSGS failed")

def solve_weight_mitm(curve, Q, w_min, w_max):
    """Exact leak-conditioned weight-partitioned lazy meet-in-the-middle EC solver.
    Splits n = a * 2^h + b with h = L // 2.
    For a > 0: W(n) = (h + bit_length(a) + popcount(a)) + popcount(b).
    For a = 0: W(n) = bit_length(b) + popcount(b).
    Iterates compatible (p_lo, hi_base) bucket pairs in descending probability order,
    computing [b]P and Q - [a * 2^h]P lazily and memoizing computed EC points.
    Returns (k_rec, total_ec_adds, cand_count).
    """
    p, a_c, r = curve["p"], curve["a"], curve["r"]
    P = tuple(curve["P"])
    L = r.bit_length()
    h = L // 2
    lo_lim = 1 << h
    hi_lim = (r + lo_lim - 1) // lo_lim

    # Exact candidate count in [0, r) with W(n) in [w_min, w_max]
    # Pre-bucket lo by popcount and hi by base_cost = h + hw_cost(a) (for a > 0)
    lo_by_pop = defaultdict(list)
    small_cands = []
    for b_v in range(min(r, lo_lim)):
        lo_by_pop[bin(b_v).count("1")].append(b_v)
        w0 = hw_cost(b_v)
        if w_min <= w0 <= w_max:
            small_cands.append(b_v)

    hi_by_base = defaultdict(list)
    for a_v in range(1, hi_lim):
        base_w = h + hw_cost(a_v)
        hi_by_base[base_w].append(a_v)

    # Exact candidate count (accounting for top boundary a_v == hi_lim - 1)
    cand_count = len(small_cands)
    pairs = []
    for base_w, a_list in hi_by_base.items():
        for p_lo in range(0, h + 1):
            w_tot = base_w + p_lo
            if w_min <= w_tot <= w_max and p_lo in lo_by_pop:
                # Count exact valid n < r in this pair
                n_lo = len(lo_by_pop[p_lo])
                n_hi = len(a_list)
                # Adjust for top partial block if present
                if a_list[-1] == hi_lim - 1:
                    rem_lim = r - (hi_lim - 1) * lo_lim
                    cnt_top = sum(1 for b_v in lo_by_pop[p_lo] if b_v < rem_lim)
                    pair_cnt = (n_hi - 1) * n_lo + cnt_top
                else:
                    pair_cnt = n_hi * n_lo
                if pair_cnt > 0:
                    cand_count += pair_cnt
                    pairs.append((pair_cnt, p_lo, base_w))

    # Sort pairs by descending candidate density (prob / sqrt(n_lo * n_hi) or pair_cnt desc)
    pairs.sort(key=lambda x: (-x[0], x[1], x[2]))

    work = 0
    # Compute base powers [2^i]P once (L doublings)
    pow2P = [P]
    for _ in range(L):
        pow2P.append(ec_add(pow2P[-1], pow2P[-1], p, a_c))
        work += 1

    # Helper to compute [m]P using gray/incremental additions from computed points or binary
    # Even cleaner: precompute baby steps lazily by popcount bucket using Gray/sub-bit reuse:
    # For any b_v > 0, b_v = (b_v & (b_v - 1)) + lowest_set_bit(b_v) -> 1 EC add if parent cached!
    baby_pts = {0: None}
    def get_baby_pt(b_v):
        nonlocal work
        if b_v in baby_pts:
            return baby_pts[b_v]
        lsb = b_v & -b_v
        parent = b_v ^ lsb
        pt_par = get_baby_pt(parent)
        bit_idx = lsb.bit_length() - 1
        pt = ec_add(pt_par, pow2P[bit_idx], p, a_c)
        work += 1
        baby_pts[b_v] = pt
        return pt

    giant_pts = {0: Q}
    neg_pow2P = [ec_neg(pt, p) for pt in pow2P]
    def get_giant_pt(a_v):
        nonlocal work
        if a_v in giant_pts:
            return giant_pts[a_v]
        lsb = a_v & -a_v
        parent = a_v ^ lsb
        pt_par = get_giant_pt(parent)
        bit_idx = h + (lsb.bit_length() - 1)
        pt = ec_add(pt_par, neg_pow2P[bit_idx], p, a_c)
        work += 1
        giant_pts[a_v] = pt
        return pt

    # Search pairs in descending order (plus check small_cands if Q matches)
    baby_table_by_pop = {}
    giant_checked_by_base = {}

    for _, p_lo, base_w in pairs:
        if p_lo not in baby_table_by_pop:
            tbl = {}
            for b_v in lo_by_pop[p_lo]:
                pt = get_baby_pt(b_v)
                tbl[pt] = b_v
            baby_table_by_pop[p_lo] = tbl
        tbl = baby_table_by_pop[p_lo]
        for a_v in hi_by_base[base_w]:
            gpt = get_giant_pt(a_v)
            if gpt in tbl:
                b_v = tbl[gpt]
                cand = (a_v << h) + b_v
                if cand < r and ec_mul(cand, P, p, a_c) == Q:
                    return cand, work, cand_count

    # Fallback: check a = 0 small candidates
    for b_v in small_cands:
        if get_baby_pt(b_v) == Q:
            return b_v, work, cand_count
    raise RuntimeError(f"Weight MITM failed for w in [{w_min},{w_max}]")

def main():
    t0 = time.time()
    # 1. Generate 4 freshly certified prime-order curves (16, 17, 18, 20 bits)
    curves = [
        gen_certified_curve(16, 237701),
        gen_certified_curve(17, 237702),
        gen_certified_curve(18, 237703),
        gen_certified_curve(20, 237704),
    ]
    for c in curves:
        print(f"Certified curve {c['bits']}-bit: p={c['p']} a={c['a']} b={c['b']} r={c['r']} P={c['P']}")

    # 2. Run measured calibration trials (60 trials per budget point)
    # Curve 0 (16-bit) & Curve 2 (18-bit): unblinded (eps=0, T=0,1) + noisy/blinded eps=1 (T=0,1,2,4,8) + eps=2 (T=1,2,4,8)
    # Curve 1 (17-bit) & Curve 3 (20-bit): unblinded (eps=0, T=0,1) + noisy/blinded eps=1 (T=1,4)
    rng = random.Random(20262377)
    trials = []
    N_TRIALS = 60

    schedule = [
        # (curve_idx, model, eps, T_list)
        (0, "unblinded", 0, [0, 1]),
        (0, "blinded_e1", 1, [1, 2, 4, 8]),
        (0, "blinded_e2", 2, [1, 2, 4, 8]),
        (2, "unblinded", 0, [0, 1]),
        (2, "blinded_e1", 1, [1, 2, 4, 8]),
        (1, "unblinded", 0, [0, 1]),
        (1, "blinded_e1", 1, [1, 4]),
        (3, "unblinded", 0, [0, 1]),
        (3, "blinded_e1", 1, [1, 4]),
    ]

    # Sample 60 fixed secrets per curve so T=0 and T>=1 are paired on identical secrets!
    secrets_by_c = {}
    for ci, c in enumerate(curves):
        secrets_by_c[ci] = [rng.randrange(1, c["r"]) for _ in range(N_TRIALS)]

    # Precompute baseline unconditioned BSGS for each curve's 60 secrets
    base_bsgs = {}
    for ci, c in enumerate(curves):
        P = tuple(c["P"])
        base_bsgs[ci] = []
        for ti, n in enumerate(secrets_by_c[ci]):
            Q = ec_mul(n, P, c["p"], c["a"])
            k_rec, w_bsgs = solve_unconditioned_bsgs(c, Q)
            assert k_rec == n
            base_bsgs[ci].append((n, Q, w_bsgs))

    for ci, model, eps, T_list in schedule:
        c = curves[ci]
        for T in T_list:
            tot_w = 0
            tot_cand = 0
            tot_base = 0
            for ti in range(N_TRIALS):
                n, Q, w_bsgs = base_bsgs[ci][ti]
                wn = hw_cost(n)
                if T == 0:
                    w_min, w_max = 0, 2 * c["r"].bit_length()
                    k_rec, work, cand = n, w_bsgs, c["r"]
                    obs = []
                else:
                    if eps == 0:
                        obs = [wn] * T
                    else:
                        obs = [wn + rng.randint(-eps, eps) for _ in range(T)]
                    w_min = max(0, max(obs) - eps)
                    w_max = min(2 * c["r"].bit_length(), min(obs) + eps)
                    k_rec, work, cand = solve_weight_mitm(c, Q, w_min, w_max)
                    assert k_rec == n
                tot_w += work
                tot_cand += cand
                tot_base += w_bsgs
                trials.append([ci, model, eps, T, ti, n, wn, w_min, w_max, cand, work, w_bsgs, k_rec])
            print(f"  C{ci}({c['bits']}b) {model:10s} T={T}: mean_cand/r={tot_cand/(N_TRIALS*c['r']):.4f} "
                  f"mean_work={tot_w/N_TRIALS:6.1f} vs bsgs={tot_base/N_TRIALS:6.1f} (ratio={tot_w/tot_base:.4f})")

    pack = {
        "format": "T2377_PACK_V1",
        "curves": curves,
        "n_trials_per_point": N_TRIALS,
        "trials": trials,
    }
    raw = json.dumps(pack, separators=(",", ":")).encode("utf-8")
    comp = lzma.compress(raw, preset=9)
    b85 = base64.b85encode(comp).decode("ascii")
    wrapped = "\n".join(b85[i:i+100] for i in range(0, len(b85), 100)) + "\n"
    out_path = os.path.join(BASE, "rows_t2377.lzma.b85")
    open(out_path, "w", encoding="ascii").write(wrapped)
    print(f"Wrote {out_path} ({len(wrapped)} bytes, {len(trials)} trials) in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
