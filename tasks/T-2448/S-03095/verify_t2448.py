#!/usr/bin/env python3
"""
T-2448 Companion Pure-Python Stdlib Verifier:
Verifies ALL Bulletproofs IPA pillars on BOTH:
  (A) Certified 24-bit prime-order curve: y^2 = x^3 + x + 94 over F_16777213 (r = 16776623,
      certified via deterministic Miller-Rabin + BSGS unique order in Hasse interval + r > 4*sqrt(p))
  (B) Standard secp256k1: y^2 = x^3 + 7 over F_{2^256 - 2^32 - 977}

On EACH curve:
1. Recursive k-round 2^k -> 1 Bulletproofs IPA completeness for k in {1, 2, 3, 4} (n in {2, 4, 8, 16}),
   verifying exact 2*k cross-term group elements and verifier-folded target == final length-1 commitment.
2. Forged inner-product rejection: corrupting <a, b> by +1 in P strictly fails the folded verification.
3. Exact 4-challenge Bulletproofs special-soundness witness extraction (using closed-form 3x3
   Laurent-Vandermonde inverse weights wL, wP, wR for [s_j, 1, s_j^-1] across 4 distinct squares s_j = x_j^2):
   extracts (a_P, b_P) PURELY from the 4 folded transcripts (a'_j, b'_j) and verifies on-curve
   ipaCommit(g, h, u, a_P, b_P) == P AND exact match (a_P, b_P) == (a_true, b_true) AND cubic/quadratic
   vanishing identities (aL_L = 0, aL_R = aP_L, aR_L = aP_R, aR_R = 0, cP = <a_P, b_P>).
4. Multi-generator Pedersen vector commitment binding -> non-trivial discrete-log relation ->
   constructive ECDLP extraction [x_rec]P == Q under challenge embedding G_i = [alpha_i]P + [beta_i]Q
   for n = 8 generators (10 trials per curve).
"""
import json
import math
import random


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a, r):
    k %= r
    if k == 0 or P is None:
        return None
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def ec_mul_raw(k, P, p, a):
    if k == 0 or P is None:
        return None
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def ec_sum(pts, p, a):
    acc = None
    for pt in pts:
        acc = ec_add(acc, pt, p, a)
    return acc


def bsgs_unique_order(P, p, a):
    bound = 2 * math.isqrt(p) + 2
    lo = p + 1 - bound
    hi = p + 1 + bound
    m = math.isqrt(hi - lo + 1) + 2
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, p, a)
    step = cur
    giant = ec_mul_raw(lo, P, p, a)
    found = set()
    for k in range(m + 3):
        if giant in baby:
            c = lo + k * m - baby[giant]
            if lo <= c <= hi and ec_mul_raw(c, P, p, a) is None:
                found.add(c)
        neg_g = ec_neg(giant, p)
        if neg_g in baby:
            c = lo + k * m + baby[neg_g]
            if lo <= c <= hi and ec_mul_raw(c, P, p, a) is None:
                found.add(c)
        giant = ec_add(giant, step, p, a)
    return sorted(found)


def ip(a, b, r):
    return sum(ai * bi for ai, bi in zip(a, b)) % r


def ipa_commit(g, h, u, a, b, p, a_c, r):
    n = len(a)
    t_g = ec_sum([ec_mul(a[i], g[i], p, a_c, r) for i in range(n)], p, a_c)
    t_h = ec_sum([ec_mul(b[i], h[i], p, a_c, r) for i in range(n)], p, a_c)
    t_u = ec_mul(ip(a, b, r), u, p, a_c, r)
    return ec_add(ec_add(t_g, t_h, p, a_c), t_u, p, a_c)


def ipa_one_round(g, h, u, a, b, x, p, a_c, r):
    m = len(a) // 2
    aL, aR = a[:m], a[m:]
    bL, bR = b[:m], b[m:]
    gL, gR = g[:m], g[m:]
    hL, hR = h[:m], h[m:]
    L = ec_add(
        ec_add(
            ec_sum([ec_mul(aL[i], gR[i], p, a_c, r) for i in range(m)], p, a_c),
            ec_sum([ec_mul(bR[i], hL[i], p, a_c, r) for i in range(m)], p, a_c),
            p,
            a_c,
        ),
        ec_mul(ip(aL, bR, r), u, p, a_c, r),
        p,
        a_c,
    )
    R = ec_add(
        ec_add(
            ec_sum([ec_mul(aR[i], gL[i], p, a_c, r) for i in range(m)], p, a_c),
            ec_sum([ec_mul(bL[i], hR[i], p, a_c, r) for i in range(m)], p, a_c),
            p,
            a_c,
        ),
        ec_mul(ip(aR, bL, r), u, p, a_c, r),
        p,
        a_c,
    )
    xinv = pow(x, -1, r)
    a_next = [(x * aL[i] + xinv * aR[i]) % r for i in range(m)]
    b_next = [(xinv * bL[i] + x * bR[i]) % r for i in range(m)]
    g_next = [ec_add(ec_mul(xinv, gL[i], p, a_c, r), ec_mul(x, gR[i], p, a_c, r), p, a_c) for i in range(m)]
    h_next = [ec_add(ec_mul(x, hL[i], p, a_c, r), ec_mul(xinv, hR[i], p, a_c, r), p, a_c) for i in range(m)]
    return L, R, g_next, h_next, a_next, b_next


def lv_weights(s0, s1, s2, r):
    d0 = ((s0 - s1) * (s0 - s2)) % r
    d1 = ((s1 - s0) * (s1 - s2)) % r
    d2 = ((s2 - s0) * (s2 - s1)) % r
    i0, i1, i2 = pow(d0, -1, r), pow(d1, -1, r), pow(d2, -1, r)
    wL = [(s0 * i0) % r, (s1 * i1) % r, (s2 * i2) % r]
    wP = [(-s0 * (s1 + s2) * i0) % r, (-s1 * (s0 + s2) * i1) % r, (-s2 * (s0 + s1) * i2) % r]
    wR = [(s0 * s1 * s2 * i0) % r, (s1 * s0 * s2 * i1) % r, (s2 * s0 * s1 * i2) % r]
    return wL, wP, wR


def run_curve_suite(tag, p, a_c, b_c, r, P_base, seed, do_bsgs=False):
    assert is_prime(p) and is_prime(r)
    assert (4 * a_c * a_c * a_c + 27 * b_c * b_c) % p != 0
    assert (P_base[1] * P_base[1] - (P_base[0] ** 3 + a_c * P_base[0] + b_c)) % p == 0
    assert ec_mul_raw(r, P_base, p, a_c) is None
    if do_bsgs:
        orders = bsgs_unique_order(P_base, p, a_c)
        assert orders == [r] and r > 4 * math.isqrt(p)

    rng = random.Random(seed)
    u = ec_mul(rng.randrange(1, r), P_base, p, a_c, r)

    # 1. Recursive k-round 2^k -> 1 completeness for k in {1, 2, 3, 4} (n in {2, 4, 8, 16})
    recursive_ks_ok = 0
    for k in (1, 2, 3, 4):
        n = 1 << k
        g = [ec_mul(rng.randrange(1, r), P_base, p, a_c, r) for _ in range(n)]
        h = [ec_mul(rng.randrange(1, r), P_base, p, a_c, r) for _ in range(n)]
        a = [rng.randrange(1, r) for _ in range(n)]
        b = [rng.randrange(1, r) for _ in range(n)]
        P0 = ipa_commit(g, h, u, a, b, p, a_c, r)
        xs = [rng.randrange(1, r) for _ in range(k)]

        cur_g, cur_h, cur_a, cur_b = g, h, a, b
        cross = []
        for x in xs:
            L, R, cur_g, cur_h, cur_a, cur_b = ipa_one_round(cur_g, cur_h, u, cur_a, cur_b, x, p, a_c, r)
            cross.append((L, R))
        assert len(cross) == k and len(cur_a) == 1 and len(cur_b) == 1

        # Verifier foldTarget
        P_fold = P0
        for (L, R), x in zip(cross, xs):
            s = (x * x) % r
            sinv = pow(s, -1, r)
            P_fold = ec_add(
                ec_add(ec_mul(s, L, p, a_c, r), P_fold, p, a_c),
                ec_mul(sinv, R, p, a_c, r),
                p,
                a_c,
            )
        P_final = ipa_commit(cur_g, cur_h, u, cur_a, cur_b, p, a_c, r)
        assert P_fold == P_final
        recursive_ks_ok += 1

    # 2. Forged inner-product rejection (n = 8, k = 3)
    forged_rejected = 0
    for _ in range(4):
        n = 8
        g = [ec_mul(rng.randrange(1, r), P_base, p, a_c, r) for _ in range(n)]
        h = [ec_mul(rng.randrange(1, r), P_base, p, a_c, r) for _ in range(n)]
        a = [rng.randrange(1, r) for _ in range(n)]
        b = [rng.randrange(1, r) for _ in range(n)]
        P_good = ipa_commit(g, h, u, a, b, p, a_c, r)
        P_forged = ec_add(P_good, u, p, a_c)  # claimed inner product off by +1
        xs = [rng.randrange(1, r) for _ in range(3)]
        cur_g, cur_h, cur_a, cur_b = g, h, a, b
        cross = []
        for x in xs:
            L, R, cur_g, cur_h, cur_a, cur_b = ipa_one_round(cur_g, cur_h, u, cur_a, cur_b, x, p, a_c, r)
            cross.append((L, R))
        P_fold_good = P_good
        P_fold_bad = P_forged
        for (L, R), x in zip(cross, xs):
            s = (x * x) % r
            sinv = pow(s, -1, r)
            step_pt = ec_add(ec_mul(s, L, p, a_c, r), ec_mul(sinv, R, p, a_c, r), p, a_c)
            P_fold_good = ec_add(P_fold_good, step_pt, p, a_c)
            P_fold_bad = ec_add(P_fold_bad, step_pt, p, a_c)
        P_final = ipa_commit(cur_g, cur_h, u, cur_a, cur_b, p, a_c, r)
        assert P_fold_good == P_final and P_fold_bad != P_final
        forged_rejected += 1

    # 3. Exact 4-challenge Laurent-Vandermonde Bulletproofs witness extraction (n = 8 -> m = 4)
    extract_trials = 5
    extract_ok = 0
    for _ in range(extract_trials):
        m = 4
        n = 2 * m
        g = [ec_mul(rng.randrange(1, r), P_base, p, a_c, r) for _ in range(n)]
        h = [ec_mul(rng.randrange(1, r), P_base, p, a_c, r) for _ in range(n)]
        a_true = [rng.randrange(1, r) for _ in range(n)]
        b_true = [rng.randrange(1, r) for _ in range(n)]
        P_true = ipa_commit(g, h, u, a_true, b_true, p, a_c, r)

        # Sample 4 challenges with pairwise distinct nonzero squares
        xs = []
        sq_seen = set()
        while len(xs) < 4:
            xc = rng.randrange(1, r)
            sq = (xc * xc) % r
            if sq != 0 and sq not in sq_seen:
                sq_seen.add(sq)
                xs.append(xc)
        ss = [(xc * xc) % r for xc in xs]

        # Generate 4 accepting folded transcripts (L, R are fixed for the round!)
        transcripts = []
        L_fixed = None
        R_fixed = None
        for xc in xs:
            L, R, g_f, h_f, a_f, b_f = ipa_one_round(g, h, u, a_true, b_true, xc, p, a_c, r)
            if L_fixed is None:
                L_fixed, R_fixed = L, R
            assert L == L_fixed and R == R_fixed
            # Verify folded transcript on curve
            s = (xc * xc) % r
            lhs = ipa_commit(g_f, h_f, u, a_f, b_f, p, a_c, r)
            rhs = ec_add(
                ec_add(ec_mul(s, L_fixed, p, a_c, r), P_true, p, a_c),
                ec_mul(pow(s, -1, r), R_fixed, p, a_c, r),
                p,
                a_c,
            )
            assert lhs == rhs
            transcripts.append((xc, a_f, b_f))

        # Closed-form 3x3 Laurent-Vandermonde inverse on first 3 transcripts
        wL, wP, wR = lv_weights(ss[0], ss[1], ss[2], r)
        # Verify all 9 inverse matrix identities
        for row, target in ((wL, (1, 0, 0)), (wP, (0, 1, 0)), (wR, (0, 0, 1))):
            assert sum(row[j] * ss[j] for j in range(3)) % r == target[0]
            assert sum(row[j] for j in range(3)) % r == target[1]
            assert sum(row[j] * pow(ss[j], -1, r) for j in range(3)) % r == target[2]

        # Unfolded basis representations A_j, B_j, C_j of the 4 transcripts
        A_unfold = []
        B_unfold = []
        C_unfold = []
        for xc, a_f, b_f in transcripts:
            xinv = pow(xc, -1, r)
            A_j = [(xinv * a_f[i]) % r for i in range(m)] + [(xc * a_f[i]) % r for i in range(m)]
            B_j = [(xc * b_f[i]) % r for i in range(m)] + [(xinv * b_f[i]) % r for i in range(m)]
            C_j = ip(a_f, b_f, r)
            A_unfold.append(A_j)
            B_unfold.append(B_j)
            C_unfold.append(C_j)

        # Extract (a_L, b_L, c_L), (a_P, b_P, c_P), (a_R, b_R, c_R) purely from transcripts 0, 1, 2
        def lincomb(w, vecs):
            return [sum(w[j] * vecs[j][i] for j in range(3)) % r for i in range(n)]

        aL_ext, bL_ext = lincomb(wL, A_unfold), lincomb(wL, B_unfold)
        aP_ext, bP_ext = lincomb(wP, A_unfold), lincomb(wP, B_unfold)
        aR_ext, bR_ext = lincomb(wR, A_unfold), lincomb(wR, B_unfold)
        cP_ext = sum(wP[j] * C_unfold[j] for j in range(3)) % r

        # Check all cubic-vanishing structural consequences & quadratic-vanishing inner-product match
        assert aL_ext[:m] == [0] * m and aR_ext[m:] == [0] * m
        assert aL_ext[m:] == aP_ext[:m] and aR_ext[:m] == aP_ext[m:]
        assert bL_ext[m:] == [0] * m and bR_ext[:m] == [0] * m
        assert bL_ext[:m] == bP_ext[m:] and bR_ext[m:] == bP_ext[:m]
        assert cP_ext == ip(aP_ext, bP_ext, r)
        assert aP_ext == a_true and bP_ext == b_true
        assert ipa_commit(g, h, u, aP_ext, bP_ext, p, a_c, r) == P_true
        extract_ok += 1

    # 4. Multi-generator Pedersen vector binding -> DLog relation -> ECDLP extraction (n = 8, 10 trials)
    ecdlp_trials = 10
    ecdlp_ok = 0
    for _ in range(ecdlp_trials):
        n = 8
        x_secret = rng.randrange(1, r)
        Q_target = ec_mul(x_secret, P_base, p, a_c, r)
        alphas = [rng.randrange(1, r) for _ in range(n)]
        betas = [rng.randrange(1, r) for _ in range(n)]
        G_vec = [
            ec_add(ec_mul(alphas[i], P_base, p, a_c, r), ec_mul(betas[i], Q_target, p, a_c, r), p, a_c)
            for i in range(n)
        ]
        v1 = [rng.randrange(1, r) for _ in range(n)]
        # Construct distinct colliding opening v2 != v1 with same commitment sum [v_i] G_i
        # Choose random deltas d_1..d_{n-1} and solve d_0 * (alpha_0 + beta_0 * x) = -sum_{i>=1} d_i * (alpha_i + beta_i * x)
        g_exps = [(alphas[i] + betas[i] * x_secret) % r for i in range(n)]
        while g_exps[0] == 0:
            alphas[0] = (alphas[0] + 1) % r
            G_vec[0] = ec_add(ec_mul(alphas[0], P_base, p, a_c, r), ec_mul(betas[0], Q_target, p, a_c, r), p, a_c)
            g_exps[0] = (alphas[0] + betas[0] * x_secret) % r
        deltas = [0] + [rng.randrange(1, r) for _ in range(n - 1)]
        rhs_sum = sum(deltas[i] * g_exps[i] for i in range(1, n)) % r
        deltas[0] = ((-rhs_sum) * pow(g_exps[0], -1, r)) % r
        B_sum = sum(deltas[i] * betas[i] for i in range(n)) % r
        if B_sum == 0:
            deltas[1] = (deltas[1] + 1) % r
            rhs_sum = sum(deltas[i] * g_exps[i] for i in range(1, n)) % r
            deltas[0] = ((-rhs_sum) * pow(g_exps[0], -1, r)) % r
            B_sum = sum(deltas[i] * betas[i] for i in range(n)) % r
        assert B_sum != 0
        v2 = [(v1[i] - deltas[i]) % r for i in range(n)]
        assert v1 != v2
        C1 = ec_sum([ec_mul(v1[i], G_vec[i], p, a_c, r) for i in range(n)], p, a_c)
        C2 = ec_sum([ec_mul(v2[i], G_vec[i], p, a_c, r) for i in range(n)], p, a_c)
        assert C1 == C2
        # Extract x_rec purely from relation c = v1 - v2 and embedding (alphas, betas)
        c_rel = [(v1[i] - v2[i]) % r for i in range(n)]
        A_sum = sum(c_rel[i] * alphas[i] for i in range(n)) % r
        B_rel = sum(c_rel[i] * betas[i] for i in range(n)) % r
        x_rec = ((-A_sum) * pow(B_rel, -1, r)) % r
        assert x_rec == x_secret and ec_mul(x_rec, P_base, p, a_c, r) == Q_target
        ecdlp_ok += 1

    return {
        "%s_recursive_ks_ok" % tag: recursive_ks_ok,
        "%s_forged_rejected" % tag: forged_rejected,
        "%s_4chal_extracted" % tag: extract_ok,
        "%s_vec_pedersen_ecdlp_ok" % tag: ecdlp_ok,
    }


def main():
    out = {}
    # Certified 24-bit prime-order curve: y^2 = x^3 + x + 94 over F_16777213, r = 16776623
    c24_p, c24_a, c24_b, c24_r = 16777213, 1, 94, 16776623
    c24_P = (2, 15147000)
    out.update(run_curve_suite("c24", c24_p, c24_a, c24_b, c24_r, c24_P, 20262448, do_bsgs=True))
    out["c24_p"] = c24_p
    out["c24_r"] = c24_r

    # secp256k1
    s_p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    s_a, s_b = 0, 7
    s_r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    s_P = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    out.update(run_curve_suite("secp256k1", s_p, s_a, s_b, s_r, s_P, 20262449, do_bsgs=False))

    out["all_passed"] = (
        out["c24_recursive_ks_ok"] == 4
        and out["c24_forged_rejected"] == 4
        and out["c24_4chal_extracted"] == 5
        and out["c24_vec_pedersen_ecdlp_ok"] == 10
        and out["secp256k1_recursive_ks_ok"] == 4
        and out["secp256k1_forged_rejected"] == 4
        and out["secp256k1_4chal_extracted"] == 5
        and out["secp256k1_vec_pedersen_ecdlp_ok"] == 10
    )
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
