#!/usr/bin/env python3
"""
T-2430 Companion Pure-Python Stdlib Verifier:
1. Certifies a fresh 24-bit prime-order elliptic curve E(F_p) via deterministic
   Miller-Rabin + BSGS in the Hasse interval + prime-order uniqueness (r > 4*sqrt(p)).
2. Verifies genuine on-curve AGM extractions and Sigma-protocol algebra on E(F_p):
   - AGM tight CDH -> ECDLP (full linear output Z = [a]P + [b]X + [c]Y, quadratic
     root extraction via Tonelli-Shanks mod r without using secret x, on-curve [x_rec]P == X)
   - AGM tight t-SDH -> t-DLOG (genuine degree-t R(X) with a_t != 0, degree-(t+1)
     Q(X) = (X+c)R(X)-1, Cantor-Zassenhaus root extraction mod r without using x,
     on-curve [x+c]W == P and [x_rec]P == X for t in {1,2,3,4})
   - AGM tight single-run non-rewinding Schnorr extraction on-curve
   - Pedersen commitment hiding & binding -> ECDLP extraction on-curve
   - Chaum-Pedersen DDH & 2-component Okamoto completeness, special soundness,
     and simulator transcript verification on-curve
3. Exhaustive small-r exact checks (r in {5, 7, 11}):
   - Schnorr bad-challenge cardinality == 1 (exact 1/r probability)
   - Pedersen hiding fiber cardinality == 1 for all d != 0, m, c
   - Chaum-Pedersen non-DDH accepting-challenge count == 1 (<= 1/r soundness)
   - Exact zero total variation distance (Fraction(0, 1)) HVZK for full transcripts:
     Schnorr (a,e,s), Chaum-Pedersen (a,b,e,s), and 2-component Okamoto (a,e,s1,s2)
     plus Okamoto witness indistinguishability.
"""
import json
import math
import random
from fractions import Fraction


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


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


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


def ec_mul(k, P, p, a):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def bsgs_unique_order(P, p, a):
    """Find all multiples of ord(P) in the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]."""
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
    step = cur  # +[m]P
    giant = ec_mul(lo, P, p, a)
    found = set()
    for k in range(m + 3):
        if giant in baby:
            c = lo + k * m - baby[giant]
            if lo <= c <= hi and ec_mul(c, P, p, a) is None:
                found.add(c)
        neg_g = ec_neg(giant, p)
        if neg_g in baby:
            c = lo + k * m + baby[neg_g]
            if lo <= c <= hi and ec_mul(c, P, p, a) is None:
                found.add(c)
        giant = ec_add(giant, step, p, a)
    return sorted(found)


def certify_fresh_24bit_curve():
    """Find and certify a fresh 24-bit prime-order curve with unique Hasse order."""
    p = 16777213  # largest 24-bit prime (2^24 - 3)
    assert is_prime(p) and p.bit_length() == 24
    a = 1
    for b in range(1, 200):
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        P = None
        for x in range(1, 50):
            rhs = (x * x * x + a * x + b) % p
            y = tonelli_shanks(rhs, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        orders = bsgs_unique_order(P, p, a)
        if len(orders) == 1:
            r = orders[0]
            if is_prime(r) and r.bit_length() == 24 and r > 4 * math.isqrt(p):
                # Independent direct certification assertions
                assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
                assert ec_mul(r, P, p, a) is None
                assert abs(r - (p + 1)) <= 2 * math.isqrt(p)
                return p, a, b, r, P
    raise RuntimeError("No 24-bit prime-order curve found")


# --- Polynomial arithmetic over F_r[X] for genuine Cantor-Zassenhaus root extraction ---

def poly_trim(f, r):
    f = [c % r for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_deg(f):
    return len(f) - 1


def poly_eval(f, x, r):
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % r
    return acc


def poly_add(f, g, r):
    n = max(len(f), len(g))
    out = [((f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)) % r for i in range(n)]
    return poly_trim(out, r)


def poly_sub(f, g, r):
    n = max(len(f), len(g))
    out = [((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % r for i in range(n)]
    return poly_trim(out, r)


def poly_mul(f, g, r):
    if not f or not g:
        return []
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                if b:
                    out[i + j] = (out[i + j] + a * b) % r
    return poly_trim(out, r)


def poly_divmod(f, g, r):
    f = poly_trim(f, r)
    g = poly_trim(g, r)
    if not g:
        raise ZeroDivisionError("poly_divmod by zero")
    dg = len(g) - 1
    inv_lc = pow(g[-1], -1, r)
    rem = list(f)
    if len(rem) < len(g):
        return [], rem
    q = [0] * (len(rem) - len(g) + 1)
    while len(rem) >= len(g):
        shift = len(rem) - len(g)
        coef = (rem[-1] * inv_lc) % r
        q[shift] = coef
        for i in range(len(g)):
            rem[shift + i] = (rem[shift + i] - coef * g[i]) % r
        while rem and rem[-1] == 0:
            rem.pop()
    return poly_trim(q, r), rem


def poly_mod(f, g, r):
    return poly_divmod(f, g, r)[1]


def poly_monic(f, r):
    f = poly_trim(f, r)
    if not f:
        return []
    inv = pow(f[-1], -1, r)
    return [(c * inv) % r for c in f]


def poly_gcd(f, g, r):
    f = poly_trim(f, r)
    g = poly_trim(g, r)
    while g:
        f, g = g, poly_mod(f, g, r)
    return poly_monic(f, r)


def poly_powmod(base, exp, mod, r):
    res = [1]
    b = poly_mod(base, mod, r)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b, r), mod, r)
        b = poly_mod(poly_mul(b, b, r), mod, r)
        e >>= 1
    return res


def poly_roots_cz(f, r, rng):
    """Extract all distinct roots of f(X) in F_r via Cantor-Zassenhaus (without knowing any root)."""
    f = poly_monic(f, r)
    if len(f) <= 1:
        return []
    # g = gcd(f(X), X^r - X) isolates product of distinct linear factors over F_r
    xr = poly_powmod([0, 1], r, f, r)
    g = poly_gcd(f, poly_sub(xr, [0, 1], r), r)
    roots = []
    stack = [g] if len(g) > 1 else []
    while stack:
        h = stack.pop()
        deg = len(h) - 1
        if deg == 0:
            continue
        if deg == 1:
            roots.append((-h[0]) % r)
            continue
        if poly_eval(h, 0, r) == 0:
            roots.append(0)
            q, _ = poly_divmod(h, [0, 1], r)
            stack.append(poly_monic(q, r))
            continue
        # Equal-degree splitting for odd prime r: gcd(h, (X + s)^((r-1)/2) - 1)
        split = None
        for _ in range(64):
            s = rng.randrange(0, r)
            p_half = poly_powmod([s, 1], (r - 1) // 2, h, r)
            d = poly_gcd(h, poly_sub(p_half, [1], r), r)
            if 0 < poly_deg(d) < deg:
                split = d
                break
        if split is None:
            raise RuntimeError("Cantor-Zassenhaus failed to split")
        q, _ = poly_divmod(h, split, r)
        stack.append(poly_monic(split, r))
        stack.append(poly_monic(q, r))
    return sorted(set(roots))


def solve_quadratic_mod_r(A2, A1, A0, r):
    """Solve A2*u^2 + A1*u + A0 = 0 (mod r) without using the secret."""
    A2 %= r
    A1 %= r
    A0 %= r
    assert A2 != 0
    disc = (A1 * A1 - 4 * A2 * A0) % r
    sq = tonelli_shanks(disc, r)
    if sq is None:
        return []
    inv2a = pow((2 * A2) % r, -1, r)
    u1 = ((-A1 + sq) * inv2a) % r
    u2 = ((-A1 - sq) * inv2a) % r
    return sorted(set([u1, u2]))


def run_on_curve_checks(p, a, b, r, P):
    rng = random.Random(20261220)

    # 1. AGM Tight CDH -> ECDLP (full linear AGM output Z = [a]P + [b]X + [c]Y)
    cdh_trials = 40
    cdh_ok = 0
    cdh_max_roots = 0
    for _ in range(cdh_trials):
        x = rng.randrange(1, r)
        r0 = rng.randrange(1, r)
        r1 = rng.randrange(1, r)
        coef_b = rng.randrange(1, r)
        coef_c = rng.randrange(1, r)
        y = (r0 + r1 * x) % r
        coef_a = (x * y - coef_b * x - coef_c * y) % r

        X_pt = ec_mul(x, P, p, a)
        Y_pt = ec_add(ec_mul(r0, P, p, a), ec_mul(r1, X_pt, p, a), p, a)
        Z_pt = ec_add(
            ec_add(ec_mul(coef_a, P, p, a), ec_mul(coef_b, X_pt, p, a), p, a),
            ec_mul(coef_c, Y_pt, p, a),
            p,
            a,
        )
        # Verify genuine CDH tuple on curve: Z == [x]Y
        assert Z_pt == ec_mul(x, Y_pt, p, a)

        # Extract secret x strictly from public (r0, r1, coef_a, coef_b, coef_c) and X_pt
        A2 = r1
        A1 = (r0 - coef_b - coef_c * r1) % r
        A0 = (-(coef_a + coef_c * r0)) % r
        roots = solve_quadratic_mod_r(A2, A1, A0, r)
        cdh_max_roots = max(cdh_max_roots, len(roots))
        assert 1 <= len(roots) <= 2
        matched = [u for u in roots if ec_mul(u, P, p, a) == X_pt]
        assert matched == [x]
        cdh_ok += 1

    # 2. AGM Tight t-SDH -> t-DLOG (genuine degree-t R(X), Cantor-Zassenhaus extraction)
    tsdh_trials = 0
    tsdh_ok = 0
    tsdh_degree_bound_ok = True
    for t in (1, 2, 3, 4):
        for _ in range(6):
            tsdh_trials += 1
            x = rng.randrange(1, r)
            c = rng.randrange(1, r)
            while (x + c) % r == 0:
                c = rng.randrange(1, r)
            # Sample genuine degree-t polynomial R(X) with a_t != 0 and (x+c)R(x) == 1 mod r
            coeffs = [0] + [rng.randrange(0, r) for _ in range(t - 1)] + [rng.randrange(1, r)]
            partial_val = sum(coeffs[i] * pow(x, i, r) for i in range(1, t + 1)) % r
            coeffs[0] = (pow((x + c) % r, -1, r) - partial_val) % r
            assert poly_deg(coeffs) == t

            # On-curve t-DLOG powers P_i = [x^i]P and AGM output W = sum [a_i]P_i
            X_pt = ec_mul(x, P, p, a)
            W_pt = None
            xp = 1
            for i in range(t + 1):
                Pi = ec_mul(xp, P, p, a)
                W_pt = ec_add(W_pt, ec_mul(coeffs[i], Pi, p, a), p, a)
                xp = (xp * x) % r
            # Verify genuine t-SDH solution on curve: [x + c]W == P
            assert ec_mul((x + c) % r, W_pt, p, a) == P

            # Form Q(X) = (X + c) * R(X) - 1 of exact degree t + 1
            Q_poly = poly_sub(poly_mul([c, 1], coeffs, r), [1], r)
            assert poly_deg(Q_poly) == t + 1
            assert poly_eval(Q_poly, (-c) % r, r) == (-1) % r

            # Extract roots via Cantor-Zassenhaus without using x
            roots = poly_roots_cz(Q_poly, r, rng)
            if not (1 <= len(roots) <= t + 1):
                tsdh_degree_bound_ok = False
            for u in roots:
                assert poly_eval(Q_poly, u, r) == 0
            matched = [u for u in roots if ec_mul(u, P, p, a) == X_pt]
            assert matched == [x]
            tsdh_ok += 1

    # 3. AGM Tight Single-Run Non-Rewinding Schnorr Extraction
    schnorr_trials = 40
    schnorr_ok = 0
    for _ in range(schnorr_trials):
        x = rng.randrange(1, r)
        g0 = rng.randrange(1, r)
        g1 = rng.randrange(1, r)
        e = rng.randrange(1, r)
        while (g1 + e) % r == 0:
            e = rng.randrange(1, r)
        X_pt = ec_mul(x, P, p, a)
        A_pt = ec_add(ec_mul(g0, P, p, a), ec_mul(g1, X_pt, p, a), p, a)
        s = (g0 + (g1 + e) * x) % r
        # On-curve verification: [s]P == A + [e]X
        assert ec_mul(s, P, p, a) == ec_add(A_pt, ec_mul(e, X_pt, p, a), p, a)
        # Single-run extraction without rewinding
        x_rec = ((s - g0) * pow((g1 + e) % r, -1, r)) % r
        assert x_rec == x and ec_mul(x_rec, P, p, a) == X_pt
        schnorr_ok += 1

    # 4. Pedersen Commitment Hiding & Binding -> ECDLP Extraction on-curve
    ped_trials = 40
    ped_ok = 0
    d_secret = rng.randrange(1, r)
    H_pt = ec_mul(d_secret, P, p, a)
    for _ in range(ped_trials):
        m1 = rng.randrange(0, r)
        rho1 = rng.randrange(0, r)
        m2 = (m1 + rng.randrange(1, r)) % r
        C_pt = ec_add(ec_mul(m1, P, p, a), ec_mul(rho1, H_pt, p, a), p, a)
        # Unique opening for m2
        rho2 = ((m1 + rho1 * d_secret - m2) * pow(d_secret, -1, r)) % r
        assert ec_add(ec_mul(m2, P, p, a), ec_mul(rho2, H_pt, p, a), p, a) == C_pt
        # Binding -> ECDLP extraction
        d_rec = ((m1 - m2) * pow((rho2 - rho1) % r, -1, r)) % r
        assert d_rec == d_secret and ec_mul(d_rec, P, p, a) == H_pt
        ped_ok += 1

    # 5. Chaum-Pedersen & 2-Component Okamoto on-curve completeness, soundness, simulation
    cp_trials = 40
    cp_ok = 0
    for _ in range(cp_trials):
        x = rng.randrange(1, r)
        y = rng.randrange(1, r)
        z = (x * y) % r
        X_pt = ec_mul(x, P, p, a)
        Y_pt = ec_mul(y, P, p, a)
        Z_pt = ec_mul(z, P, p, a)
        assert Z_pt == ec_mul(x, Y_pt, p, a)
        k = rng.randrange(1, r)
        A_pt = ec_mul(k, P, p, a)
        B_pt = ec_mul(k, Y_pt, p, a)
        e1 = rng.randrange(1, r)
        e2 = (e1 + rng.randrange(1, r)) % r
        s1 = (k + e1 * x) % r
        s2 = (k + e2 * x) % r
        # Completeness on-curve for both transcripts
        assert ec_mul(s1, P, p, a) == ec_add(A_pt, ec_mul(e1, X_pt, p, a), p, a)
        assert ec_mul(s1, Y_pt, p, a) == ec_add(B_pt, ec_mul(e1, Z_pt, p, a), p, a)
        assert ec_mul(s2, P, p, a) == ec_add(A_pt, ec_mul(e2, X_pt, p, a), p, a)
        assert ec_mul(s2, Y_pt, p, a) == ec_add(B_pt, ec_mul(e2, Z_pt, p, a), p, a)
        # Special soundness extraction
        x_rec = ((s1 - s2) * pow((e1 - e2) % r, -1, r)) % r
        assert x_rec == x and ec_mul(x_rec, P, p, a) == X_pt
        # Simulator on-curve verification
        s_sim = rng.randrange(0, r)
        e_sim = rng.randrange(0, r)
        A_sim = ec_add(ec_mul(s_sim, P, p, a), ec_neg(ec_mul(e_sim, X_pt, p, a), p), p, a)
        B_sim = ec_add(ec_mul(s_sim, Y_pt, p, a), ec_neg(ec_mul(e_sim, Z_pt, p, a), p), p, a)
        assert ec_mul(s_sim, P, p, a) == ec_add(A_sim, ec_mul(e_sim, X_pt, p, a), p, a)
        assert ec_mul(s_sim, Y_pt, p, a) == ec_add(B_sim, ec_mul(e_sim, Z_pt, p, a), p, a)
        cp_ok += 1

    okamoto_trials = 40
    okamoto_ok = 0
    for _ in range(okamoto_trials):
        x1 = rng.randrange(1, r)
        x2 = rng.randrange(1, r)
        Q_pt = ec_add(ec_mul(x1, P, p, a), ec_mul(x2, H_pt, p, a), p, a)
        k1 = rng.randrange(1, r)
        k2 = rng.randrange(1, r)
        A_pt = ec_add(ec_mul(k1, P, p, a), ec_mul(k2, H_pt, p, a), p, a)
        e1 = rng.randrange(1, r)
        e2 = (e1 + rng.randrange(1, r)) % r
        s1_a, s2_a = (k1 + e1 * x1) % r, (k2 + e1 * x2) % r
        s1_b, s2_b = (k1 + e2 * x1) % r, (k2 + e2 * x2) % r
        # On-curve completeness
        assert ec_add(ec_mul(s1_a, P, p, a), ec_mul(s2_a, H_pt, p, a), p, a) == ec_add(
            A_pt, ec_mul(e1, Q_pt, p, a), p, a
        )
        # 2-transcript extraction
        inv_de = pow((e1 - e2) % r, -1, r)
        x1_rec = ((s1_a - s1_b) * inv_de) % r
        x2_rec = ((s2_a - s2_b) * inv_de) % r
        assert (x1_rec, x2_rec) == (x1, x2)
        assert ec_add(ec_mul(x1_rec, P, p, a), ec_mul(x2_rec, H_pt, p, a), p, a) == Q_pt
        # 2D Simulator on-curve verification
        s1_sim = rng.randrange(0, r)
        s2_sim = rng.randrange(0, r)
        e_sim = rng.randrange(0, r)
        A_sim = ec_add(
            ec_add(ec_mul(s1_sim, P, p, a), ec_mul(s2_sim, H_pt, p, a), p, a),
            ec_neg(ec_mul(e_sim, Q_pt, p, a), p),
            p,
            a,
        )
        assert ec_add(ec_mul(s1_sim, P, p, a), ec_mul(s2_sim, H_pt, p, a), p, a) == ec_add(
            A_sim, ec_mul(e_sim, Q_pt, p, a), p, a
        )
        okamoto_ok += 1

    return {
        "cdh_trials": cdh_trials,
        "cdh_recovered": cdh_ok,
        "cdh_max_roots": cdh_max_roots,
        "tsdh_trials": tsdh_trials,
        "tsdh_recovered": tsdh_ok,
        "tsdh_degree_bound_ok": tsdh_degree_bound_ok,
        "schnorr_trials": schnorr_trials,
        "schnorr_recovered": schnorr_ok,
        "pedersen_trials": ped_trials,
        "pedersen_recovered": ped_ok,
        "cp_trials": cp_trials,
        "cp_verified": cp_ok,
        "okamoto_trials": okamoto_trials,
        "okamoto_verified": okamoto_ok,
    }


def total_variation_distance(counts_a, counts_b, total):
    keys = set(counts_a.keys()) | set(counts_b.keys())
    diff_sum = sum(abs(counts_a.get(k, 0) - counts_b.get(k, 0)) for k in keys)
    return Fraction(diff_sum, 2 * total)


def run_small_r_exhaustive():
    # 1. Schnorr bad challenge count == 1 for r in {5, 7, 11}
    schnorr_bad_exact = True
    for r in (5, 7, 11):
        for g1 in range(r):
            bad = [e for e in range(r) if (g1 + e) % r == 0]
            if len(bad) != 1 or Fraction(len(bad), r) != Fraction(1, r):
                schnorr_bad_exact = False

    # 2. Pedersen hiding fiber card == 1 for all d != 0, m, c in F_r, r in {5, 7, 11}
    pedersen_fiber_exact = True
    for r in (5, 7, 11):
        for d in range(1, r):
            for m in range(r):
                fibers = [0] * r
                for rho in range(r):
                    fibers[(m + rho * d) % r] += 1
                if any(cnt != 1 for cnt in fibers):
                    pedersen_fiber_exact = False

    # 3. Chaum-Pedersen non-DDH soundness: exact count == 1 (<= 1) for all non-DDH (x,y,z) and (a,b)
    cp_nonddh_checked = 0
    cp_nonddh_max_accept = 0
    cp_nonddh_all_eq_one = True
    for r in (5, 7):
        for x in range(r):
            for y in range(r):
                xy = (x * y) % r
                for z in range(r):
                    if z == xy:
                        continue
                    for a in range(r):
                        for b in range(r):
                            acc = 0
                            for e in range(r):
                                s = (a + e * x) % r
                                if (s * y) % r == (b + e * z) % r:
                                    acc += 1
                            cp_nonddh_checked += 1
                            if acc > cp_nonddh_max_accept:
                                cp_nonddh_max_accept = acc
                            if acc != 1:
                                cp_nonddh_all_eq_one = False

    # 4. Exact zero TVD HVZK for full transcripts: Schnorr (a,e,s), CP (a,b,e,s), Okamoto 2D (a,e,s1,s2)
    schnorr_hvzk_zero_tvd = True
    cp_hvzk_zero_tvd = True
    for r in (5, 7):
        total = r * r
        for x in range(r):
            real_s = {}
            sim_s = {}
            for k in range(r):
                for e in range(r):
                    tr_r = (k, e, (k + e * x) % r)
                    real_s[tr_r] = real_s.get(tr_r, 0) + 1
            for s in range(r):
                for e in range(r):
                    tr_s = ((s - e * x) % r, e, s)
                    sim_s[tr_s] = sim_s.get(tr_s, 0) + 1
            if total_variation_distance(real_s, sim_s, total) != Fraction(0, 1):
                schnorr_hvzk_zero_tvd = False

            for y in range(r):
                z = (x * y) % r
                real_cp = {}
                sim_cp = {}
                for k in range(r):
                    for e in range(r):
                        tr_r = (k, (k * y) % r, e, (k + e * x) % r)
                        real_cp[tr_r] = real_cp.get(tr_r, 0) + 1
                for s in range(r):
                    for e in range(r):
                        tr_s = ((s - e * x) % r, (s * y - e * z) % r, e, s)
                        sim_cp[tr_s] = sim_cp.get(tr_s, 0) + 1
                if total_variation_distance(real_cp, sim_cp, total) != Fraction(0, 1):
                    cp_hvzk_zero_tvd = False

    # 2-Component Okamoto HVZK and Witness Indistinguishability over r = 5
    okamoto_hvzk_zero_tvd = True
    okamoto_wi_zero_tvd = True
    r = 5
    total_ok = r * r * r
    for d in range(1, r):
        by_q = {}
        for x1 in range(r):
            for x2 in range(r):
                q = (x1 + x2 * d) % r
                real_ok = {}
                sim_ok = {}
                for k1 in range(r):
                    for k2 in range(r):
                        for e in range(r):
                            tr_r = ((k1 + k2 * d) % r, e, (k1 + e * x1) % r, (k2 + e * x2) % r)
                            real_ok[tr_r] = real_ok.get(tr_r, 0) + 1
                for s1 in range(r):
                    for s2 in range(r):
                        for e in range(r):
                            tr_s = ((s1 + s2 * d - e * q) % r, e, s1, s2)
                            sim_ok[tr_s] = sim_ok.get(tr_s, 0) + 1
                if total_variation_distance(real_ok, sim_ok, total_ok) != Fraction(0, 1):
                    okamoto_hvzk_zero_tvd = False
                if q in by_q:
                    if total_variation_distance(by_q[q], real_ok, total_ok) != Fraction(0, 1):
                        okamoto_wi_zero_tvd = False
                else:
                    by_q[q] = real_ok

    return {
        "small_r_schnorr_bad_exact": schnorr_bad_exact,
        "small_r_pedersen_fiber_exact": pedersen_fiber_exact,
        "small_r_cp_nonddh_checked": cp_nonddh_checked,
        "small_r_cp_nonddh_max_accept": cp_nonddh_max_accept,
        "small_r_cp_nonddh_all_eq_one": cp_nonddh_all_eq_one,
        "small_r_schnorr_hvzk_zero_tvd": schnorr_hvzk_zero_tvd,
        "small_r_cp_hvzk_zero_tvd": cp_hvzk_zero_tvd,
        "small_r_okamoto_hvzk_zero_tvd": okamoto_hvzk_zero_tvd,
        "small_r_okamoto_wi_zero_tvd": okamoto_wi_zero_tvd,
    }


def main():
    p, a, b, r, P = certify_fresh_24bit_curve()
    curve_res = run_on_curve_checks(p, a, b, r, P)
    small_res = run_small_r_exhaustive()
    out = {
        "curve_p": p,
        "curve_a": a,
        "curve_b": b,
        "curve_r": r,
        "curve_Px": P[0],
        "curve_Py": P[1],
        "curve_bits": r.bit_length(),
    }
    out.update(curve_res)
    out.update(small_res)
    out["all_passed"] = (
        out["cdh_recovered"] == out["cdh_trials"]
        and out["cdh_max_roots"] <= 2
        and out["tsdh_recovered"] == out["tsdh_trials"]
        and out["tsdh_degree_bound_ok"]
        and out["schnorr_recovered"] == out["schnorr_trials"]
        and out["pedersen_recovered"] == out["pedersen_trials"]
        and out["cp_verified"] == out["cp_trials"]
        and out["okamoto_verified"] == out["okamoto_trials"]
        and out["small_r_schnorr_bad_exact"]
        and out["small_r_pedersen_fiber_exact"]
        and out["small_r_cp_nonddh_max_accept"] == 1
        and out["small_r_cp_nonddh_all_eq_one"]
        and out["small_r_schnorr_hvzk_zero_tvd"]
        and out["small_r_cp_hvzk_zero_tvd"]
        and out["small_r_okamoto_hvzk_zero_tvd"]
        and out["small_r_okamoto_wi_zero_tvd"]
    )
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
