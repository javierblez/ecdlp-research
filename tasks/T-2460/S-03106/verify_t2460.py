#!/usr/bin/env python3
"""
T-2460 Independent Pure-Python Stdlib Verifier:
Checks on BOTH a certified 24-bit prime-order curve (E/F_16777213 : y^2 = x^3 + x + 94,
prime order n = 16776623 certified via unique Hasse-interval BSGS) AND secp256k1:
1. ECDSA signing/verification completeness + malleability (r, -s) + forgery rejection.
2. Exact nonce-reuse key recovery (k1 = k2, z1 != z2): recovers both k and x via
   x = (s1*z2 - s2*z1) / (r*(s2 - s1)) and verifies [x]G = Q.
3. Degenerate case handling:
   - Same nonce k1 = k2 with z1 != z2: verifies s1 != s2 always.
   - Negated nonce k2 = -k1 (same r via x(-R) = x(R)) with s1 = s2 and z1 != z2:
     recovers exact x = -(z1 + z2) / (2*r) and verifies [x]G = Q.
4. Forked-transcript two-signature point extraction (general (r1, z1, s1), (r2, z2, s2) sharing R).
5. AGM ECDSA-to-ECDLP reduction:
   - Multi-oracle linear combination collapse (m = 4 oracle points H_i = [u_i]G + [v_i]Q).
   - Direct linear AGM reduction (degree 1) extracting exact x.
   - Quadratic AGM polynomial c2*X^2 + c1*X + c0 (degree 2): computes exact roots over F_n via
     Tonelli-Shanks square root of discriminant D = c1^2 - 4*c2*c0, confirms root count <= 2,
     confirms secret x is always in the root set, and uniquely filters x via [y]G == Q.
   - Exhaustive small-prime check over ZMod 17 verifying every nonzero quadratic has <= 2 roots.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock performance claim.
"""
import json
import math
import random


def is_prime(num):
    if num < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if num % q == 0:
            return num == q
    d = num - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= num:
            continue
        x = pow(a, d, num)
        if x in (1, num - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % num
            if x == num - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(val, p):
    val %= p
    if val == 0:
        return 0
    if p == 2:
        return val
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(val, (p + 1) // 4, p)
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
    t = pow(val, q, p)
    r = pow(val, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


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


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    k = int(k)
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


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


def certify_curve(c):
    p, a, b, n, G = c["p"], c["a"], c["b"], c["n"], c["G"]
    assert is_prime(p) and is_prime(n)
    assert abs(n - (p + 1)) <= 2 * math.isqrt(p) + 1
    assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
    assert ec_mul(n, G, p, a) is None
    assert ec_mul(n - 1, G, p, a) == ec_neg(G, p)
    return True


def certify_24bit_curve():
    p = 16777213
    a = 1
    b = 94
    G = None
    for x in range(1, 50):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            G = (x, y)
            break
    assert G is not None
    orders = bsgs_unique_order(G, p, a)
    assert len(orders) == 1
    n = orders[0]
    c = {"name": "p24", "p": p, "a": a, "b": b, "n": n, "G": G}
    certify_curve(c)
    return c


SECP256K1 = {
    "name": "secp256k1",
    "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    "a": 0,
    "b": 7,
    "n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    "G": (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    ),
}


def x_coord(pt, n):
    assert pt is not None
    return pt[0] % n


def ecdsa_sign(c, x, z, k):
    p, a, n, G = c["p"], c["a"], c["n"], c["G"]
    R = ec_mul(k, G, p, a)
    r = x_coord(R, n)
    if r == 0:
        return None
    s = (pow(k, -1, n) * (z + r * x)) % n
    if s == 0:
        return None
    return (r, s, R)


def ecdsa_ver_point(c, Q, z, r, s):
    p, a, n, G = c["p"], c["a"], c["n"], c["G"]
    s_inv = pow(s, -1, n)
    u1 = (z * s_inv) % n
    u2 = (r * s_inv) % n
    return ec_add(ec_mul(u1, G, p, a), ec_mul(u2, Q, p, a), p, a)


def ecdsa_verify(c, Q, z, r, s):
    n = c["n"]
    if not (1 <= r < n and 1 <= s < n):
        return False
    pt = ecdsa_ver_point(c, Q, z, r, s)
    if pt is None:
        return False
    return x_coord(pt, n) == r


def solve_quadratic_mod_prime(c2, c1, c0, n):
    """Exact root solver for c2*X^2 + c1*X + c0 == 0 over prime field F_n (odd prime n)."""
    c2 %= n
    c1 %= n
    c0 %= n
    assert c2 != 0 or c1 != 0 or c0 != 0
    if c2 == 0:
        if c1 == 0:
            return []
        return [(-c0 * pow(c1, -1, n)) % n]
    disc = (c1 * c1 - 4 * c2 * c0) % n
    sq = tonelli_shanks(disc, n)
    if sq is None:
        return []
    inv2a = pow((2 * c2) % n, -1, n)
    r1 = ((-c1 + sq) * inv2a) % n
    r2 = ((-c1 - sq) * inv2a) % n
    return sorted({r1, r2})


def check_exhaustive_quadratic_zmod17():
    n = 17
    nonzero_polys = 0
    max_roots = 0
    exact_two_hit = False
    for c2 in range(n):
        for c1 in range(n):
            for c0 in range(n):
                if c2 == 0 and c1 == 0 and c0 == 0:
                    continue
                nonzero_polys += 1
                roots = [x for x in range(n) if (c2 * x * x + c1 * x + c0) % n == 0]
                if len(roots) > max_roots:
                    max_roots = len(roots)
                if len(roots) == 2:
                    exact_two_hit = True
    return {
        "zmod17_nonzero_quadratics": nonzero_polys,
        "zmod17_max_roots": max_roots,
        "zmod17_exact_two_hit": exact_two_hit,
    }


def check_curve(c, prefix, rng, trials=12):
    p, a, n, G = c["p"], c["a"], c["n"], c["G"]
    complete_ok = 0
    malleability_ok = 0
    reject_ok = 0
    reuse_ok = 0
    degen_s_eq_ok = 0
    fork_extract_ok = 0
    agm_linear_ok = 0
    agm_quad_ok = 0
    agm_quad_max_roots = 0

    for _ in range(trials):
        x = rng.randrange(2, n - 1)
        Q = ec_mul(x, G, p, a)
        assert ec_mul(n, Q, p, a) is None

        # 1. Completeness, malleability (r, -s), and forgery rejection
        while True:
            k = rng.randrange(2, n - 1)
            z1 = rng.randrange(1, n)
            sig1 = ecdsa_sign(c, x, z1, k)
            if sig1 is not None:
                break
        r, s1, R1 = sig1
        if ecdsa_verify(c, Q, z1, r, s1):
            complete_ok += 1
        if ecdsa_verify(c, Q, z1, r, (-s1) % n):
            malleability_ok += 1
        if not ecdsa_verify(c, Q, (z1 + 1) % n, r, s1):
            reject_ok += 1

        # 2. Exact nonce-reuse key recovery (k1 = k2 = k, z1 != z2)
        while True:
            z2 = rng.randrange(1, n)
            if z2 == z1:
                continue
            sig2 = ecdsa_sign(c, x, z2, k)
            if sig2 is not None:
                break
        r2, s2, R2 = sig2
        assert r2 == r and R2 == R1 and s1 != s2
        k_rec = ((z1 - z2) * pow((s1 - s2) % n, -1, n)) % n
        x_rec = ((s1 * z2 - s2 * z1) * pow((r * (s2 - s1)) % n, -1, n)) % n
        if k_rec == k and x_rec == x and ec_mul(x_rec, G, p, a) == Q:
            reuse_ok += 1

        # 3. Degenerate case s1 = s2 with z1 != z2 under negated nonce k2 = -k (same r!):
        # s1 = k^-1 * (z1 + r*x) == (-k)^-1 * (z2 + r*x) <=> z2 = -(z1 + 2*r*x) mod n
        z_deg = (-(z1 + 2 * r * x)) % n
        if z_deg == z1:
            # Extremely unlikely unless z1 + r*x == 0, impossible since s1 != 0
            raise AssertionError("Unexpected z_deg == z1")
        sig_deg = ecdsa_sign(c, x, z_deg, (-k) % n)
        assert sig_deg is not None
        r_deg, s_deg, R_deg = sig_deg
        assert r_deg == r and s_deg == s1 and R_deg == ec_neg(R1, p)
        assert ecdsa_verify(c, Q, z_deg, r_deg, s_deg)
        x_deg = (-(z1 + z_deg) * pow((2 * r) % n, -1, n)) % n
        if x_deg == x and ec_mul(x_deg, G, p, a) == Q:
            degen_s_eq_ok += 1

        # 4. General forked-transcript two-signature point extraction (shared R1)
        # Construct second valid verification equation sharing exact point R1 with distinct r_f, z_f
        r_f = (r + rng.randrange(1, n - 1)) % n
        if r_f == 0:
            r_f = 1
        z_f = (k * ((s1 + 7) % n) - r_f * x) % n
        s_f = (pow(k, -1, n) * (z_f + r_f * x)) % n
        assert s_f != 0 and (r * s_f - r_f * s1) % n != 0
        assert ecdsa_ver_point(c, Q, z_f, r_f, s_f) == R1
        x_fork = ((s1 * z_f - s_f * z1) * pow((r * s_f - r_f * s1) % n, -1, n)) % n
        if x_fork == x and ec_mul(x_fork, G, p, a) == Q:
            fork_extract_ok += 1

        # 5a. Multi-oracle AGM collapse + linear ECDSA->ECDLP extraction
        m_oracles = 4
        u_or = [rng.randrange(1, n) for _ in range(m_oracles)]
        v_or = [rng.randrange(1, n) for _ in range(m_oracles)]
        c_or = [rng.randrange(1, n) for _ in range(m_oracles)]
        H_pts = [ec_add(ec_mul(u_or[i], G, p, a), ec_mul(v_or[i], Q, p, a), p, a) for i in range(m_oracles)]
        beta = rng.randrange(1, n)
        while (beta * s1 - r) % n == 0:
            beta = rng.randrange(1, n)
        alpha = (k - beta * x) % n
        c_G = (alpha - sum(c_or[i] * u_or[i] for i in range(m_oracles))) % n
        c_Q = (beta - sum(c_or[i] * v_or[i] for i in range(m_oracles))) % n
        # Reconstruct R_agm from G, Q, and oracle points H_pts
        R_agm = ec_add(ec_mul(c_G, G, p, a), ec_mul(c_Q, Q, p, a), p, a)
        for i in range(m_oracles):
            R_agm = ec_add(R_agm, ec_mul(c_or[i], H_pts[i], p, a), p, a)
        assert R_agm == R1
        x_lin = ((z1 - alpha * s1) * pow((beta * s1 - r) % n, -1, n)) % n
        if x_lin == x and ec_mul(x_lin, G, p, a) == Q:
            agm_linear_ok += 1

        # 5b. Quadratic AGM ECDSA polynomial (degree 2, <= 2 roots) & unique candidate filtering
        delta = rng.randrange(1, n)
        gamma = (s1 - delta * x) % n
        # Relation: (gamma + delta*x)*(alpha + beta*x) == z1 + r*x (mod n)
        c2 = (beta * delta) % n
        c1 = (alpha * delta + beta * gamma - r) % n
        c0 = (alpha * gamma - z1) % n
        assert c2 != 0
        assert (c2 * x * x + c1 * x + c0) % n == 0
        roots = solve_quadratic_mod_prime(c2, c1, c0, n)
        if len(roots) > agm_quad_max_roots:
            agm_quad_max_roots = len(roots)
        matched = [y for y in roots if ec_mul(y, G, p, a) == Q]
        if len(roots) <= 2 and x in roots and matched == [x]:
            agm_quad_ok += 1

    return {
        f"{prefix}_complete_ok": complete_ok,
        f"{prefix}_malleability_ok": malleability_ok,
        f"{prefix}_reject_ok": reject_ok,
        f"{prefix}_reuse_ok": reuse_ok,
        f"{prefix}_degen_s_eq_ok": degen_s_eq_ok,
        f"{prefix}_fork_extract_ok": fork_extract_ok,
        f"{prefix}_agm_linear_ok": agm_linear_ok,
        f"{prefix}_agm_quad_ok": agm_quad_ok,
        f"{prefix}_agm_quad_max_roots": agm_quad_max_roots,
    }


def main():
    p24 = certify_24bit_curve()
    assert certify_curve(SECP256K1)

    rng = random.Random(202612202460)
    res = {
        "curves_certified": 2,
        "p24_p": p24["p"],
        "p24_n": p24["n"],
        "p24_n_bits": p24["n"].bit_length(),
        "secp256k1_n_bits": SECP256K1["n"].bit_length(),
    }
    res.update(check_exhaustive_quadratic_zmod17())
    res.update(check_curve(p24, "p24", rng, trials=12))
    res.update(check_curve(SECP256K1, "secp", rng, trials=8))

    all_passed = (
        res["curves_certified"] == 2
        and res["zmod17_nonzero_quadratics"] == 4912
        and res["zmod17_max_roots"] == 2
        and res["zmod17_exact_two_hit"]
        and res["p24_agm_quad_max_roots"] <= 2
        and res["secp_agm_quad_max_roots"] <= 2
        and all(
            res[f"{pref}_{k}"] == exp
            for pref, exp in (("p24", 12), ("secp", 8))
            for k in (
                "complete_ok",
                "malleability_ok",
                "reject_ok",
                "reuse_ok",
                "degen_s_eq_ok",
                "fork_extract_ok",
                "agm_linear_ok",
                "agm_quad_ok",
            )
        )
    )
    res["all_passed"] = all_passed
    assert all_passed, "Verification failed"
    print(json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
