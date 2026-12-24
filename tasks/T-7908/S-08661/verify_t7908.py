#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7908 (J0-BW6-K6.3 / R907):
Exact Cocks-Pinch k = 6 j = 0 curve generator & F_{p^6} final-exponentiation verifier.

1. Takes 5 inline deterministic 24-bit primes r == 1 (mod 6) and constructs
   5 explicit k = 6 pairing-friendly j = 0 curves E_b / F_p: y^2 = x^3 + b
   via Cocks-Pinch (t - 1 == zeta_6 mod r, 4*p = t^2 + 3*v^2, p == 7 mod 12),
   verifying primality, Cornacchia norm, r | #E_b(F_p), r | (t^2 - 3*t + 3),
   r | Phi_6(p), exact embedding degree k = 6, and an explicit G_1 generator
   of exact prime order r on E_b(F_p).
2. Implements full F_{p^2} = F_p[u]/(u^2 + 1) and F_{p^6} = F_{p^2}[w]/(w^3 - xi)
   field arithmetic (with verified non-cube xi in F_{p^2}) and checks for 10
   random elements f in F_{p^6}^* per curve (50/50 total):
   - exact inverse f * f^{-1} = 1,
   - easy part g = f^{(p^3 - 1)(p + 1)} satisfies g^{p^3} = g^{-1} (unitary)
     and g^{p^2 - p + 1} = 1 (cyclotomic subgroup G_{Phi_6}),
   - hard part h = g^{(p^2 - p + 1)/r} satisfies h^r = 1 (and tracks h != 1).
"""
import json
import random

# 5 inline deterministic 24-bit primes r == 1 (mod 6)
PRIMES_24B = [
    8388619,
    8388637,
    8388673,
    8388691,
    8388697,
]


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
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


def ec_add(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def find_point_p3mod4(b, p, start_x=1):
    for x in range(start_x, start_x + 500):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            assert (y * y - rhs) % p == 0
            return (x, y)
    raise RuntimeError("No curve point found")


def cocks_pinch_k6_j0(r):
    """Construct k = 6 j = 0 curve E_b / F_p via Cocks-Pinch for prime r == 1 (mod 6)."""
    assert r.bit_length() == 24 and r % 6 == 1 and is_prime(r)
    # 1. Primitive cube root w3 and primitive 6th root z6 = -w3 mod r (z6^2 - z6 + 1 = 0)
    z6 = None
    for g in range(2, 200):
        w3 = pow(g, (r - 1) // 3, r)
        if w3 != 1 and (w3 * w3 + w3 + 1) % r == 0:
            z6 = (-w3) % r
            break
    assert z6 is not None and (z6 * z6 - z6 + 1) % r == 0

    # 2. Trace t0 = z6 + 1 mod r and v0 = (t0 - 2) / (2*z6 - 1) mod r
    t0 = (z6 + 1) % r
    s3 = (2 * z6 - 1) % r
    assert (s3 * s3 + 3) % r == 0
    v0 = ((t0 - 2) * pow(s3, -1, r)) % r
    assert ((t0 - 2) ** 2 + 3 * v0 * v0) % r == 0

    # 3. Choose t == t0 (mod r) with t == 0 (mod 4) and 3 nmid t, so for v == 2 (mod 4),
    #    p = (t/2)^2 + 3*(v/2)^2 is guaranteed p == 7 (mod 12) (both p == 3 mod 4 and p == 1 mod 3)
    t = t0
    while t % 4 != 0 or t % 3 == 0:
        t += r
    p = None
    v = None
    for k in range(0, 5000):
        vc = v0 + k * r
        if vc % 4 != 2:
            continue
        num = t * t + 3 * vc * vc
        assert num % 4 == 0
        pc = num // 4
        if pc % 12 == 7 and is_prime(pc):
            p = pc
            v = vc
            break
    assert p is not None and 4 * p == t * t + 3 * v * v

    # 4. Find b in F_p giving E_b: y^2 = x^3 + b of exact order n = p + 1 - t
    n = p + 1 - t
    assert n % r == 0
    h_cof = n // r
    b_found = None
    G_found = None
    for b in range(1, 200):
        pt1 = find_point_p3mod4(b, p, start_x=1)
        if ec_mul(n, pt1, p) is not None:
            continue
        pt2 = find_point_p3mod4(b, p, start_x=pt1[0] + 1)
        if ec_mul(n, pt2, p) is not None:
            continue
        G = ec_mul(h_cof, pt1, p)
        if G is not None and ec_mul(r, G, p) is None:
            b_found = b
            G_found = G
            break
    assert b_found is not None
    return p, t, v, z6, b_found, n, G_found


# --- F_{p^2} = F_p[u] / (u^2 + 1) for p == 3 (mod 4) ---
def fp2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_neg(a, p):
    return ((-a[0]) % p, (-a[1]) % p)


def fp2_mul(a, b, p):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_inv(a, p):
    norm = (a[0] * a[0] + a[1] * a[1]) % p
    inv_n = pow(norm, -1, p)
    return ((a[0] * inv_n) % p, ((-a[1]) * inv_n) % p)


def fp2_pow(a, e, p):
    res = (1, 0)
    cur = a
    while e > 0:
        if e & 1:
            res = fp2_mul(res, cur, p)
        cur = fp2_mul(cur, cur, p)
        e >>= 1
    return res


def find_noncube_xi_fp2(p):
    """Find xi = (a, 1) in F_{p^2} that is a non-cube (xi^{(p^2-1)/3} != 1)."""
    exp = (p * p - 1) // 3
    for a in range(1, 200):
        xi = (a, 1)
        if fp2_pow(xi, exp, p) != (1, 0):
            return xi
    raise RuntimeError("No non-cube xi found in F_{p^2}")


# --- F_{p^6} = F_{p^2}[w] / (w^3 - xi) ---
FP6_ZERO = ((0, 0), (0, 0), (0, 0))
FP6_ONE = ((1, 0), (0, 0), (0, 0))


def fp6_mul(A, B, xi, p):
    a0, a1, a2 = A
    b0, b1, b2 = B
    # c0 = a0*b0 + xi*(a1*b2 + a2*b1)
    # c1 = a0*b1 + a1*b0 + xi*(a2*b2)
    # c2 = a0*b2 + a1*b1 + a2*b0
    c0 = fp2_add(
        fp2_mul(a0, b0, p),
        fp2_mul(xi, fp2_add(fp2_mul(a1, b2, p), fp2_mul(a2, b1, p), p), p),
        p,
    )
    c1 = fp2_add(
        fp2_add(fp2_mul(a0, b1, p), fp2_mul(a1, b0, p), p),
        fp2_mul(xi, fp2_mul(a2, b2, p), p),
        p,
    )
    c2 = fp2_add(
        fp2_add(fp2_mul(a0, b2, p), fp2_mul(a1, b1, p), p),
        fp2_mul(a2, b0, p),
        p,
    )
    return (c0, c1, c2)


def fp6_inv(A, xi, p):
    """Exact cubic-extension inversion in F_{p^2}[w]/(w^3 - xi):
    A^{-1} = (t0, t1, t2) / norm where
      t0 = a0^2 - xi*a1*a2, t1 = xi*a2^2 - a0*a1, t2 = a1^2 - a0*a2,
      norm = a0*t0 + xi*(a2*t1 + a1*t2)."""
    a0, a1, a2 = A
    t0 = fp2_sub(fp2_mul(a0, a0, p), fp2_mul(xi, fp2_mul(a1, a2, p), p), p)
    t1 = fp2_sub(fp2_mul(xi, fp2_mul(a2, a2, p), p), fp2_mul(a0, a1, p), p)
    t2 = fp2_sub(fp2_mul(a1, a1, p), fp2_mul(a0, a2, p), p)
    norm = fp2_add(
        fp2_mul(a0, t0, p),
        fp2_mul(xi, fp2_add(fp2_mul(a2, t1, p), fp2_mul(a1, t2, p), p), p),
        p,
    )
    inv_n = fp2_inv(norm, p)
    return (fp2_mul(t0, inv_n, p), fp2_mul(t1, inv_n, p), fp2_mul(t2, inv_n, p))


def fp6_pow(A, e, xi, p):
    res = FP6_ONE
    cur = A
    while e > 0:
        if e & 1:
            res = fp6_mul(res, cur, xi, p)
        cur = fp6_mul(cur, cur, xi, p)
        e >>= 1
    return res


def main():
    violations = 0
    rng = random.Random(79082026)

    curves_ok = 0
    inv_checks = 0
    unitary_checks = 0
    cyclotomic_checks = 0
    rtorsion_checks = 0
    nontrivial_h_count = 0
    min_p_bits = 10**9
    max_p_bits = 0

    for r in PRIMES_24B:
        p, t, v, z6, b, n, G = cocks_pinch_k6_j0(r)
        min_p_bits = min(min_p_bits, p.bit_length())
        max_p_bits = max(max_p_bits, p.bit_length())

        # Verify all k = 6 j = 0 curve criteria
        phi6_p = p * p - p + 1
        c_ok = (
            is_prime(r)
            and is_prime(p)
            and (4 * p == t * t + 3 * v * v)
            and (n % r == 0)
            and ((t * t - 3 * t + 3) % r == 0)
            and (phi6_p % r == 0)
            and ((pow(p, 3, r) + 1) % r == 0)
            and ((pow(p, 6, r) - 1) % r == 0)
            and all((pow(p, d, r) - 1) % r != 0 for d in (1, 2, 3))
            and (G is not None)
            and ((G[1] * G[1] - (pow(G[0], 3, p) + b)) % p == 0)
            and (ec_mul(r, G, p) is None)
        )
        if c_ok:
            curves_ok += 1
        else:
            violations += 1

        # Build F_{p^6} = F_{p^2}[w] / (w^3 - xi)
        xi = find_noncube_xi_fp2(p)
        easy_exp = (p**3 - 1) * (p + 1)
        hard_exp = phi6_p // r
        assert hard_exp * r == phi6_p

        for _ in range(10):
            # Sample random nonzero f in F_{p^6}^*
            while True:
                f = (
                    (rng.randrange(p), rng.randrange(p)),
                    (rng.randrange(p), rng.randrange(p)),
                    (rng.randrange(p), rng.randrange(p)),
                )
                if f != FP6_ZERO:
                    break

            # 1. Exact field inverse check
            f_inv = fp6_inv(f, xi, p)
            if fp6_mul(f, f_inv, xi, p) == FP6_ONE:
                inv_checks += 1
            else:
                violations += 1

            # 2. Easy part: g = f^{(p^3 - 1)(p + 1)}
            g = fp6_pow(f, easy_exp, xi, p)
            g_inv = fp6_inv(g, xi, p)
            g_p3 = fp6_pow(g, p**3, xi, p)
            if g_p3 == g_inv and fp6_mul(g_p3, g, xi, p) == FP6_ONE:
                unitary_checks += 1
            else:
                violations += 1

            # 3. Cyclotomic subgroup G_{Phi_6}: g^{p^2 - p + 1} == 1
            if fp6_pow(g, phi6_p, xi, p) == FP6_ONE:
                cyclotomic_checks += 1
            else:
                violations += 1

            # 4. Hard part: h = g^{(p^2 - p + 1)/r} satisfies h^r == 1
            h = fp6_pow(g, hard_exp, xi, p)
            if fp6_pow(h, r, xi, p) == FP6_ONE:
                rtorsion_checks += 1
                if h != FP6_ONE:
                    nontrivial_h_count += 1
            else:
                violations += 1

    out = {
        "task": "T-7908",
        "ok": (
            violations == 0
            and curves_ok == 5
            and inv_checks == 50
            and unitary_checks == 50
            and cyclotomic_checks == 50
            and rtorsion_checks == 50
            and nontrivial_h_count >= 45
        ),
        "violations": violations,
        "curves_constructed": curves_ok,
        "curves_target": 5,
        "r_prime_bits": 24,
        "min_p_bits": min_p_bits,
        "max_p_bits": max_p_bits,
        "fp6_elements_per_curve": 10,
        "fp6_inverse_checks": inv_checks,
        "fp6_unitary_g_p3_eq_ginv_checks": unitary_checks,
        "fp6_cyclotomic_g_phi6_eq_1_checks": cyclotomic_checks,
        "fp6_hard_part_h_r_eq_1_checks": rtorsion_checks,
        "fp6_nontrivial_h_count": nontrivial_h_count,
        "named_curve_required_by_task": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7908 Cocks-Pinch k=6: curves={curves_ok}/5 p_bits={min_p_bits}..{max_p_bits} "
        f"inv={inv_checks}/50 unitary={unitary_checks}/50 cyc={cyclotomic_checks}/50 "
        f"hr1={rtorsion_checks}/50 nontrivial_h={nontrivial_h_count}/50 violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
