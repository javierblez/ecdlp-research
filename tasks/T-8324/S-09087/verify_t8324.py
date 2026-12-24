#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8324 (ECDLP.R400J0.H3):
universal BLS-6d cyclotomic divisibility and minimal embedding degree k = 6d.

For each d in {1, 2, 4, 8}, deterministically scans seeds z = 3*k + 1 until
  r_d(z) = z^(2d) - z^d + 1
  p_d(z) = ((z - 1)^2 * r_d(z) + 3*z) / 3 = 3*k^2 * r_d(z) + z
are probable prime (20-base Miller-Rabin).  For each d it verifies:
  1. exact factorizations
       p^(6d) - 1 = (p^(3d) - 1)(p^d + 1)(p^(2d) - p^d + 1)
       p^(3d) + 1 = (p^d + 1)(p^(2d) - p^d + 1)
     and r | (p^(2d) - p^d + 1);
  2. minimal embedding degree k = 6d: p^(6d) = 1 mod r and p^e != 1 mod r
     for every proper divisor e of 6d;
  3. a concrete j = 0 curve E_b: y^2 = x^3 + b over F_p and point P with
     Q = [h1]P (h1 = (z-1)^2/3 = 3*k^2) nontrivial and satisfying genuinely
     unreduced [r]Q = O and [r-1]Q = -Q.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json
import math

DS = (1, 2, 4, 8)
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def r_val(d, z):
    zd = pow(z, d)
    return zd * zd - zd + 1


def p_val(d, z):
    k = (z - 1) // 3
    return 3 * k * k * r_val(d, z) + z


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z0 = 2
    while pow(z0, (p - 1) // 2, p) != p - 1:
        z0 += 1
    m, c, t, r0 = s, pow(z0, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r0 = i, (b * b) % p, (t * b * b) % p, (r0 * b) % p
    return r0


def on_curve(pt, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, pt, p):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def main():
    violations = 0
    out = {
        "task_id": "T-8324",
        "theorem": "ECDLP.R400J0.H3",
        "ds_tested_str": ",".join(str(d) for d in DS),
        "d_count": len(DS),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    for d in DS:
        found = None
        k = 1
        while k < 20000:
            z = 3 * k + 1
            r = r_val(d, z)
            p = p_val(d, z)
            if p > 1 and r > 1 and is_probable_prime(p) and is_probable_prime(r):
                found = (z, k, p, r)
                break
            k += 1
        if found is None:
            violations += 1
            out[f"d{d}_found"] = False
            continue
        z, k, p, r = found
        K = 6 * d
        phi = pow(p, 2 * d, r) - pow(p, d, r) + 1
        phi_mod = phi % r
        div_phi_ok = (phi_mod == 0)
        fac1_ok = (
            (pow(p, 6 * d) - 1)
            == (pow(p, 3 * d) - 1) * (pow(p, d) + 1) * (pow(p, 2 * d) - pow(p, d) + 1)
        )
        fac2_ok = (
            (pow(p, 3 * d) + 1)
            == (pow(p, d) + 1) * (pow(p, 2 * d) - pow(p, d) + 1)
        )
        order_pow_ok = (pow(p, K, r) == 1)
        proper_divisors = [e for e in range(1, K) if K % e == 0]
        minimal_ok = order_pow_ok and all(pow(p, e, r) != 1 for e in proper_divisors)

        # Find a concrete j=0 curve point whose cofactor-cleared point has order r.
        h1 = 3 * k * k
        curve_found = None
        x_limit = min(60, p)
        for b in range(1, 100):
            for x in range(x_limit):
                rhs = (x * x * x + b) % p
                if rhs == 0:
                    continue
                y = sqrt_mod(rhs, p)
                if y is None or y == 0:
                    continue
                pt = (x, y)
                Q = ec_mul_unreduced(h1, pt, p)
                if Q is not None and on_curve(Q, b, p) and ec_mul_unreduced(r, Q, p) is None:
                    curve_found = (b, pt, Q)
                    break
            if curve_found is not None:
                break
        curve_ok = False
        if curve_found is not None:
            b, pt, Q = curve_found
            curve_ok = (
                on_curve(pt, b, p)
                and on_curve(Q, b, p)
                and ec_mul_unreduced(h1, pt, p) == Q
                and ec_mul_unreduced(r, Q, p) is None
                and ec_mul_unreduced(r - 1, Q, p) == ec_neg(Q, p)
            )

        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        if not (
            div_phi_ok and fac1_ok and fac2_ok and minimal_ok and curve_ok
            and p_prime and r_prime
        ):
            violations += 1
        out[f"d{d}_found"] = True
        out[f"d{d}_z"] = z
        out[f"d{d}_z_mod3"] = z % 3
        out[f"d{d}_p_bits"] = p.bit_length()
        out[f"d{d}_r_bits"] = r.bit_length()
        out[f"d{d}_p_hex"] = hex(p)
        out[f"d{d}_r_hex"] = hex(r)
        out[f"d{d}_embedding_degree"] = K
        out[f"d{d}_p_probable_prime"] = p_prime
        out[f"d{d}_r_probable_prime"] = r_prime
        out[f"d{d}_phi_divisibility_ok"] = div_phi_ok
        out[f"d{d}_factorization1_ok"] = fac1_ok
        out[f"d{d}_factorization2_ok"] = fac2_ok
        out[f"d{d}_minimal_embedding_k_eq_6d_ok"] = minimal_ok
        out[f"d{d}_curve_b"] = curve_found[0] if curve_found else 0
        out[f"d{d}_curve_point_hex"] = (
            hex(curve_found[1][0]) + "," + hex(curve_found[1][1])
            if curve_found else ""
        )
        out[f"d{d}_curve_order_r_point_ok"] = curve_ok

    out["violations"] = violations
    out["ok"] = violations == 0 and all(out.get(f"d{d}_found", False) for d in DS)
    print("T-8324 universal BLS-6d embedding-degree verifier: d=1,2,4,8 concrete prime curves.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
