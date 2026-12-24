#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8348 (ECDLP.R402J0.H3):
universal BLS-3d cyclotomic divisibility r | (p^(2d)+p^d+1) and minimal
embedding degree k = 3d.

For d in {3,5,7}, deterministic BLS-3d seeds:
  d=3: u=54 (p and r both prime), d=5: u=1, d=7: u=2 (p prime; r is reducible
  as (x^2+x+1)*Phi_{3d}(x)/3 when 3 does not divide d, so no prime-order BLS-3d
  curve exists at d=5,7; the multiplicative order of p modulo r is still 3d).
With x=3u+1, r=(x^(2d)+x^d+1)/3, p=9u^2*r+x:
  1. certifies p prime (20-base Miller-Rabin);
  2. verifies r | (p^(2d)+p^d+1), exact factorization
     p^(3d)-1 = (p^d-1)(p^(2d)+p^d+1), and p^(3d) = 1 mod r;
  3. verifies minimal multiplicative order of p mod r equals k = 3d:
     p^e != 1 mod r for every proper divisor e of 3d;
  4. constructs a concrete j=0 curve E_b: y^2=x^3+b over F_p and point P with
     Q=[h]P (h=9u^2) nonzero and genuinely unreduced [r]Q=O.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json

SEEDS = {3: 54, 5: 1, 7: 2}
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
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def on_curve(pt, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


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
        "task_id": "T-8348",
        "theorem": "ECDLP.R402J0.H3",
        "ds_tested_str": ",".join(str(d) for d in (3, 5, 7)),
        "d_count": 3,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    for d in (3, 5, 7):
        u = SEEDS[d]
        x = 3 * u + 1
        r = (pow(x, 2 * d) + pow(x, d) + 1) // 3
        p = 9 * u * u * r + x
        t = x + 1
        K = 3 * d
        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        div_ok = ((pow(p, 2 * d, r) + pow(p, d, r) + 1) % r == 0)
        fac_ok = (
            (pow(p, 3 * d) - 1)
            == (pow(p, d) - 1) * (pow(p, 2 * d) + pow(p, d) + 1)
        )
        order_pow_ok = (pow(p, K, r) == 1)
        proper_divisors = [e for e in range(1, K) if K % e == 0]
        minimal_ok = order_pow_ok and all(pow(p, e, r) != 1 for e in proper_divisors)
        cofactor_ok = (p + 1 - t == 9 * u * u * r) and ((r - 1) % u == 0)

        # Concrete j=0 curve with h*r order relation and r-torsion point.
        h = 9 * u * u
        curve_found = None
        x_limit = min(200, p)
        for b in range(1, 200):
            for px in range(1, x_limit):
                rhs = (px * px * px + b) % p
                if rhs == 0:
                    continue
                py = sqrt_mod(rhs, p)
                if py is None or py == 0:
                    continue
                P0 = (px, py)
                Q = ec_mul_unreduced(h, P0, p)
                if Q is not None and on_curve(Q, b, p) and ec_mul_unreduced(r, Q, p) is None:
                    curve_found = (b, P0, Q)
                    break
            if curve_found is not None:
                break
        curve_ok = False
        if curve_found is not None:
            b, P0, Q = curve_found
            curve_ok = (
                on_curve(P0, b, p)
                and on_curve(Q, b, p)
                and ec_mul_unreduced(h, P0, p) == Q
                and ec_mul_unreduced(r, Q, p) is None
            )
        if not (
            p_prime and div_ok and fac_ok and order_pow_ok and minimal_ok
            and cofactor_ok and curve_ok
        ):
            violations += 1
        out[f"d{d}_u"] = u
        out[f"d{d}_p_bits"] = p.bit_length()
        out[f"d{d}_r_bits"] = r.bit_length()
        out[f"d{d}_p_hex"] = hex(p)
        out[f"d{d}_r_hex"] = hex(r)
        out[f"d{d}_p_probable_prime"] = p_prime
        out[f"d{d}_r_probable_prime"] = r_prime
        out[f"d{d}_phi_divisibility_ok"] = div_ok
        out[f"d{d}_factorization_ok"] = fac_ok
        out[f"d{d}_embedding_degree"] = K
        out[f"d{d}_minimal_order_3d_ok"] = minimal_ok
        out[f"d{d}_cofactor_relation_ok"] = cofactor_ok
        out[f"d{d}_curve_b"] = curve_found[0] if curve_found else 0
        out[f"d{d}_curve_r_torsion_point_ok"] = curve_ok

    out["violations"] = violations
    out["ok"] = violations == 0
    print("T-8348 universal BLS-3d cyclotomic/minimal-order verifier: d=3,5,7 concrete curves.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
