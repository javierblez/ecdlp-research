#!/usr/bin/env python3
"""Pure-stdlib verifier for KSS18 cyclotomic Phi_18 divisibility and k = 18.

For five concrete KSS18 prime curves (x in {-1540, -1750, 3584, -3934, -10738}),
this script checks:
  1. exact KSS18 polynomial parametrization p = P(x)/21, t = T(x)/7, r = R(x)/343;
  2. primality of p and r by trial division plus 32-base Miller-Rabin;
  3. exact group order relation p + 1 - t = h * r;
  4. r | Phi_18(p) = p^6 - p^3 + 1;
  5. r does not divide p^d - 1 for every proper divisor d of 18 ({1,2,3,6,9}),
     while p^18 = 1 (mod r), proving the exact multiplicative order is k = 18;
  6. an explicit curve E: y^2 = x^3 + b over F_p carrying a point Q of exact
     order r (Q != O and [r]Q = O), with Q obtained by cofactor clearing.
"""
import json
import time

X_VALUES = [-1540, -1750, 3584, -3934, -10738]
PROPER_DIVISORS_OF_18 = (1, 2, 3, 6, 9)


def sieve_primes(limit):
    mark = bytearray(b"\x01") * (limit + 1)
    mark[0] = mark[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if mark[i]:
            mark[i * i:limit + 1:i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(limit + 1) if mark[i]]


SMALL_PRIMES = tuple(sieve_primes(2000))
MR_BASES = tuple(sieve_primes(140))[:32]


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def kss18_values(x):
    P = (x ** 8 + 5 * x ** 7 + 7 * x ** 6 + 37 * x ** 5 + 188 * x ** 4
         + 259 * x ** 3 + 343 * x ** 2 + 1763 * x + 2401)
    T = x ** 4 + 16 * x + 7
    R = x ** 6 + 37 * x ** 3 + 343
    if P % 21 != 0 or T % 7 != 0 or R % 343 != 0:
        raise ValueError("non-integral KSS18 parameter")
    return P // 21, T // 7, R // 343


def sqrt_mod(a, p):
    """Tonelli-Shanks square root modulo an odd prime p; None if nonsquare."""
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
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return r


def ec_add(P, Q, p):
    """Affine chord-and-tangent addition on y^2 = x^3 + b (b implicit)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(P, k, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p)
        P = ec_add(P, P, p)
        k >>= 1
    return R


def find_order_r_point(p, r, h):
    for b in range(1, 40):
        for xv in range(1, 100):
            rhs = (xv ** 3 + b) % p
            y = sqrt_mod(rhs, p)
            if y is None:
                continue
            P = (xv % p, y % p)
            Q = ec_mul(P, h, p)
            if Q is not None and ec_mul(Q, r, p) is None:
                return b, xv, Q
    return None


def main():
    t0 = time.time()
    curves = []
    all_ok = True
    total_proper_checks = 0
    for x in X_VALUES:
        p, t, r = kss18_values(x)
        assert p > 3 and r > 3
        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        sigma = p + 1 - t
        cofactor_ok = sigma > 0 and sigma % r == 0
        h = sigma // r if cofactor_ok else 0
        phi18 = p ** 6 - p ** 3 + 1
        r_divides_phi18 = phi18 % r == 0
        p_pow_18_ok = pow(p, 18, r) == 1
        proper_nonzero = {}
        for d in PROPER_DIVISORS_OF_18:
            nonzero = pow(p, d, r) != 1
            proper_nonzero[str(d)] = nonzero
            total_proper_checks += 1
        all_proper = all(proper_nonzero.values())
        point_info = find_order_r_point(p, r, h) if (cofactor_ok and h > 0) else None
        point_ok = point_info is not None
        k_exact = 18 if (r_divides_phi18 and p_pow_18_ok and all_proper) else None
        row = {
            "x": x,
            "p_bits": p.bit_length(),
            "r_bits": r.bit_length(),
            "p_mod_3": p % 3,
            "trace": t,
            "cofactor": h,
            "p_prime": p_prime,
            "r_prime": r_prime,
            "cofactor_times_r_eq_order": cofactor_ok,
            "r_divides_phi18": r_divides_phi18,
            "p_pow_18_eq_1": p_pow_18_ok,
            "proper_divisor_nonzero": proper_nonzero,
            "exact_embedding_degree": k_exact,
            "curve_b": point_info[0] if point_ok else None,
            "point_x": point_info[1] if point_ok else None,
            "point_order_r": point_ok,
        }
        curves.append(row)
        all_ok = all_ok and p_prime and r_prime and cofactor_ok and r_divides_phi18 \
            and p_pow_18_ok and all_proper and point_ok and k_exact == 18

    result = {
        "ok": bool(all_ok),
        "curves_verified": len(curves) if all_ok else 0,
        "embedding_degree_min": min(c["exact_embedding_degree"] for c in curves)
        if all(c["exact_embedding_degree"] is not None for c in curves) else None,
        "embedding_degree_max": max(c["exact_embedding_degree"] for c in curves)
        if all(c["exact_embedding_degree"] is not None for c in curves) else None,
        "violations": 0 if all_ok else 1,
        "all_r_divide_phi18": all(c["r_divides_phi18"] for c in curves),
        "all_proper_divisor_nonzero": all(
            all(c["proper_divisor_nonzero"].values()) for c in curves),
        "total_proper_divisor_checks": total_proper_checks,
        "all_points_have_order_r": all(c["point_order_r"] for c in curves),
        "x_params": X_VALUES,
        "p_bits": [c["p_bits"] for c in curves],
        "r_bits": [c["r_bits"] for c in curves],
        "b_values": [c["curve_b"] for c in curves],
    }
    print("KSS18 Phi_18 divisibility / embedding-degree k=18 verifier")
    for row in curves:
        print("x=%d p_bits=%d r_bits=%d r|Phi18=%s k=%s b=%s order_r=%s (%.3fs)" % (
            row["x"], row["p_bits"], row["r_bits"], row["r_divides_phi18"],
            row["exact_embedding_degree"], row["curve_b"], row["point_order_r"],
            time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
