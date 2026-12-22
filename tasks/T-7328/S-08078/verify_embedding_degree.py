#!/usr/bin/env python3
"""Pure-stdlib MOV embedding-degree barrier verifier for T-7328.

Checks (1) p^k != 1 mod r for 1 <= k <= 10000 on secp256k1 and NIST P-256,
(2) exact k = 12 on BN254 and BLS12-381, (3) exact ord_r(p) on 20 deterministic
20-bit prime-order curves with certified prime group order.  Prints one compact
JSON object with "ok": true.
"""
import json
import math
from hashlib import sha256

SECP256K1 = ("secp256k1",
    0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141)
P256 = ("NIST P-256",
    0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF,
    0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551)
BN254 = ("BN254",
    21888242871839275222246405745257275088696311157297823662689037894645226208583,
    21888242871839275222246405745257275088548364400416034343698204186575808495617)
BLS12381 = ("BLS12-381",
    4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787,
    52435875175126190479447740508185965837690552500527637822603658699938581184513)


def is_probable_prime(n, rounds=32):
    n = int(n)
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = small + (41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89)
    for a in bases[:rounds]:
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


def is_prime_small(n):
    n = int(n)
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def factor_small(n):
    n = int(n)
    fac = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            fac.append((d, e))
        d = 3 if d == 2 else d + 2
    if n > 1:
        fac.append((n, 1))
    return fac


def next_prime(n):
    n = int(n)
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not is_prime_small(n):
        n += 2
    return n


def multiplicative_order_mod(a, q, factors_q_minus_1):
    assert a % q != 0
    order = q - 1
    for prime, _e in factors_q_minus_1:
        while order % prime == 0 and pow(a, order // prime, q) == 1:
            order //= prime
    assert (q - 1) % order == 0 and pow(a, order, q) == 1
    for prime, _e in factor_small(order):
        assert pow(a, order // prime, q) != 1
    return order


def scan_powers(p, r, limit):
    p %= r
    x = 1
    for k in range(1, limit + 1):
        x = (x * p) % r
        if x == 1:
            return k, x
    return None, x


# Affine short-Weierstrass arithmetic over F_p.
def on_curve(P, p, a, b):
    return P is None or (P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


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
        lam = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p, a):
    if k < 0:
        return ec_neg(ec_mul(-k, P, p, a), p)
    res = None
    base = P
    while k:
        if k & 1:
            res = ec_add(res, base, p, a)
        base = ec_add(base, base, p, a)
        k >>= 1
    return res


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b % p, t * b * b % p, b * b % p, i
    return r


def find_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = mod_sqrt(rhs, p)
        if y is not None:
            return (x, y)
    return None


def trace_bsgs(p, a, b, P, bound):
    """Find t in [-bound, bound] with [p+1-t]P = O, via [p+1+bound]P baby-step giant-step."""
    two_b = 2 * bound
    m = math.isqrt(two_b) + 1
    if m * m < two_b + 1:
        m += 1
    baby = {}
    cur = None
    for j in range(m):
        baby.setdefault(cur, j)
        cur = ec_add(cur, P, p, a)
    R = ec_add(ec_mul(p + 1, P, p, a), ec_mul(bound, P, p, a), p, a)
    step = ec_neg(ec_mul(m, P, p, a), p)
    for i in range((two_b + m - 1) // m + 1):
        if R in baby:
            n = i * m + baby[R]
            if 0 <= n <= two_b:
                t = n - bound
                N = p + 1 - t
                if N > 0 and ec_mul(N, P, p, a) is None:
                    return t, N
        R = ec_add(R, step, p, a)
    return None


def certify_prime_order_curve(p, a, b):
    if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
        return None
    P = find_point(p, a, b)
    if P is None or P[1] == 0:
        return None
    bound = 2 * math.isqrt(p) + 2
    res = trace_bsgs(p, a, b, P, bound)
    if res is None:
        return None
    t, N = res
    # P has prime order N; Hasse width 4*sqrt(p) < N leaves only #E = N.
    if N <= 4 * math.isqrt(p) or N == p or not is_prime_small(N):
        return None
    if abs(p + 1 - N) > bound or ec_mul(N, P, p, a) is not None:
        return None
    assert on_curve(P, p, a, b)
    return P, N, t


def generate_curves(seed="96328", count=20):
    lo, hi = 1 << 19, 1 << 20
    offset = int.from_bytes(sha256(seed.encode()).digest()[:2], "big") % 1000
    p = next_prime(lo + offset)
    primes = []
    while len(primes) < count:
        if p < hi:
            primes.append(p)
        p = next_prime(p + 1)
    curves = []
    for p in primes:
        a = 1
        for b in range(1, 1000):
            cert = certify_prime_order_curve(p, a, b)
            if cert is not None:
                P, r, t = cert
                curves.append({"p": p, "a": a, "b": b, "r": r, "trace": t,
                               "point_x": P[0], "point_y": P[1]})
                break
        else:
            raise RuntimeError("no prime-order curve for p=%d" % p)
    return curves, seed


def main():
    out = {"ok": True, "task": "T-7328"}
    limit = 10000
    large = []
    for name, p, r in (SECP256K1, P256):
        first_hit, x_limit = scan_powers(p, r, limit)
        assert first_hit is None and x_limit != 1 and pow(p, limit, r) == x_limit
        assert p % r != 0
        large.append({"name": name, "k_limit": limit, "first_hit": None,
                      "none_in_1_to_limit": True, "k_lower_bound": limit + 1,
                      "p_pow_limit_mod_r_not_1": True, "p_mod_r_nonzero": True})
    out["large_curves"] = large

    pairing = []
    for name, p, r in (BN254, BLS12381):
        assert p % r != 0
        hits = [k for k in range(1, 25) if pow(p, k, r) == 1]
        assert hits and hits[0] == 12 and pow(p, 12, r) == 1
        assert all(pow(p, k, r) != 1 for k in range(1, 12))
        assert (r - 1) % 12 == 0 and is_probable_prime(r) and is_probable_prime(p)
        pairing.append({"name": name, "exact_k": 12, "p_pow_12_mod_r_is_1": True,
                        "no_hit_below_12": True, "k_divides_r_minus_1": True})
    out["pairing_curves"] = pairing

    curves, seed = generate_curves()
    rows = []
    primitive = 0
    for c in curves:
        p, r, a, b = c["p"], c["r"], c["a"], c["b"]
        assert (1 << 19) <= p < (1 << 20) and is_prime_small(p) and is_prime_small(r)
        assert r != p and (4 * a ** 3 + 27 * b ** 2) % p != 0
        fac = factor_small(r - 1)
        prod = 1
        for q, e in fac:
            prod *= q ** e
        assert prod == r - 1
        order = multiplicative_order_mod(p, r, fac)
        assert pow(p, order, r) == 1 and (r - 1) % order == 0
        for q, _e in factor_small(order):
            assert pow(p, order // q, r) != 1
        if order == r - 1:
            primitive += 1
        rows.append({"p": p, "a": a, "b": b, "r": r, "trace": c["trace"],
                     "ord_r_p": order, "r_minus_1": r - 1,
                     "index": (r - 1) // order,
                     "ord_factors": [[q, e] for q, e in factor_small(order)],
                     "ord_gt_10000": order > 10000})
    orders = [row["ord_r_p"] for row in rows]
    out["generated"] = {
        "seed": seed, "bits": 20, "curve_count": len(rows),
        "prime_order_certified": len(rows), "exact_order_certified": len(rows),
        "primitive_root_count": primitive, "min_ord": min(orders),
        "max_ord": max(orders), "all_orders_gt_10000": all(o > 10000 for o in orders),
        "curves": rows,
    }
    out["summary"] = {
        "secp256k1_no_k_le_10000": True, "p256_no_k_le_10000": True,
        "bn254_exact_k": 12, "bls12381_exact_k": 12,
        "generated_curves": len(rows), "exact_orders": len(rows),
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
