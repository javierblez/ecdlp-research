#!/usr/bin/env python3
"""Deterministic pure-Python verification for T-10578 (R1110 Step 3).

Subtasks implemented:
1. Three synthetic prime-order curves over F_p with a prime-order subgroup <P> of order r:
   E_1/F_1009: y^2 = x^3 + x + 1 (r = 47)
   E_2/F_4001: y^2 = x^3 + 2x + 3 (r = 17)
   E_3/F_10007: y^2 = x^3 + 3x + 5 (r = 5)
2. Exact l-bit scalar recovery via the simulated LSB-oracle halving loop (20 deterministic
   instances per curve).
3. Random-self-reducibility blinding Q' = Q + [u]P recovery (20 deterministic instances per
   curve).
4. Largest prime factor q of 50 deterministic auxiliary curves E_aux/F_r (r = 47, 17, 5).

All computations are exact integer arithmetic over F_p (affine elliptic-curve group law).
Standard library only.
"""

import json
import random

INF = None

# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (affine coordinates)
# ---------------------------------------------------------------------------

def inv_mod(x, p):
    return pow(x, p - 2, p)


def ec_add(P, Q, p, a):
    if P is INF:
        return Q
    if Q is INF:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return INF
    if P == Q:
        lam = (3 * x1 * x1 + a) * inv_mod((2 * y1) % p, p) % p
    else:
        lam = ((y2 - y1) * inv_mod((x2 - x1) % p, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is INF:
        return INF
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    if k == 0 or P is INF:
        return INF
    R = INF
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Curve order, factoring, primality
# ---------------------------------------------------------------------------

def point_count(p, a, b):
    """#E(F_p) via the Legendre symbol sum."""
    N = p + 1
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            continue
        ls = pow(v, (p - 1) // 2, p)
        N += 1 if ls == 1 else -1
    return N


def divisors(n):
    ds = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            if i != n // i:
                ds.append(n // i)
        i += 1
    return sorted(ds)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def sqrt_mod(rhs, p):
    for y in range(p):
        if (y * y) % p == rhs:
            return y
    return None


def factorize(n):
    fs = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.append(d)
            n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs


# ---------------------------------------------------------------------------
# Curve setup: find a point P of prime order r on each specified curve
# ---------------------------------------------------------------------------

def find_prime_order_generator(p, a, b):
    N = point_count(p, a, b)
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        P = (x, y)
        order = None
        for d in divisors(N):
            if ec_mul(d, P, p, a) == INF:
                order = d
                break
        if order is not None and is_prime(order):
            return P, order
    raise RuntimeError("no prime-order point found")


# ---------------------------------------------------------------------------
# Simulated LSB oracle and the halving loop
# ---------------------------------------------------------------------------

def dlog(P, X, r, p, a):
    """Exact discrete log of X in <P> (r is tiny)."""
    for k in range(r):
        if ec_mul(k, P, p, a) == X:
            return k
    raise RuntimeError("dlog not found")


def make_lsb_oracle(P, r, p, a):
    """Simulated ideal LSB oracle: returns the least significant bit of the
    discrete log of the input point relative to P."""
    def oracle(X):
        k = dlog(P, X, r, p, a)
        return k & 1
    return oracle


def lsb_halving_recovery(P, r, Q, l, oracle, p, a):
    """Simulated LSB-oracle halving loop.

    At step i the current point cur lies in <P>; the oracle reveals the i-th
    bit of the discrete log of the original target, and the point is halved
    via cur <- (cur - bit*P) * inv2.
    Returns (recovered scalar, number of oracle queries).
    """
    inv2 = (r + 1) // 2  # inverse of 2 modulo the odd prime r
    cur = Q
    n = 0
    queries = 0
    for i in range(l):
        b = oracle(cur)
        queries += 1
        if b:
            n += 1 << i
            cur = ec_add(cur, ec_neg(P, p), p, a)
        # Halving: multiply by inv2 (mod r) in the group.
        cur = ec_mul(inv2, cur, p, a)
    return n, queries


# ---------------------------------------------------------------------------
# Auxiliary census: largest prime factor q of random curves over F_r
# ---------------------------------------------------------------------------

def aux_largest_prime_factor(r, A, B):
    N = point_count(r, A, B)
    fs = factorize(N)
    if not fs:
        return 1
    return max(fs)


def aux_census(r, seed_base):
    """50 deterministic auxiliary curves E_aux/F_r; return list of largest
    prime factors q."""
    rng = random.Random(seed_base)
    qs = []
    for s in range(50):
        while True:
            A = rng.randrange(r)
            B = rng.randrange(r)
            if (4 * A * A * A + 27 * B * B) % r != 0:
                break
        qs.append(aux_largest_prime_factor(r, A, B))
    return qs


# ---------------------------------------------------------------------------
# Main driver
# ---------------------------------------------------------------------------

def main():
    curves = [(1009, 1, 1), (4001, 2, 3), (10007, 3, 5)]
    lsb_total = 0
    rsr_total = 0
    lsb_fail = 0
    rsr_fail = 0
    curve_info = []

    for ci, (p, a, b) in enumerate(curves):
        P, r = find_prime_order_generator(p, a, b)
        l = (r - 1).bit_length()
        oracle = make_lsb_oracle(P, r, p, a)
        rng = random.Random(1000 + ci)

        # (a) exact l-bit scalar recovery via the simulated LSB-oracle halving loop
        lsb_pass = 0
        for i in range(20):
            n = rng.randrange(r)
            Q = ec_mul(n, P, p, a)
            rec, queries = lsb_halving_recovery(P, r, Q, l, oracle, p, a)
            ok = (rec == n) and (ec_mul(rec, P, p, a) == Q) and (queries == l)
            if ok:
                lsb_pass += 1
            else:
                lsb_fail += 1
        lsb_total += lsb_pass

        # (b) random-self-reducibility blinding Q' = Q + [u]P recovery
        rsr_pass = 0
        for i in range(20):
            n = rng.randrange(r)
            u = rng.randrange(r)
            Q = ec_mul(n, P, p, a)
            Qp = ec_add(Q, ec_mul(u, P, p, a), p, a)
            n_true = (n + u) % r
            rec, queries = lsb_halving_recovery(P, r, Qp, l, oracle, p, a)
            ok = (rec == n_true) and (ec_mul(rec, P, p, a) == Qp) and (queries == l)
            if ok:
                rsr_pass += 1
            else:
                rsr_fail += 1
        rsr_total += rsr_pass

        # (c) auxiliary census over F_r
        qs = aux_census(r, 5000 + ci)
        smooth = sum(1 for q in qs if q * q < r)
        curve_info.append({
            "curve": "E_%d/F_%d" % (ci + 1, p),
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "P": [P[0], P[1]],
            "l": l,
            "lsb_instances": 20,
            "lsb_passed": lsb_pass,
            "rsr_instances": 20,
            "rsr_passed": rsr_pass,
            "aux_seeds": 50,
            "aux_smooth": smooth,
            "aux_q_values": qs,
        })

    ok = (lsb_total == 60) and (rsr_total == 60) and (lsb_fail == 0) and (rsr_fail == 0)
    result = {"ok": bool(ok)}
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
