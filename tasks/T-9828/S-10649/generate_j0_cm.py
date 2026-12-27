#!/usr/bin/env python3
"""
T-9828: generate 5 prime-order j=0 CM curves per k in {24,28,32} with
pseudo-Mersenne primes p = 2^k - c, c > 0, c = 0 mod 3 (so p = 1 mod 3).

Method
------
For j = 0 curves E_b : y^2 = x^3 + b over F_p with p = 1 mod 3, the Frobenius
trace t satisfies the Cornacchia/Eisenstein condition p = A^2 + 3B^2, and the
six sextic-twist traces are
    +-2A,  +(A+3B), -(A+3B), +(A-3B), -(A-3B),
so the only possible group orders are r_t = p + 1 - t for those six t.
The three t congruent to 1 mod 3 give r_t = 1 mod 3; the other three are
divisible by 3 and are composite for p > 3.

A prime candidate r is the true order iff r | #E.  We certify this by finding a
non-identity point P with [r]P = O.  Since r is prime, [r]P = O with P != O
implies r | #E.  Combined with the Hasse gap (|#E - r| <= 4 sqrt(p) < r for
p > 36), r | #E forces #E = r.  Thus no full SEA point count is needed: the
order-r point certificate plus Hasse is a complete proof that #E = r.

Output: instances.json with 15 records (5 per k), each containing
(k, c, p, r, beta, b, t, A, B, s, n, P, Q, beta_p, beta_r).
"""
import json
import random
import sys
from math import isqrt

SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 2^64 (first 12 primes as bases)."""
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in SMALL_PRIMES:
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


def inv(a: int, m: int) -> int:
    return pow(a, -1, m)


def tonelli_shanks(n: int, p: int):
    """Square root of n mod odd prime p, or None."""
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def cornacchia_3(p: int):
    """Return (A, B) with p = A^2 + 3 B^2, or None."""
    r = tonelli_shanks((p - 3) % p, p)  # sqrt(-3) mod p
    if r is None:
        return None
    for rr in ({r, p - r}):
        a, b = p, rr
        limit = isqrt(p)
        while b > limit:
            a, b = b, a % b
        if (p - b * b) % 3 == 0:
            b2 = (p - b * b) // 3
            B = isqrt(b2)
            if B * B == b2 and b * b + 3 * B * B == p:
                return (b, B)
    return None


def sqrt_mod(n: int, p: int):
    return tonelli_shanks(n, p)


def is_qr(a: int, p: int) -> bool:
    a %= p
    return a == 0 or pow(a, (p - 1) // 2, p) == 1


def point_on_curve(b: int, x: int, y: int, p: int):
    return (y * y - x * x * x - b) % p == 0


def random_point(rng, b: int, p: int):
    """Random non-infinity affine point on E_b over F_p."""
    while True:
        x = rng.randrange(p)
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            return (x, 0)
        if is_qr(rhs, p):
            y = sqrt_mod(rhs, p)
            if y is not None:
                return (x, y)


def point_add(P, Q, b: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        # doubling
        if y1 == 0:
            return None
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_mul(k: int, P, b: int, p: int):
    if P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = point_add(R, Q, b, p)
        Q = point_add(Q, Q, b, p)
        k >>= 1
    return R


def six_traces(A: int, B: int):
    return [2 * A, -2 * A, A + 3 * B, -(A + 3 * B), A - 3 * B, -(A - 3 * B)]


def generate_for_k(k: int, n_instances: int, seed: int, max_b: int = 5000):
    rng = random.Random(seed * 1000003 + k)
    out = []
    c = 3  # k even => 2^k = 1 mod 3, so c must be 0 mod 3
    attempts = 0
    while len(out) < n_instances and c < (1 << k) - 100:
        attempts += 1
        p = (1 << k) - c
        if p < 7 or p % 3 != 1:
            c += 3
            continue
        if not is_prime(p):
            c += 3
            continue
        ab = cornacchia_3(p)
        if ab is None:
            c += 3
            continue
        A, B = ab
        traces = six_traces(A, B)
        candidates = []
        for t in traces:
            r = p + 1 - t
            if r > 3 and is_prime(r) and r % 3 == 1:
                candidates.append((t, r))
        if not candidates:
            c += 3
            continue
        found = None
        for b in range(1, max_b + 1):
            if (4 * b * b * b) % p == 0:
                continue
            # two independent random non-identity points
            P1 = random_point(rng, b, p)
            P2 = random_point(rng, b, p)
            if P1 is None or P2 is None:
                continue
            for t, r in candidates:
                if point_mul(r, P1, b, p) is None and point_mul(r, P2, b, p) is None:
                    # both killed by r => r | #E; Hasse gap forces #E = r
                    # (verify explicitly with a third point as well)
                    P3 = random_point(rng, b, p)
                    if point_mul(r, P3, b, p) is None:
                        found = (b, r, t, P1, P2, P3)
                        break
            if found:
                break
        if found is None:
            c += 3
            continue
        b, r, t, P1, P2, P3 = found
        # CM cube root of unity in F_p
        s = sqrt_mod((p - 3) % p, p)
        beta_p = ((-1 + s) * inv(2, p)) % p
        if (beta_p * beta_p + beta_p + 1) % p != 0:
            beta_p = ((-1 - s) * inv(2, p)) % p
        assert (beta_p * beta_p + beta_p + 1) % p == 0
        # eigenvalue beta_r in F_r with phi(P) = [beta_r] P
        # phi(P) = (beta_p * xP, yP)
        phiP = ((beta_p * P1[0]) % p, P1[1])
        # roots of x^2+x+1 mod r
        sr = sqrt_mod((r - 3) % r, r)
        lam1 = ((-1 + sr) * inv(2, r)) % r
        lam2 = ((-1 - sr) * inv(2, r)) % r
        beta_r = None
        for lam in (lam1, lam2):
            if point_mul(lam, P1, b, p) == phiP:
                beta_r = lam
                break
        assert beta_r is not None
        # n and Q
        n = rng.randrange(2, r)
        Q = point_mul(n, P1, b, p)
        assert Q is not None and point_mul(n, P1, b, p) == Q
        # Cornacchia consistency: 4p = t^2 + 3 s^2
        s2 = (4 * p - t * t) // 3
        assert (4 * p - t * t) % 3 == 0
        s = isqrt(s2)
        assert s * s == s2
        rec = {
            "k": k,
            "c": c,
            "p": p,
            "r": r,
            "beta": beta_r,          # eigenvalue in F_r: phi(P) = [beta] P
            "beta_r": beta_r,
            "beta_p": beta_p,        # CM cube root in F_p: phi(x,y) = (beta_p x, y)
            "b": b,
            "t": t,                  # Frobenius trace p+1-r
            "A": A,
            "B": B,
            "s": s,                  # 4p = t^2 + 3 s^2
            "n": n,
            "P": {"x": P1[0], "y": P1[1]},
            "Q": {"x": Q[0], "y": Q[1]},
        }
        out.append(rec)
        c += 3
    if len(out) < n_instances:
        raise RuntimeError(f"only found {len(out)} instances for k={k}")
    return out


def main():
    ks = [24, 28, 32]
    all_recs = []
    for k in ks:
        recs = generate_for_k(k, 5, seed=9828)
        all_recs.extend(recs)
        print(f"k={k}: " + ", ".join(
            f"c={x['c']} p={x['p']} r={x['r']} b={x['b']}" for x in recs), file=sys.stderr)
    with open("instances.json", "w") as f:
        json.dump({"task": "T-9828", "instances": all_recs}, f, indent=1)
    print(f"wrote instances.json with {len(all_recs)} records", file=sys.stderr)


if __name__ == "__main__":
    main()