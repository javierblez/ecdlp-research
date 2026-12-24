#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for ECDLP.R983.H2."""
import json
import math


class RNG:
    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.s

    def randrange(self, a, b=None):
        if b is None:
            return self.next() % a
        return a + self.next() % (b - a)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def curve_order(p, a, b):
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    return p + 1 + s


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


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
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    base = P
    while k > 0:
        if k & 1:
            R = ec_add(R, base, p, a)
        k >>= 1
        if k:
            base = ec_add(base, base, p, a)
    return R


def find_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                return (x, y)
    return None


def prime_factors(n):
    fs = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.append(d)
            n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return sorted(set(fs))


def divisors(n):
    return [m for m in range(1, n + 1) if n % m == 0]


def crt_pair(a, m, b, n):
    # solve x = a mod m, x = b mod n with gcd(m,n)=1
    inv = pow(m, -1, n)
    t = ((b - a) * inv) % n
    return a + m * t


def main():
    violations = 0
    cofactor_checks = 0
    projection_checks = 0
    curves_certified = 0
    crt_reconstruction_checks = 0
    crt_enumeration_uniqueness_checks = 0
    crt_propagation_checks = 0
    prime_order_checks = 0
    composite_cases = [
        (101, 0, 1, 102, (28, 6)),
        (101, 1, 1, 105, (6, 18)),
        (103, 1, 1, 87, (0, 1)),
    ]
    prime_cases = [
        (103, 2, 2, 103),
        (127, 0, 3, 127),
    ]
    rng = RNG(0x77640001)
    for p, a, b, expected_N, P in composite_cases:
        N = curve_order(p, a, b)
        disc = ((4 * a * a * a + 27 * b * b) % p) != 0
        P_on = P is not None and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        order_ok = (
            ec_mul(N, P, p, a) is None
            and all(ec_mul(N // q, P, p, a) is not None for q in prime_factors(N))
            and len(set(prime_factors(N))) > 0
        )
        if P is None or N != expected_N or not disc or not is_prime(p) or not P_on or not order_ok:
            violations += 1
            continue
        curves_certified += 1
        for m in divisors(N):
            if m == 0:
                continue
            S = ec_mul(N // m, P, p, a)
            cofactor_checks += 1
            if ec_mul(m, S, p, a) is not None:
                violations += 1
            for q in prime_factors(m):
                if ec_mul(m // q, S, p, a) is None:
                    violations += 1
            for k in [0, 1, 2, 3, 7, N // m, N - 1, rng.randrange(N + 1)]:
                Q = ec_mul(k, P, p, a)
                lhs = ec_mul(N // m, Q, p, a)
                rhs = ec_mul(k % m, S, p, a)
                projection_checks += 1
                if lhs != rhs:
                    violations += 1
    for p, a, b, expected_N in prime_cases:
        N = curve_order(p, a, b)
        disc = ((4 * a * a * a + 27 * b * b) % p) != 0
        P = find_point(p, a, b)
        if P is None or N != expected_N or not disc or not is_prime(p) or not is_prime(N):
            violations += 1
            continue
        curves_certified += 1
        # Prime-order degeneration: only divisors are 1 and N.
        for d in range(1, N + 1):
            if N % d == 0:
                prime_order_checks += 1
                if d != 1 and d != N:
                    violations += 1
        # No nontrivial product decomposition N = a*b with a,b>1.
        for x in range(2, N):
            if N % x == 0:
                prime_order_checks += 1
                violations += 1
        if ec_mul(N, P, p, a) is not None:
            violations += 1

    # CRT families: pairwise coprime moduli.
    families = [
        [3, 4, 5],
        [5, 7, 8],
        [7, 9, 5],
        [3, 11, 13],
        [8, 9, 25, 49],
        [11, 13, 17, 19],
        [16, 27, 25, 49, 121],
    ]
    for mods in families:
        ok_coprime = all(
            math.gcd(mods[i], mods[j]) == 1
            for i in range(len(mods))
            for j in range(i + 1, len(mods))
        )
        if not ok_coprime:
            violations += 1
        residues = [rng.randrange(m) for m in mods]
        # exact incremental CRT reconstruction
        x = residues[0] % mods[0]
        M = mods[0]
        for r_i, m_i in zip(residues[1:], mods[1:]):
            x = crt_pair(x, M, r_i % m_i, m_i) % (M * m_i)
            M *= m_i
        crt_reconstruction_checks += 1
        if any((x - r_i) % m_i != 0 for r_i, m_i in zip(residues, mods)):
            violations += 1
        # pair-product / uniqueness propagation
        for _ in range(5):
            delta = rng.randrange(1, 1000)
            b_alt = x + delta * M
            crt_propagation_checks += 1
            if any((b_alt - r_i) % m_i != 0 for r_i, m_i in zip(residues, mods)):
                violations += 1
            if b_alt % M != x:
                violations += 1
        # exhaustive uniqueness in [0, M) for small moduli product
        if M <= 1000:
            sols = [
                z for z in range(M)
                if all(z % m_i == r_i % m_i for r_i, m_i in zip(residues, mods))
            ]
            crt_enumeration_uniqueness_checks += 1
            if sols != [x]:
                violations += 1
        # congruence propagation test: a=b mod each m_i => mod M
        q = rng.randrange(1, 500)
        a1 = q
        b1 = q + M * rng.randrange(1, 20)
        crt_propagation_checks += 1
        if any((b1 - a1) % m_i != 0 for m_i in mods):
            violations += 1
        if (b1 - a1) % M != 0:
            violations += 1
    out = {
        "ok": violations == 0 and curves_certified == len(composite_cases) + len(prime_cases),
        "violations": violations,
        "curves_certified": curves_certified,
        "cofactor_checks": cofactor_checks,
        "projection_checks": projection_checks,
        "crt_reconstruction_checks": crt_reconstruction_checks,
        "crt_enumeration_uniqueness_checks": crt_enumeration_uniqueness_checks,
        "crt_propagation_checks": crt_propagation_checks,
        "prime_order_checks": prime_order_checks,
        "prime_order_degeneration_barrier": True,
        "no_o_sqrt_r_prime_order_claim": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
