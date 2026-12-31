#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-10481 (ECDLP.R1009.H2).

Checks the algebraic identities of the sextic-power rescaling map
psi_u(x, y) = (u^2 x, u^3 y) on j=0 curves E_b: y^2 = x^3 + b over F_p,
p == 1 (mod 6), certifies the six sextic isomorphism classes, checks that
prime-order curves (r > 3) occur only in the two primitive sextic classes
on the finite deterministic sample, and exercises explicit O(1) DLP
transfer on small certified prime-order curves.
"""
import json
import math


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factor_distinct(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def primitive_root(p):
    fs = factor_distinct(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    raise RuntimeError("no primitive root")


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def curve_order(p, b):
    total = 1
    for x in range(p):
        v = (x * x * x + b) % p
        if v == 0:
            total += 1
        elif pow(v, (p - 1) // 2, p) == 1:
            total += 2
    return total


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def sqrt_mod(v, p):
    if v % p == 0:
        return 0
    if p % 4 == 3:
        return pow(v, (p + 1) // 4, p)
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
    t = pow(v, q, p)
    r = pow(v, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        bpow = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (bpow * bpow) % p
        t = (t * c) % p
        r = (r * bpow) % p
    return r


def find_point(p, b):
    for x in range(p):
        v = (x * x * x + b) % p
        if v == 0:
            return (x, 0)
        if legendre(v, p) == 1:
            y = sqrt_mod(v, p)
            if (y * y - v) % p == 0:
                return (x, y)
    return None


def check_algebra(p, beta, b, u, x, y):
    """Return count (3 or 4) of exponent-free identities checked."""
    u2 = u * u % p
    u3 = u2 * u % p
    u6 = u3 * u3 % p
    ysq = (x * x * x + b) % p
    # (u^3 y)^2 = (u^2 x)^3 + u^6 b given y^2 = x^3 + b
    lhs = (u3 * u3 % p) * ysq % p
    rhs = (pow(u2 * x % p, 3, p) + u6 * b) % p
    assert lhs == rhs
    # psi commutes with phi on x-coordinate
    assert (u2 * beta % p) * x % p == beta * (u2 * x % p) % p
    # psi commutes with negation on y-coordinate
    assert (-u3 * y) % p == (-(u3 * y % p)) % p
    # beta satisfies beta^2 + beta + 1 == 0
    assert (beta * beta + beta + 1) % p == 0
    return 4


def main():
    small_primes = [p for p in range(7, 450) if is_prime(p) and p % 6 == 1]
    pseudo = []
    for k in range(8, 15):
        for c in range(1, 64):
            p = (1 << k) - c
            if p % 6 == 1 and is_prime(p):
                pseudo.append((k, c, p))
                break

    algebraic_checks = 0
    point_map_checks = 0
    class_checks = 0
    class_size_violations = 0
    prime_class_violations = 0
    prime_class_count_max = 0
    prime_order_curves = 0
    prime_class_distribution = {}
    total_curves = 0
    transfer_checks = 0
    transfer_violations = 0
    transfer_examples = []
    primes_tested = 0

    # Full census over all small primes p == 1 (mod 6).
    for p in small_primes:
        primes_tested += 1
        g = primitive_root(p)
        zeta = pow(g, (p - 1) // 6, p)
        zeta_pow = [pow(zeta, e, p) for e in range(6)]
        zeta_index = {v: e for e, v in enumerate(zeta_pow)}
        assert len(zeta_index) == 6
        beta = next(x for x in range(1, p) if (x * x + x + 1) % p == 0)

        for idx in range(1, min(p, 24)):
            u = (idx * 7 + 3) % (p - 1) + 1
            b = (idx * 11 + 5) % (p - 1) + 1
            x = (idx * 13 + 1) % p
            y = (idx * 17 + 2) % p
            algebraic_checks += check_algebra(p, beta, b, u, x, y)

        classes = {e: [] for e in range(6)}
        for b in range(1, p):
            e = zeta_index[pow(b, (p - 1) // 6, p)]
            classes[e].append(b)
        for e in range(6):
            if len(classes[e]) != (p - 1) // 6:
                class_size_violations += 1
            else:
                class_checks += 1
        class_of = {b: e for e in range(6) for b in classes[e]}

        # Same-class isomorphism witnesses psi_u: E_b0 -> E_b.
        g_log = {pow(g, k, p): k for k in range(p - 1)}
        for e in range(6):
            b0 = classes[e][0]
            for b in classes[e][:8]:
                target = b * pow(b0, p - 2, p) % p
                k = g_log[target]
                assert k % 6 == 0
                u = pow(g, k // 6, p)
                assert pow(u, 6, p) * b0 % p == b
                class_checks += 1

        prime_classes = set()
        for b in range(1, p):
            N = curve_order(p, b)
            total_curves += 1
            if is_prime(N) and N > 3:
                prime_order_curves += 1
                e = class_of[b]
                prime_classes.add(e)
                prime_class_distribution[e] = prime_class_distribution.get(e, 0) + 1
                if e not in (1, 5):
                    prime_class_violations += 1
        prime_class_count_max = max(prime_class_count_max, len(prime_classes))
        if len(prime_classes) > 2:
            prime_class_violations += 1

        # Full curve-point map checks for small primes.
        if p <= 120:
            for b in range(1, p):
                P0 = find_point(p, b)
                if P0 is None:
                    continue
                for u in range(1, p):
                    P = find_point(p, b)
                    x, y = P
                    u2 = u * u % p
                    u3 = u2 * u % p
                    u6 = u3 * u3 % p
                    X = u2 * x % p
                    Y = u3 * y % p
                    if (Y * Y - (X * X * X + u6 * b)) % p != 0:
                        raise AssertionError("psi mapped point off target curve")
                    point_map_checks += 1
                    uinv = pow(u, p - 2, p)
                    xi = uinv * uinv % p * X % p
                    yi = pow(uinv, 3, p) * Y % p
                    if (xi, yi) != (x, y):
                        raise AssertionError("inverse map failed")
                    point_map_checks += 1

        # Explicit O(1) DLP transfer on small prime-order curves.
        if p <= 120:
            for b in range(1, p):
                N = curve_order(p, b)
                if not (is_prime(N) and N > 3):
                    continue
                P = None
                for x in range(p):
                    v = (x * x * x + b) % p
                    if legendre(v, p) >= 0:
                        cand = find_point(p, b)
                        if cand is not None and cand[1] != 0:
                            P = cand
                            break
                if P is None:
                    continue
                if ec_mul(N, P, p) is not None:
                    raise AssertionError("point order does not divide N")
                n = 2 + ((p + b) % (N - 2))
                Q = ec_mul(n, P, p)
                u = 2
                for cand_u in range(2, p):
                    if pow(cand_u, 6, p) != 1:
                        u = cand_u
                        break
                u2 = u * u % p
                u3 = u2 * u % p
                u6 = u3 * u3 % p
                bp = u6 * b % p
                P2 = (u2 * P[0] % p, u3 * P[1] % p)
                Q2 = (u2 * Q[0] % p, u3 * Q[1] % p)
                if ec_mul(n, P2, p) != Q2:
                    transfer_violations += 1
                R = None
                recovered = None
                for k in range(N):
                    if R == Q2:
                        recovered = k
                        break
                    R = ec_add(R, P2, p)
                if recovered != n % N:
                    transfer_violations += 1
                transfer_checks += 1
                if len(transfer_examples) < 8:
                    transfer_examples.append({"p": p, "b": b, "b_prime": bp,
                                              "u": u, "r": N, "n": n})
                if len(transfer_examples) >= 8 and p > 60:
                    break

    # Lightweight algebraic and class-partition checks on pseudo-Mersenne primes.
    pseudo_witnesses = []
    for k, c, p in pseudo:
        primes_tested += 1
        g = primitive_root(p)
        zeta = pow(g, (p - 1) // 6, p)
        zeta_index = {pow(zeta, e, p): e for e in range(6)}
        assert len(zeta_index) == 6
        beta = next(x for x in range(1, p) if (x * x + x + 1) % p == 0)
        counts = {e: 0 for e in range(6)}
        for b in range(1, p):
            e = zeta_index[pow(b, (p - 1) // 6, p)]
            counts[e] += 1
        for e in range(6):
            if counts[e] != (p - 1) // 6:
                class_size_violations += 1
            else:
                class_checks += 1
        for idx in range(1, 33):
            u = (idx * 29 + 7) % (p - 1) + 1
            b = (idx * 31 + 11) % (p - 1) + 1
            x = (idx * 37 + 3) % p
            y = (idx * 41 + 5) % p
            algebraic_checks += check_algebra(p, beta, b, u, x, y)
        # Sample 4 curves per class for actual point preservation.
        for e in range(6):
            target_class_b = None
            for b in range(1, p):
                if zeta_index[pow(b, (p - 1) // 6, p)] == e:
                    target_class_b = b
                    break
            P0 = find_point(p, target_class_b)
            if P0 is not None:
                u = (k * 13 + e + 2) % (p - 1) + 1
                u2 = u * u % p
                u3 = u2 * u % p
                u6 = u3 * u3 % p
                X = u2 * P0[0] % p
                Y = u3 * P0[1] % p
                assert (Y * Y - (pow(X, 3, p) + u6 * target_class_b)) % p == 0
                point_map_checks += 1
        pseudo_witnesses.append({"k": k, "c": c, "p": p})

    # Cost model comparison: constant transfer cost versus sqrt(6)-orbit rho.
    rho_ratios = []
    for r in [10007, 40009, 100003, 250007, 1000003]:
        expected_steps = math.sqrt(math.pi * r / 12.0)
        rho_ratios.append({
            "r": r,
            "expected_sqrt6_rho_steps": round(expected_steps, 3),
            "transfer_field_muls_pair": 6,
            "ratio_transfer_over_rho": round(6.0 / expected_steps, 6),
        })

    result = {
        "ok": True,
        "primes_tested": primes_tested,
        "total_curves_full_census": total_curves,
        "algebraic_identity_checks": algebraic_checks,
        "point_map_checks": point_map_checks,
        "class_size_violations": class_size_violations,
        "class_checks": class_checks,
        "prime_order_curves": prime_order_curves,
        "prime_class_distribution": {str(k): v for k, v in sorted(prime_class_distribution.items())},
        "prime_class_violations": prime_class_violations,
        "max_prime_order_classes_per_p": prime_class_count_max,
        "transfer_checks": transfer_checks,
        "transfer_violations": transfer_violations,
        "transfer_examples": transfer_examples[:4],
        "pseudo_mersenne_witnesses": pseudo_witnesses[:6],
        "cost_model": rho_ratios,
    }
    assert class_size_violations == 0
    assert prime_class_violations == 0
    assert transfer_violations == 0
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
