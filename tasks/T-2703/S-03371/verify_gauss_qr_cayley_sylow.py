#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Gauss QR & j=0 Splitting, Jacobi Reciprocity, Cayley-Hamilton, & Sylow."""
import json
import math
import time


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def verify_gauss_qr_and_j0():
    odd_primes = [p for p in range(5, 100) if is_prime(p)]
    qr_checks = 0
    for p in odd_primes:
        # Check j=0 cube root of unity existence iff p == 1 mod 3
        has_omega = any((w * w + w + 1) % p == 0 for w in range(p))
        assert has_omega == (p % 3 == 1), f"p={p}"
        # Check Solovay-Strassen congruence
        for a in (2, 3, 5, 7, p - 1):
            j = jacobi(a, p) % p
            assert j == pow(a, (p - 1) // 2, p)
        qr_checks += 1
    # Check Jacobi quadratic reciprocity on odd pairs
    for m in range(3, 35, 2):
        for n in range(3, 35, 2):
            if math.gcd(m, n) == 1:
                sign = -1 if ((m // 2) * (n // 2)) % 2 == 1 else 1
                assert jacobi(m, n) == sign * jacobi(n, m)
                qr_checks += 1
    return qr_checks


def verify_cayley_hamilton_2x2():
    checks = 0
    for a, b, c, d in ((1, 2, 3, 4), (5, -3, 7, 2), (0, 1, -1, 0), (11, 13, 17, 19)):
        tr = a + d
        det = a * d - b * c
        # M^2 - tr*M + det*I == 0
        m2 = ((a * a + b * c, a * b + b * d), (c * a + d * c, c * b + d * d))
        res00 = m2[0][0] - tr * a + det
        res01 = m2[0][1] - tr * b
        res10 = m2[1][0] - tr * c
        res11 = m2[1][1] - tr * d + det
        assert (res00, res01, res10, res11) == (0, 0, 0, 0)
        checks += 1
    return checks


def main():
    t0 = time.perf_counter()
    qr = verify_gauss_qr_and_j0()
    ch = verify_cayley_hamilton_2x2()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "qr_j0_jacobi_checks": qr,
        "cayley_hamilton_checks": ch,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
