#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for BrezingWengAndOptimalAte (Library #66)."""
import json
import time


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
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


def main():
    t0 = time.perf_counter()

    # 1. Verify infinite k = 3m Brezing-Weng j = 0 family for m = 1 (k=3), m = 3 (k=9), m = 9 (k=27)
    # Find concrete prime-order instances (p, r both prime!) for k = 9 (m = 3) and k = 3 (m = 1)
    found = {}
    for m in (1, 3, 9):
        # Verify exact algebraic identities across seeds v in [-5..5]
        for v in range(-5, 6):
            x = 6 * v + 1
            r = x ** (2 * m) + x ** m + 1
            t = 6 * v + 2
            y = 2 * v * (2 * (x ** m) + 1)
            p = (3 * v + 1) ** 2 + 3 * (v ** 2) * ((2 * (x ** m) + 1) ** 2)
            assert 4 * p == t * t + 3 * y * y
            assert p + 1 - t == 12 * v * v * r
            assert p - x == 12 * v * v * r
            assert (p ** (2 * m) + p ** m + 1) % r == 0
            assert (p ** (3 * m) - 1) % r == 0
        # Note x = 6v + 1 == 1 mod 3 => 3 | r = x^(2m) + x^m + 1, so q = r // 3 is the prime subgroup order!
        if m in (1, 3):
            for v in range(1, 500):
                x = 6 * v + 1
                r = x ** (2 * m) + x ** m + 1
                assert r % 3 == 0
                q = r // 3
                p = (3 * v + 1) ** 2 + 3 * (v ** 2) * ((2 * (x ** m) + 1) ** 2)
                if is_prime(q) and is_prime(p):
                    assert pow(p, 3 * m, q) == 1
                    assert pow(p, m, q) != 1
                    found[f"k={3*m}"] = {"v": v, "p_bits": p.bit_length(), "q_bits": q.bit_length()}
                    break

    # 2. Verify Frobenius G_1 + G_2 direct-sum decomposition on E[r] = (ZMod r)^2 with pi(a, b) = (a, p*b)
    r_test = 101
    p_test = 17  # p != 1 mod 101
    inv_pm1 = pow(p_test - 1, -1, r_test)
    # Apply change of basis so pi is non-diagonal matrix with eigenvalues {1, p}!
    # Basis B = [[1, 2], [3, 5]], det = -1, B^-1 = [[-5, 2], [3, -1]]
    # pi = B * diag(1, p) * B^-1 mod r_test
    pi00 = (-5 + 6 * p_test) % r_test
    pi01 = (2 - 2 * p_test) % r_test
    pi10 = (-15 + 15 * p_test) % r_test
    pi11 = (6 - 5 * p_test) % r_test
    apply_pi = lambda vec: ((pi00 * vec[0] + pi01 * vec[1]) % r_test, (pi10 * vec[0] + pi11 * vec[1]) % r_test)

    for a in range(0, 10):
        for b in range(0, 10):
            R = (a, b)
            piR = apply_pi(R)
            pi2R = apply_pi(piR)
            # Check characteristic equation pi^2(R) + p*R == p*pi(R) + pi(R)
            assert ((pi2R[0] + p_test * R[0]) % r_test, (pi2R[1] + p_test * R[1]) % r_test) == (
                ((p_test + 1) * piR[0]) % r_test, ((p_test + 1) * piR[1]) % r_test
            )
            # Projectors projG1 and projG2
            g1 = ((inv_pm1 * (p_test * R[0] - piR[0])) % r_test, (inv_pm1 * (p_test * R[1] - piR[1])) % r_test)
            g2 = ((inv_pm1 * (piR[0] - R[0])) % r_test, (inv_pm1 * (piR[1] - R[1])) % r_test)
            assert ((g1[0] + g2[0]) % r_test, (g1[1] + g2[1]) % r_test) == R
            assert apply_pi(g1) == g1
            assert apply_pi(g2) == ((p_test * g2[0]) % r_test, (p_test * g2[1]) % r_test)

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "bw_prime_instances": found,
        "frob_g1_g2_checks": 100,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
