#!/usr/bin/env python3
"""Pure-stdlib verifier for T-6707 (Anomalous-Smart-Lift.3).

Checks:
  * the non-anomalous Smart barrier equivalence on secp256k1;
  * 50 distinct prime-order elliptic curves over prime fields: exact point
    count N, trace t = p + 1 - N, p does not divide t - 1, p does not divide
    N, and the divisibility equivalence holds;
  * anomalous controls where p | t - 1 and p | N, confirming both sides flip
    together.
"""
from __future__ import annotations

import json
import time

SECP_P = 115792089237316195423570985008687907853269984665640564039457584007908834671663
SECP_N = 115792089237316195423570985008687907852837564279074904382605163141518161494337


def is_prime(n: int) -> bool:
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


def is_probable_prime_256(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small + [41, 43, 47, 53, 59, 61]:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def count_points(p: int, a: int, b: int, square_count: list[int]) -> int:
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += square_count[rhs]
    return total


def find_prime_order_curves(count: int = 50):
    curves = []
    p = 5
    while len(curves) < count:
        if is_prime(p):
            square_count = [0] * p
            for y in range(p):
                square_count[(y * y) % p] += 1
            found_for_p = False
            for a in range(1, p):
                for b in range(1, p):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    N = count_points(p, a, b, square_count)
                    if N != p and is_prime(N):
                        curves.append((p, a, b, N))
                        found_for_p = True
                        break
                if found_for_p:
                    break
        p += 2
    return curves


def main() -> None:
    t0 = time.time()

    # secp256k1 explicit trace and barrier.
    assert SECP_P == 2 ** 256 - 2 ** 32 - 977
    assert is_probable_prime_256(SECP_P) and is_probable_prime_256(SECP_N)
    t_secp = SECP_P + 1 - SECP_N
    assert SECP_P + 1 - t_secp == SECP_N
    assert (t_secp - 1) % SECP_P != 0
    assert SECP_N % SECP_P != 0
    assert ((t_secp - 1) % SECP_P == 0) == (SECP_N % SECP_P == 0)

    # 50 distinct prime-order curves over prime fields.
    curves = find_prime_order_curves(50)
    assert len(curves) == 50 and len(set(curves)) == 50
    for p, a, b, N in curves:
        assert is_prime(p) and (4 * a ** 3 + 27 * b ** 2) % p != 0
        assert is_prime(N) and N != p
        t = p + 1 - N
        assert p + 1 - t == N
        assert (t - 1) % p != 0
        assert N % p != 0
        assert ((t - 1) % p == 0) == (N % p == 0)

    # Explicit anomalous controls: both divisibilities hold together.
    anomalous_controls = [(5, 3, 2), (7, 0, 5)]
    for p, a, b in anomalous_controls:
        pts = count_points_with_bruteforce(p, a, b)
        N = 1 + pts
        assert N == p
        t = p + 1 - N
        assert (t - 1) % p == 0 and N % p == 0
        assert ((t - 1) % p == 0) == (N % p == 0)

    assert time.time() - t0 < 30.0
    print(json.dumps({
        "ok": True,
        "prime_curves": len(curves),
        "secp256k1_checked": True,
        "anomalous_controls": len(anomalous_controls),
    }, sort_keys=True))


def count_points_with_bruteforce(p: int, a: int, b: int) -> int:
    count = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                count += 1
    return count


if __name__ == "__main__":
    main()
