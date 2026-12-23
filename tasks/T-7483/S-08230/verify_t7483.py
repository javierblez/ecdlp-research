#!/usr/bin/env python3
"""Pure-stdlib adversarial verifier for T-7483 (ECDLP.R359J0.H2).

Checks the two-fold pseudo-Mersenne contraction on secp256k1 and 15
deterministic pseudo-Mersenne primes p = 2^k - c with 0 < c and c^2 < 2^k.
For every tested x in [0, B^2), B = 2^k:
  x = q1*B + r1,   y1 = q1*c + r1 < (c+1)*B,
  y1 = q2*B + r2,  q2 <= c,  q2*c + r2 < 2*B,
  and q2*c + r2 reduces to x mod p using at most two subtractions of p.
"""

import json
import random
import sys


def is_prime_deterministic_u64(n: int) -> bool:
    """Exact primality for n < 2^64 (7-base deterministic Miller-Rabin)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        y = pow(a, d, n)
        if y == 1 or y == n - 1:
            continue
        for _ in range(s - 1):
            y = (y * y) % n
            if y == n - 1:
                break
        else:
            return False
    return True


def first_pm_prime(k: int):
    """Return (p, c) with p = 2^k - c prime and smallest odd c >= 3."""
    B = 1 << k
    for c in range(3, 1 << (k // 2) + 1, 2):
        if c * c >= B:
            raise RuntimeError("no pseudo-Mersenne prime found")
        p = B - c
        if is_prime_deterministic_u64(p):
            return p, c
    raise RuntimeError("no pseudo-Mersenne prime found")


def main() -> int:
    # secp256k1: published prime p = 2^256 - (2^32 + 977).
    secp_k = 256
    secp_c = (1 << 32) + 977
    secp_p = (1 << 256) - secp_c

    curves = [("secp256k1", secp_p, secp_k, secp_c)]
    # 15 deterministic 50..63-bit pseudo-Mersenne primes.
    for k in range(49, 64):
        p, c = first_pm_prime(k)
        curves.append((f"pm2^{k}-{c}", p, k, c))

    checked = 0
    q2_max_overall = 0
    max_seconds = 0
    max_subtractions = 0
    q2_hits_ceiling = 0
    curve_rows = []

    for name, p, k, c in curves:
        B = 1 << k
        assert 0 < c and c * c < B
        assert p == B - c

        # Adversarial boundaries plus deterministic random products.
        inputs = {
            0, 1, B - 1, B, B + 1, p - 1, p, p + 1,
            B * B - 1, B * B - 2, B * B - B, B * B - B - 1,
            B * B - B + 1, (p - 1) * (p - 1),
            (p - 1) * (p - 1) - 1, (p - 1) * (p - 1) + 1,
            (p - 1) * p, p * p, (B - 1) * (B - 1),
        }
        for d in range(1, 2049):
            inputs.add(B * B - 1 - d)
            inputs.add((p - 1) * (p - 1) - d)
            inputs.add(d)
        rng = random.Random(0x7483 * k + c)
        for _ in range(5000):
            inputs.add(rng.randrange(B * B))
        inputs = [x for x in inputs if 0 <= x < B * B]

        curve_q2_max = 0
        curve_max_sub = 0
        for x in inputs:
            q1, r1 = divmod(x, B)
            y1 = q1 * c + r1
            if y1 >= (c + 1) * B:
                raise AssertionError((name, x, y1, "H1 contraction failed"))
            q2, r2 = divmod(y1, B)
            y2 = q2 * c + r2
            if q2 > c:
                raise AssertionError((name, x, q2, c, "q2 <= c failed"))
            if q2 * c + r2 >= 2 * B:
                raise AssertionError((name, x, y2, B, "2B contraction failed"))

            # Count exact conditional subtractions of p needed to reach [0, p).
            z = y2
            subs = 0
            while z >= p:
                z -= p
                subs += 1
            if subs > 2:
                raise AssertionError((name, x, y2, subs, "more than 2 subtractions"))
            if z != x % p:
                raise AssertionError((name, x, y2, z, x % p, "wrong residue"))
            if y2 % p != x % p:
                raise AssertionError((name, x, "congruence failed"))

            curve_q2_max = max(curve_q2_max, q2)
            curve_max_sub = max(curve_max_sub, subs)
            checked += 1

        q2_max_overall = max(q2_max_overall, curve_q2_max)
        max_seconds = max(max_seconds, 2 * B)
        max_subtractions = max(max_subtractions, curve_max_sub)
        if curve_q2_max == c:
            q2_hits_ceiling += 1
        curve_rows.append((name, k, c, len(inputs), curve_q2_max, curve_max_sub))

    assert checked > 0
    assert max_subtractions <= 2
    assert q2_max_overall <= max(row[3] for row in curves)

    print(f"curves={len(curves)} cases={checked} max_q2={q2_max_overall} "
          f"q2_ceiling_c_hits={q2_hits_ceiling}/{len(curves)} "
          f"max_subtractions={max_subtractions} max_2B={max_seconds}",
          file=sys.stderr)
    for row in curve_rows:
        print("  %-22s k=%d c=%d cases=%d max_q2=%d max_sub=%d" % row,
              file=sys.stderr)
    print(json.dumps({"ok": True}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
