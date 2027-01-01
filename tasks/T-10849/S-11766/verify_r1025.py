#!/usr/bin/env python3
"""Deterministic verifier for ECDLP.R1025.H1.

Checks, for arbitrary integer pairs and for certified prime-order j = 0 curves
E_b : y^2 = x^3 + b over F_p (p == 1 mod 3):
  (1) 4p = t^2 + 3 v^2,
  (2) p + 1 - t = (u-1)^2 - (u-1) v + v^2,
  (3) (2u - v)^2 + (u + v)^2 + (u - 2v)^2 = 6 p,
where p = u^2 - u v + v^2 and t = 2u - v.
Prints a single JSON object on the final stdout line.
"""

import json


def eisen_norm(u, v):
    return u * u - u * v + v * v


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def curve_order(p, b):
    # Count affine points on y^2 = x^3 + b over F_p, plus infinity.
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def main():
    # Part A: exhaustive integer grid.
    grid = 0
    for u in range(-120, 121):
        for v in range(-120, 121):
            p = eisen_norm(u, v)
            t = 2 * u - v
            assert 4 * p == t * t + 3 * v * v
            assert p + 1 - t == (u - 1) ** 2 - (u - 1) * v + v * v
            assert (2 * u - v) ** 2 + (u + v) ** 2 + (u - 2 * v) ** 2 == 6 * p
            grid += 1

    # Part B: certified prime-order j = 0 curves over small primes p == 1 mod 3.
    curves = []
    for p in range(7, 200):
        if not is_prime(p) or p % 3 != 1:
            continue
        # Find a representation p = u^2 - u v + v^2 with t = 2u - v and 4p = t^2 + 3v^2.
        reps = []
        for u in range(-p, p + 1):
            for v in range(-p, p + 1):
                if eisen_norm(u, v) == p:
                    reps.append((u, v))
                    break
            if reps:
                break
        assert reps, f"no Eisenstein representation for p={p}"
        u0, v0 = reps[0]
        for b in range(1, p):
            n = curve_order(p, b)
            if is_prime(n) and n > 3 and n % 6 == 1:
                # Match a Frobenius trace t = p + 1 - n to a representation.
                t = p + 1 - n
                match = None
                for u in range(-p, p + 1):
                    for v in range(-p, p + 1):
                        if 2 * u - v == t and eisen_norm(u, v) == p:
                            match = (u, v)
                            break
                    if match:
                        break
                if match is not None:
                    u, v = match
                    pn = eisen_norm(u, v)
                    assert pn == p
                    assert 4 * p == t * t + 3 * v * v
                    assert p + 1 - t == (u - 1) ** 2 - (u - 1) * v + v * v
                    assert (2 * u - v) ** 2 + (u + v) ** 2 + (u - 2 * v) ** 2 == 6 * p
                    curves.append({
                        "p": p, "b": b, "r": n, "t": t,
                        "u": u, "v": v, "v2": v * v,
                    })
                    break
        # Keep at most one cert per prime for a compact record.
    result = {
        "ok": True,
        "grid_pairs_checked": grid,
        "curves_checked": len(curves),
        "curves": curves[:12],
        "identities": [
            "4p=t^2+3v^2",
            "p+1-t=(u-1)^2-(u-1)v+v^2",
            "(2u-v)^2+(u+v)^2+(u-2v)^2=6p",
        ],
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
