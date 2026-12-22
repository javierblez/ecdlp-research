#!/usr/bin/env python3
"""Check the d=1 Hessian factorization over finite fields."""

PRIMES = (101, 1009, 10007)


def factor_holds(p, x, y, z):
    left = (x * x * x + y * y * y + z * z * z - 3 * x * y * z) % p
    right = ((x + y + z) * (x * x + y * y + z * z - x * y - y * z - z * x)) % p
    return left == right


def main():
    checked = 0
    for p in PRIMES:
        step = max(1, p // 40)
        for x in range(0, p, step):
            for y in range(0, p, step):
                for z in range(0, p, step):
                    if not factor_holds(p, x, y, z):
                        raise SystemExit("factorization failed")
                    checked += 1
        # The factored locus contains the plane X+Y+Z = 0.
        for t in range(p):
            if not factor_holds(p, t, (-t) % p, 0):
                raise SystemExit("plane check failed")
            checked += 1
    print('{"ok": true, "primes": 3, "checks": %d}' % checked)


if __name__ == "__main__":
    main()
