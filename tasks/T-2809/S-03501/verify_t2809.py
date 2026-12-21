#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2809 (Dickson polynomials & permutations)."""
import json
import math
import time


def dickson_mod(n, x, a, p):
    if n == 0:
        return 2 % p
    if n == 1:
        return x % p
    d0, d1 = 2 % p, x % p
    for _ in range(2, n + 1):
        d0, d1 = d1, (x * d1 - a * d0) % p
    return d1


def chebyshev(n, x):
    if n == 0:
        return 1
    if n == 1:
        return x
    t0, t1 = 1, x
    for _ in range(2, n + 1):
        t0, t1 = t1, 2 * x * t1 - t0
    return t1


def dickson_int(n, x, a):
    if n == 0:
        return 2
    if n == 1:
        return x
    d0, d1 = 2, x
    for _ in range(2, n + 1):
        d0, d1 = d1, x * d1 - a * d0
    return d1


def fp2_mul(u, v, nr, p):
    return ((u[0] * v[0] + nr * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def fp2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def dickson_fp2(n, x, a, nr, p):
    if n == 0:
        return (2 % p, 0)
    if n == 1:
        return x
    d0, d1 = (2 % p, 0), x
    for _ in range(2, n + 1):
        d0, d1 = d1, fp2_sub(fp2_mul(x, d1, nr, p), fp2_mul(a, d0, nr, p), p)
    return d1


def main():
    t0 = time.monotonic()
    # 1. Waring, parity, Chebyshev, and composition semigroup over Z
    for u in range(-4, 5):
        for v in range(-4, 5):
            for n in range(0, 7):
                assert dickson_int(n, u + v, u * v) == u**n + v**n
    for x in range(-4, 5):
        for a in range(-3, 4):
            for n in range(0, 7):
                assert dickson_int(n, -x, a) == ((-1) ** n) * dickson_int(n, x, a)
            for n in range(0, 7):
                assert dickson_int(n, 2 * x, 1) == 2 * chebyshev(n, x)
            for m in range(1, 5):
                for n in range(1, 5):
                    assert dickson_int(m * n, x, a) == dickson_int(m, dickson_int(n, x, a), a**n)

    # 2. Exhaustive F_q permutation checks for primes q in {5, 7, 11, 13, 17}
    prime_perm_ok = 0
    for q in (5, 7, 11, 13, 17):
        for n in range(1, 20):
            if math.gcd(n, q * q - 1) == 1:
                for a in range(1, q):
                    img = {dickson_mod(n, x, a, q) for x in range(q)}
                    assert len(img) == q
                    prime_perm_ok += 1
            if math.gcd(n, q - 1) == 1:
                img0 = {dickson_mod(n, x, 0, q) for x in range(q)}
                assert len(img0) == q

    # 3. Exhaustive F_{p^2} permutation checks for p in {3, 5} (F_9, F_25)
    ext_perm_ok = 0
    for p, nr in ((3, 2), (5, 2)):
        q = p * p
        elems = [(i, j) for i in range(p) for j in range(p)]
        for n in (1, 7, 11, 13):
            if math.gcd(n, q * q - 1) == 1:
                for a in ((1, 0), (2, 0), (1, 1)):
                    img = {dickson_fp2(n, x, a, nr, p) for x in elems}
                    assert len(img) == q
                    ext_perm_ok += 1

    out = {
        "task": "T-2809",
        "ok": True,
        "waring_parity_cheb_comp_ok": True,
        "prime_perm_tables_verified": prime_perm_ok,
        "ext_perm_tables_verified": ext_perm_ok,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()
