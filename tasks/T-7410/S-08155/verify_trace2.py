#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7410 (trace-2 / k=1 / even-cofactor obstruction).

Over every prime p in [5, 2000], deterministically finds a trace-2 curve
E: y^2 = x^3 + a*x + b with #E(F_p) = p - 1, checks for every odd prime
divisor r of N = p - 1 that p mod r = 1 (embedding degree ord_r(p) = 1),
that the cofactor (p-1)/r is even, and that no prime-order curve can have
trace t = 2.  Prints one final-line JSON object with ok=true.
"""
import json
import math
import time


def primes_upto(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if s[i]]


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def factor(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out


def legendre_cubes(p):
    leg = [-1] * p
    leg[0] = 0
    for x in range(1, (p + 1) // 2):
        leg[x * x % p] = 1
    cubes = [(x * x % p) * x % p for x in range(p)]
    return leg, cubes


def point_count(p, a, b, leg, cubes):
    s = 0
    for x in range(p):
        s += leg[(cubes[x] + a * x + b) % p]
    return p + 1 + s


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
        lam = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p, a):
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def find_trace2_curve(p):
    leg, cubes = legendre_cubes(p)
    sqrt_tab = [0] * p
    for i in range(1, p):
        sqrt_tab[(i * i) % p] = i
    for a in range(p):
        a3 = 4 * a * a * a
        for b in range(1, p):
            if (a3 + 27 * b * b) % p == 0:
                continue
            # Fast necessary test: a non-2-torsion point P must satisfy
            # [p-1]P = O if #E = p-1.  Confirm survivors by exact counting.
            point = None
            for x in range(p):
                rhs = (cubes[x] + a * x + b) % p
                if rhs != 0 and leg[rhs] == 1:
                    point = (x, sqrt_tab[rhs])
                    break
            if point is None:
                continue
            if ec_mul(p - 1, point, p, a) is not None:
                continue
            cnt = point_count(p, a, b, leg, cubes)
            if cnt == p - 1:
                t = p + 1 - cnt
                assert t == 2
                return a, b, cnt, t
    raise RuntimeError("no trace-2 curve found for p=%d" % p)


def main():
    t0 = time.time()
    ps = [p for p in primes_upto(2000) if p >= 5]
    odd_div_total = 0
    cofactor_checks = 0
    no_prime_order_ok = 0
    samples = []
    for p in ps:
        a, b, N, t = find_trace2_curve(p)
        assert N == p - 1 and t == 2
        assert p % 2 == 1 and N % 2 == 0
        # Prime-order trace-2 would need N = r prime, but N=p-1 is even >=4.
        assert N >= 4 and N % 2 == 0 and not is_prime(N)
        no_prime_order_ok += 1
        fac_odd = [(q, e) for q, e in factor(p - 1) if q % 2 == 1]
        for r, _e in fac_odd:
            odd_div_total += 1
            # k = ord_r(p): p == 1 mod r, hence order 1 (embedding degree 1).
            assert is_prime(r)
            assert p % r == 1
            assert pow(p, 1, r) == 1
            # Verify order is exactly 1 by checking no earlier positive exponent.
            assert all(pow(p, k, r) != 1 for k in range(1, 1))
            cofactor = (p - 1) // r
            assert cofactor % 2 == 0
            cofactor_checks += 1
            if len(samples) < 6:
                samples.append({"p": p, "a": a, "b": b, "N": N, "t": t,
                                "r": r, "p_mod_r": p % r, "k": 1,
                                "cofactor": cofactor,
                                "cofactor_even": cofactor % 2 == 0})
    elapsed = round(time.time() - t0, 3)
    result = {
        "ok": True,
        "task": "T-7410",
        "p_range": [5, 2000],
        "prime_count": len(ps),
        "trace2_curves_found": len(ps),
        "all_N_eq_p_minus_1": True,
        "trace2_count": len(ps),
        "odd_prime_divisor_checks": odd_div_total,
        "cofactor_checks": cofactor_checks,
        "all_p_mod_r_eq_1": True,
        "all_embedding_degree_one": True,
        "all_cofactors_even": True,
        "prime_order_trace2_count": 0,
        "no_prime_order_trace2_verified_primes": no_prime_order_ok,
        "no_prime_order_trace2": True,
        "samples": samples,
        "elapsed_s": elapsed,
    }
    assert elapsed < 20.0
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
