#!/usr/bin/env python3
"""Reproducible experiment for T-0003:
Division polynomial psi_l root-splitting statistics across random prime-order curves E/F_p.
Standard library Python 3 only. Deterministic for any fixed --seed.
"""
from __future__ import annotations

import argparse
import json
import random
from typing import Dict, List, Tuple


def is_prime(n: int) -> bool:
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
    for a in (2, 3, 5, 7, 11, 13):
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


def legendre(n: int, p: int) -> int:
    return pow(n % p, (p - 1) // 2, p)


def curve_order_small(a: int, b: int, p: int) -> int:
    tot = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            tot += 1
        elif legendre(rhs, p) == 1:
            tot += 2
    return tot


def gen_prime_order_curve(bits: int, rng: random.Random) -> Tuple[int, int, int, int]:
    lo, hi = 1 << (bits - 1), (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if not is_prime(p):
            continue
        for _ in range(12):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = curve_order_small(a, b, p)
            if r != p and is_prime(r):
                return p, a, b, r


# Polynomial arithmetic over F_p (list of coeffs low-to-high)
def p_trim(f: List[int], p: int) -> List[int]:
    out = [c % p for c in f]
    while out and out[-1] == 0:
        out.pop()
    return out


def p_add(f: List[int], g: List[int], p: int) -> List[int]:
    n = max(len(f), len(g))
    return p_trim([(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)], p)


def p_sub(f: List[int], g: List[int], p: int) -> List[int]:
    n = max(len(f), len(g))
    return p_trim([(f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0) for i in range(n)], p)


def p_mul(f: List[int], g: List[int], p: int) -> List[int]:
    if not f or not g:
        return []
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a == 0:
            continue
        for j, b in enumerate(g):
            out[i + j] = (out[i + j] + a * b) % p
    return p_trim(out, p)


def p_mod(f: List[int], g: List[int], p: int) -> List[int]:
    f = p_trim(f, p)
    g = p_trim(g, p)
    if not g:
        raise ZeroDivisionError
    inv = pow(g[-1], -1, p)
    dg = len(g) - 1
    while len(f) - 1 >= dg:
        coef = (f[-1] * inv) % p
        shift = len(f) - 1 - dg
        for i in range(dg + 1):
            f[shift + i] = (f[shift + i] - coef * g[i]) % p
        while f and f[-1] == 0:
            f.pop()
    return f


def p_gcd(f: List[int], g: List[int], p: int) -> List[int]:
    f, g = p_trim(f, p), p_trim(g, p)
    while g:
        f, g = g, p_mod(f, g, p)
    if f:
        inv = pow(f[-1], -1, p)
        f = [(c * inv) % p for c in f]
    return f


def p_powmod(base: List[int], exp: int, mod: List[int], p: int) -> List[int]:
    res = [1]
    b = p_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = p_mod(p_mul(res, b, p), mod, p)
        b = p_mod(p_mul(b, b, p), mod, p)
        exp >>= 1
    return res


def fp_root_count(f: List[int], p: int) -> int:
    f = p_trim(f, p)
    if len(f) <= 1:
        return 0
    xp = p_powmod([0, 1], p, f, p)
    g = p_gcd(f, p_sub(xp, [0, 1], p), p)
    return max(0, len(g) - 1)


def division_polys_odd(a: int, b: int, p: int, max_l: int) -> Dict[int, List[int]]:
    """Compute reduced division polynomials f_n(x) where:
    - for odd n: f_n(x) = psi_n(x) (degree (n^2 - 1) / 2)
    - for even n: f_n(x) = psi_n(x) / (2y) (polynomial in x)
    with Y2(x) = 4*(x^3 + a*x + b).
    """
    Y2 = p_trim([4 * b, 4 * a, 0, 4], p)
    Y4 = p_mul(Y2, Y2, p)
    f: Dict[int, List[int]] = {
        0: [],
        1: [1],
        2: [1],
        3: p_trim([-(a * a), 12 * b, 6 * a, 0, 3], p),
        4: p_trim([-(a * a * a) - 8 * b * b, -4 * a * b, -5 * a * a, 20 * b, 5 * a, 0, 2], p),
    }

    def get_f(n: int) -> List[int]:
        if n in f:
            return f[n]
        if n % 2 == 1:
            m = n // 2
            t1 = p_mul(get_f(m + 2), p_mul(get_f(m), p_mul(get_f(m), get_f(m), p), p), p)
            t2 = p_mul(get_f(m - 1), p_mul(get_f(m + 1), p_mul(get_f(m + 1), get_f(m + 1), p), p), p)
            if m % 2 == 0:
                t1 = p_mul(t1, Y4, p)
            else:
                t2 = p_mul(t2, Y4, p)
            res = p_sub(t1, t2, p)
        else:
            m = n // 2
            t1 = p_mul(get_f(m + 2), p_mul(get_f(m - 1), get_f(m - 1), p), p)
            t2 = p_mul(get_f(m - 2), p_mul(get_f(m + 1), get_f(m + 1), p), p)
            inv2 = pow(2, -1, p)
            res = p_mul(get_f(m), p_sub(t1, t2, p), p)
            res = p_trim([(c * inv2) % p for c in res], p)
        f[n] = res
        return res

    for n in range(5, max_l + 1):
        get_f(n)
    return f


def run_experiment(seed: int, num_curves: int) -> dict:
    rng = random.Random(seed)
    primes_l = [3, 5, 7, 11, 13, 17, 19, 23]
    stats = {l: {"curves": 0, "nonzero_root_curves": 0, "total_roots": 0, "full_split_curves": 0, "degree_ok": 0} for l in primes_l}

    for i in range(num_curves):
        bits = 11 if i < num_curves // 2 else 12
        p, a, b, r = gen_prime_order_curve(bits, rng)
        t_frob = p + 1 - r
        f = division_polys_odd(a, b, p, max(primes_l))
        for l in primes_l:
            psi = f[l]
            expected_deg = (l * l - 1) // 2
            if len(psi) - 1 == expected_deg:
                stats[l]["degree_ok"] += 1
            roots = fp_root_count(psi, p)
            stats[l]["curves"] += 1
            stats[l]["total_roots"] += roots
            if roots > 0:
                stats[l]["nonzero_root_curves"] += 1
            if roots == expected_deg:
                stats[l]["full_split_curves"] += 1

    per_l = []
    all_degrees_exact = True
    for l in primes_l:
        st = stats[l]
        if st["degree_ok"] != st["curves"]:
            all_degrees_exact = False
        per_l.append(
            {
                "l": l,
                "degree": (l * l - 1) // 2,
                "curves": st["curves"],
                "mean_fp_roots": round(st["total_roots"] / st["curves"], 4),
                "frac_with_fp_root": round(st["nonzero_root_curves"] / st["curves"], 4),
                "full_split_curves": st["full_split_curves"],
            }
        )

    return {
        "seed": seed,
        "num_curves": num_curves,
        "primes_l": primes_l,
        "all_degrees_exact": all_degrees_exact,
        "mean_roots_l3": per_l[0]["mean_fp_roots"],
        "mean_roots_l5": per_l[1]["mean_fp_roots"],
        "mean_roots_l7": per_l[2]["mean_fp_roots"],
        "per_l": per_l,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=101)
    ap.add_argument("--curves", type=int, default=40)
    args = ap.parse_args()
    print(json.dumps(run_experiment(args.seed, args.curves), sort_keys=True))


if __name__ == "__main__":
    main()
