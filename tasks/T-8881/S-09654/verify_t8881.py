#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8881 (ECDLP.R414J0.H2):
Unconditional r(u) = u^8 - u^4 + 1 == 1 (mod 3), gcd(r(u),3)=1, and
exact BLS24 integrality p(3k+1) = 3*k^2*r(3k+1) + 3*k + 1.

Checks all u in [-1000,1000] and 50 deterministic prime-p BLS24 seeds
u = 3k+1.  Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math
import sys
import time

SEEDS = [
    -248, -200, -197, -176, -164, -155, -140, -137, -116, -110,
    -68, -47, -8, -5, 10, 43, 46, 49, 52, 85,
    109, 115, 151, 169, 175, 190, 193, 226, 238, 259,
    361, 364, 427, 442, 445, 511, 568, 592, 640, 643,
    661, 706, 742, 763, 772, 799, 850, 904, 919, 955,
]


def bls24_r(u):
    return u ** 8 - u ** 4 + 1


def bls24_p3(u):
    return (u - 1) ** 2 * bls24_r(u) + 3 * u


def bls24_p_of_k(k):
    u = 3 * k + 1
    return 3 * k * k * bls24_r(u) + u


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a % n == 0:
            continue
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


def main():
    t0 = time.perf_counter()
    violations = 0

    range_total = 0
    r_mod3_ok = 0
    r_gcd3_ok = 0
    three_dvd_ok = 0
    p_formula_range_ok = 0
    p_mod3_ok = 0
    u_mod3_1_count = 0
    for u in range(-1000, 1001):
        range_total += 1
        r = bls24_r(u)
        if (u ** 8 - u ** 4) % 3 == 0:
            three_dvd_ok += 1
        else:
            violations += 1
        if r % 3 == 1:
            r_mod3_ok += 1
        else:
            violations += 1
        if math.gcd(r, 3) == 1:
            r_gcd3_ok += 1
        else:
            violations += 1
        if u % 3 == 1:
            u_mod3_1_count += 1
            k = (u - 1) // 3
            pk = bls24_p_of_k(k)
            p3 = bls24_p3(u)
            if p3 == 3 * pk and p3 // 3 == pk:
                p_formula_range_ok += 1
            else:
                violations += 1
            if pk % 3 == 1:
                p_mod3_ok += 1
            else:
                violations += 1

    seed_total = len(SEEDS)
    seed_formula_ok = 0
    seed_prime_p_ok = 0
    seed_bits = []
    for u in SEEDS:
        if u % 3 != 1:
            violations += 1
            continue
        k = (u - 1) // 3
        r = bls24_r(u)
        p3 = bls24_p3(u)
        pk = bls24_p_of_k(k)
        if p3 == 3 * pk and p3 // 3 == pk and r % 3 == 1 and math.gcd(r, 3) == 1:
            seed_formula_ok += 1
        else:
            violations += 1
        if is_probable_prime(pk):
            seed_prime_p_ok += 1
        seed_bits.append(pk.bit_length())

    out = {
        "task": "T-8881",
        "theorem": "ECDLP.R414J0.H2",
        "range_min": -1000,
        "range_max": 1000,
        "range_total": range_total,
        "three_dvd_u8_u4_ok": three_dvd_ok,
        "r_mod3_eq_1_ok": r_mod3_ok,
        "r_gcd3_eq_1_ok": r_gcd3_ok,
        "u_mod3_1_in_range_count": u_mod3_1_count,
        "range_p_formula_ok": p_formula_range_ok,
        "range_p_mod3_eq_1_ok": p_mod3_ok,
        "seeds_total": seed_total,
        "seeds_formula_ok": seed_formula_ok,
        "seeds_prime_p_probable_ok": seed_prime_p_ok,
        "seeds_p_bits_min": min(seed_bits) if seed_bits else 0,
        "seeds_p_bits_max": max(seed_bits) if seed_bits else 0,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and r_mod3_ok == range_total
            and r_gcd3_ok == range_total
            and three_dvd_ok == range_total
            and p_formula_range_ok == u_mod3_1_count
            and seed_formula_ok == seed_total
            and seed_prime_p_ok == seed_total
        ),
    }
    print(
        f"Completed T-8881 verification in "
        f"{time.perf_counter() - t0:.4f}s | range={range_total} "
        f"| seeds={seed_formula_ok}/{seed_total} "
        f"(prime-p={seed_prime_p_ok}, bits {out['seeds_p_bits_min']}-"
        f"{out['seeds_p_bits_max']}) | violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
