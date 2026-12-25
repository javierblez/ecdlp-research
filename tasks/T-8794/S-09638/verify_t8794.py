#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8794 (ECDLP.R413J0.H2):
Unconditional r(u) == 1 (mod 3), gcd(r(u), 3) == 1, mod-9 residue classes,
and exact BLS12 integrality p(3k+1) = 3*k^2*r(3k+1) + (3k+1) for all
u in [-1000, 1000], BLS12-381, and 50 additional prime-p(u) seeds.

Emits flat, timing-free ECDLP_RESULT_JSON to stdout; diagnostics to stderr.
"""
import json
import math
import sys
import time

BLS12_381_U = -0xd201000000010000  # -15132376222941642752


def bls12_r(u):
    return u ** 4 - u ** 2 + 1


def bls12_p3(u):
    return (u - 1) ** 2 * bls12_r(u) + 3 * u


def bls12_p_of_k(k):
    u = 3 * k + 1
    return 3 * k * k * bls12_r(u) + u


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
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Exhaustive check over all u in [-1000, 1000] (2,001 integers)
    range_total = 0
    r_mod3_ok = 0
    r_gcd3_ok = 0
    p3_iff_ok = 0
    p_quot_ok = 0
    p_mod3_ok = 0
    mod9_counts = {1: 0, 4: 0, 7: 0}
    mod9_other = 0
    p_mod9_counts = {}

    for u in range(-1000, 1001):
        range_total += 1
        rv = bls12_r(u)
        p3v = bls12_p3(u)

        if rv % 3 == 1:
            r_mod3_ok += 1
        else:
            violations += 1
        if math.gcd(rv, 3) == 1:
            r_gcd3_ok += 1
        else:
            violations += 1

        rm9 = rv % 9
        if rm9 in mod9_counts:
            mod9_counts[rm9] += 1
        else:
            mod9_other += 1
            violations += 1

        dvd3 = (p3v % 3 == 0)
        u_mod3_1 = (u % 3 == 1)
        if dvd3 == u_mod3_1:
            p3_iff_ok += 1
        else:
            violations += 1

        if u_mod3_1:
            k = (u - 1) // 3
            assert 3 * k + 1 == u
            pk = bls12_p_of_k(k)
            if p3v == 3 * pk and p3v // 3 == pk:
                p_quot_ok += 1
            else:
                violations += 1
            if pk % 3 == 1:
                p_mod3_ok += 1
            else:
                violations += 1
            pm9 = pk % 9
            p_mod9_counts[pm9] = p_mod9_counts.get(pm9, 0) + 1

    # 2. Exact BLS12-381 seed check
    u381 = BLS12_381_U
    u381_mod3_ok = (u381 % 3 == 1)
    k381 = (u381 - 1) // 3
    r381 = bls12_r(u381)
    p3_381 = bls12_p3(u381)
    p381 = bls12_p_of_k(k381)
    bls381_ok = (
        u381_mod3_ok
        and 3 * k381 + 1 == u381
        and r381 % 3 == 1
        and math.gcd(r381, 3) == 1
        and p3_381 % 3 == 0
        and p3_381 == 3 * p381
        and p381 % 3 == 1
        and is_probable_prime(p381)
        and is_probable_prime(r381)
    )
    if not bls381_ok:
        violations += 1

    # 3. 50 additional seeds with u = 3*k + 1 and prime p(u)
    extra_seeds = []
    extra_ok = 0
    k_scan = 1
    while len(extra_seeds) < 50:
        for k_cand in (k_scan, -k_scan):
            if len(extra_seeds) >= 50:
                break
            u = 3 * k_cand + 1
            rv = bls12_r(u)
            p3v = bls12_p3(u)
            pk = bls12_p_of_k(k_cand)
            if pk > 3 and is_probable_prime(pk):
                extra_seeds.append((k_cand, u, pk, rv))
                ok_row = (
                    rv % 3 == 1
                    and math.gcd(rv, 3) == 1
                    and p3v == 3 * pk
                    and p3v % 3 == 0
                    and pk % 3 == 1
                )
                if ok_row:
                    extra_ok += 1
                else:
                    violations += 1
        k_scan += 1

    u_mod3_1_count = sum(1 for u in range(-1000, 1001) if u % 3 == 1)
    out = {
        "task": "T-8794",
        "theorem": "ECDLP.R413J0.H2",
        "range_min": -1000,
        "range_max": 1000,
        "range_total": range_total,
        "r_mod3_eq_1_ok": r_mod3_ok,
        "r_gcd3_eq_1_ok": r_gcd3_ok,
        "p3_dvd_iff_u_mod3_1_ok": p3_iff_ok,
        "u_mod3_1_in_range_count": u_mod3_1_count,
        "range_p_quotient_ok": p_quot_ok,
        "range_p_mod3_eq_1_ok": p_mod3_ok,
        "r_mod9_class1_count": mod9_counts[1],
        "r_mod9_class4_count": mod9_counts[4],
        "r_mod9_class7_count": mod9_counts[7],
        "r_mod9_other_count": mod9_other,
        "bls12_381_u_str": str(u381),
        "bls12_381_k_str": str(k381),
        "bls12_381_r_mod3": r381 % 3,
        "bls12_381_r_mod9": r381 % 9,
        "bls12_381_p_mod3": p381 % 3,
        "bls12_381_p_mod9": p381 % 9,
        "bls12_381_p_bits": p381.bit_length(),
        "bls12_381_r_bits": r381.bit_length(),
        "bls12_381_all_ok": bls381_ok,
        "extra_prime_seeds_total": len(extra_seeds),
        "extra_prime_seeds_ok": extra_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and r_mod3_ok == range_total
            and r_gcd3_ok == range_total
            and p3_iff_ok == range_total
            and p_quot_ok == u_mod3_1_count
            and bls381_ok
            and extra_ok == 50
        ),
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8794 verification in {elapsed:.4f}s | range={range_total} "
        f"| BLS12-381 ok={bls381_ok} (p={p381.bit_length()}b, r={r381.bit_length()}b) "
        f"| extra prime seeds={extra_ok}/50 | mod9(r)={mod9_counts} | mod9(p)={sorted(p_mod9_counts.items())}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
