#!/usr/bin/env python3
"""Exact Frobenius-trace moments for E: y^2 = x^3 + 7 over 1000 <= p <= 20000.

For each prime p, compute t_p = p + 1 - #E(F_p) = -sum_x chi_p(x^3 + 7)
using an explicit quadratic-residue table (standard library only).
Partition primes p = 1 (mod 3) by whether 7 is a cubic residue mod p:
pow(7, (p - 1) // 3, p) == 1.
"""

import json
import math


def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            start = i * i
            sieve[start:n + 1:i] = b"\x00" * (((n - start) // i) + 1)
    return [i for i in range(1000, n + 1) if sieve[i]]


def trace(p):
    """Exact t_p = -sum_{x mod p} Legendre(x^3 + 7, p)."""
    # qr[v] == 1 iff v is a nonzero quadratic residue modulo p
    qr = bytearray(p)
    half = (p + 1) // 2
    for a in range(1, half):
        qr[(a * a) % p] = 1
    total = 0
    for x in range(p):
        v = (x * x % p * x + 7) % p
        if v:
            total += 1 if qr[v] else -1
    return -total


def moments(vals):
    n = len(vals)
    mean = sum(vals) / n
    m2 = sum(v * v for v in vals) / n
    m4 = sum(v ** 4 for v in vals) / n
    return {"count": n, "mean": mean, "E_a2": m2, "E_a4": m4}


def main():
    primes = primes_upto(20000)
    cubic_class = []
    noncubic_class = []
    pooled = []
    p2mod3_zero_ok = True
    p2mod3_count = 0
    mod3_1_count = 0

    for p in primes:
        t = trace(p)
        if p % 3 == 2:
            p2mod3_count += 1
            if t != 0:
                p2mod3_zero_ok = False
            continue
        if p % 3 != 1:
            continue
        mod3_1_count += 1
        ap = t / (2.0 * math.sqrt(p))
        pooled.append(ap)
        if pow(7, (p - 1) // 3, p) == 1:
            cubic_class.append(ap)
        else:
            noncubic_class.append(ap)

    res_c = moments(cubic_class)
    res_n = moments(noncubic_class)
    res_p = moments(pooled)

    checks = {
        "p2mod3_all_t_zero": p2mod3_zero_ok,
        "cubic_E_a2_in_041_059": 0.41 <= res_c["E_a2"] <= 0.59,
        "noncubic_E_a2_in_044_056": 0.44 <= res_n["E_a2"] <= 0.56,
        "cubic_abs_mean_le_012": abs(res_c["mean"]) <= 0.12,
        "noncubic_abs_mean_le_010": abs(res_n["mean"]) <= 0.10,
        "cubic_within_010_of_half": abs(res_c["E_a2"] - 0.5) <= 0.10,
        "noncubic_within_010_of_half": abs(res_n["E_a2"] - 0.5) <= 0.10,
    }
    out = {
        "ok": all(checks.values()),
        "range": [1000, 20000],
        "prime_count": len(primes),
        "p2mod3_count": p2mod3_count,
        "p1mod3_count": mod3_1_count,
        "cubic_residue": res_c,
        "non_cubic_residue": res_n,
        "pooled": res_p,
        "checks": checks,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
