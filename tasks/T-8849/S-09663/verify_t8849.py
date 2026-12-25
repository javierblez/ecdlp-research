#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8849:
Splitting distribution of 3- and 5-division polynomials psi_3, psi_5 on
E : y^2 = x^3 + 7 (a = 0, b = 7).

Division polynomials are derived from the standard formulas/recurrence:
  psi_2 = 2y, psi_3 = 3x^4 + 6a x^2 + 12b x - a^2 = 3x(x^3 + 4b),
  psi_4 = 4y (x^6 + 5a x^4 + 20b x^3 - 5a^2 x^2 - 4ab x - 8b^2 - a^3)
        = 4y f_4,  f_4 = x^6 + 20b x^3 - 8b^2,
  psi_5 = psi_4 psi_2^3 - psi_1 psi_3^3
        = 32 (x^3 + b)^2 f_4 - psi_3^3
        = 5x^12 + 380b x^9 - 240b^2 x^6 - 1600b^3 x^3 - 256b^4.
(For b=7 this is 5x^12 + 2660x^9 - 11760x^6 - 548800x^3 - 614656; the
coefficient list printed in the task description is not the standard
division polynomial for y^2=x^3+7, and the verifier records that mismatch
explicitly.)

For the first 200 primes p = 1 (mod 3), p >= 1009, computes the exact
number of distinct F_p roots of psi_3 and psi_5 via
deg gcd(x^p - x, psi(x)) using pure-Python polynomial modular
exponentiation, and independently cross-checks every prime by direct
Horner evaluation of psi_3 and psi_5 at all x in F_p.  Emits flat
timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic experiment only;
no ECDLP complexity or cryptographic security claim.
"""
import json
import sys
import time

B = 7
NUM_PRIMES = 200
START = 1009


def is_prime(n):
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


def poly_trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        res[i] = (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        res[i] = (a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
    return poly_trim(res)


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return poly_trim(res)


def poly_pow_small(a, e):
    res = [1]
    base = a[:]
    n = e
    while n:
        if n & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        n >>= 1
    return res


def poly_scale(a, c):
    return poly_trim([x * c for x in a])


def poly_mod(a, m, p):
    a = [x % p for x in a]
    poly_trim(a)
    dm = len(m) - 1
    inv = pow(m[-1], -1, p)
    while len(a) - 1 >= dm and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - dm
        coef = a[-1] * inv % p
        if coef:
            for i in range(dm + 1):
                a[shift + i] = (a[shift + i] - coef * m[i]) % p
        a.pop()
        poly_trim(a)
    return a


def poly_mul_mod(a, b, m, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod(res, m, p)


def poly_pow_x_mod(exp, m, p):
    if len(m) == 1:
        return [0]
    res = [1]
    base = poly_mod([0, 1], m, p)
    e = exp
    while e:
        if e & 1:
            res = poly_mul_mod(res, base, m, p)
        base = poly_mul_mod(base, base, m, p)
        e >>= 1
    return res


def poly_gcd(a, b, p):
    a = poly_trim([x % p for x in a])
    b = poly_trim([x % p for x in b])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    inv = pow(a[-1], -1, p)
    return [(x * inv) % p for x in a]


def gcd_root_count(psi, p):
    """Number of distinct F_p roots = deg gcd(x^p - x, psi)."""
    xp = poly_pow_x_mod(p, psi, p)
    while len(xp) < 2:
        xp.append(0)
    xp[1] = (xp[1] - 1) % p
    g = poly_gcd(psi, xp, p)
    return len(g) - 1


def direct_root_count(psi, p):
    cnt = 0
    for x in range(p):
        val = 0
        for c in reversed(psi):
            val = (val * x + c) % p
        if val == 0:
            cnt += 1
    return cnt


def first_primes(count):
    res = []
    n = START
    while len(res) < count:
        if n % 3 == 1 and is_prime(n):
            res.append(n)
        n += 1
    return res


def main():
    t0 = time.perf_counter()
    violations = 0

    # Derive standard division polynomials from a=0, b=7 formulas/recurrence.
    f = [B, 0, 0, 1]  # x^3 + b
    f4 = [-8 * B * B, 0, 0, 20 * B, 0, 0, 1]  # x^6 + 20b x^3 - 8b^2
    psi3 = [0, 12 * B, 0, 0, 3]  # 3x^4 + 12b x
    # psi_5 = psi_4 psi_2^3 - psi_3^3 = 32 f^2 f_4 - psi_3^3
    psi5 = poly_sub(poly_scale(poly_mul(poly_mul(f, f), f4), 32),
                    poly_pow_small(psi3, 3))
    expected_psi3 = [0, 84, 0, 0, 3]
    expected_psi5 = [-256 * B ** 4, 0, 0, -1600 * B ** 3, 0, 0,
                     -240 * B ** 2, 0, 0, 380 * B, 0, 0, 5]
    psi3_derivation_ok = (psi3 == expected_psi3)
    psi5_derivation_ok = (psi5 == expected_psi5)
    if not (psi3_derivation_ok and psi5_derivation_ok):
        violations += 1

    # The task description's displayed psi_5 coefficients differ from the
    # standard recurrence-derived polynomial; record mismatch explicitly.
    listed_psi5 = [30118144, 0, 0, -10756480, 0, 0, -188160, 0, 0,
                   4340, 0, 0, 5]
    listed_matches_standard_ok = (listed_psi5 == psi5)

    primes = first_primes(NUM_PRIMES)
    if len(primes) != NUM_PRIMES or primes[0] != START:
        violations += 1

    psi3_counts = {}
    psi5_counts = {}
    psi3_gcd_ok = 0
    psi5_gcd_ok = 0
    psi3_gcd_direct_matches = 0
    psi5_gcd_direct_matches = 0
    listed_psi5_counts = {}
    for p in primes:
        c3 = gcd_root_count(psi3, p)
        c5 = gcd_root_count(psi5, p)
        d3 = direct_root_count(psi3, p)
        d5 = direct_root_count(psi5, p)
        cl5 = gcd_root_count(listed_psi5, p)
        psi3_counts[c3] = psi3_counts.get(c3, 0) + 1
        psi5_counts[c5] = psi5_counts.get(c5, 0) + 1
        listed_psi5_counts[cl5] = listed_psi5_counts.get(cl5, 0) + 1
        if c3 == d3:
            psi3_gcd_direct_matches += 1
        else:
            violations += 1
        if c5 == d5:
            psi5_gcd_direct_matches += 1
        else:
            violations += 1
        if c3 in (1, 4):
            psi3_gcd_ok += 1
        if c5 in (0, 2, 12):
            psi5_gcd_ok += 1

    four_count = psi3_counts.get(4, 0)
    four_fraction = four_count / NUM_PRIMES
    psi3_other = sum(v for k, v in psi3_counts.items() if k not in (1, 4))
    psi5_other = sum(v for k, v in psi5_counts.items() if k not in (0, 2, 12))
    psi3_spectrum_ok = (psi3_other == 0 and psi3_gcd_ok == NUM_PRIMES)
    psi5_spectrum_ok = (psi5_other == 0 and psi5_gcd_ok == NUM_PRIMES)
    psi3_density_band_ok = 0.25 <= four_fraction <= 0.42
    p_gt_1000_ok = all(p > 1000 for p in primes)
    all_primes_mod3_1_ok = all(p % 3 == 1 for p in primes)
    hypothesis_holds = (
        psi3_spectrum_ok
        and psi3_density_band_ok
        and psi5_spectrum_ok
        and p_gt_1000_ok
        and violations == 0
    )

    print("psi_3 coefficients (low->high):", psi3, file=sys.stderr)
    print("psi_5 coefficients (low->high):", psi5, file=sys.stderr)
    print("psi_3 root counts:", sorted(psi3_counts.items()), file=sys.stderr)
    print("psi_5 root counts:", sorted(psi5_counts.items()), file=sys.stderr)
    print("listed (nonstandard) psi_5 root counts:",
          sorted(listed_psi5_counts.items()), file=sys.stderr)

    out = {
        "task": "T-8849",
        "b": B,
        "primes_total": len(primes),
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "all_primes_gt_1000_ok": p_gt_1000_ok,
        "all_primes_mod3_eq_1_ok": all_primes_mod3_1_ok,
        "psi3_derivation_ok": psi3_derivation_ok,
        "psi5_derivation_ok": psi5_derivation_ok,
        "psi3_deg": len(psi3) - 1,
        "psi5_deg": len(psi5) - 1,
        "psi3_c1": psi3_counts.get(1, 0),
        "psi3_c4": four_count,
        "psi3_other_count": psi3_other,
        "psi3_four_root_fraction": round(four_fraction, 6),
        "psi3_four_root_in_0p25_0p42_ok": psi3_density_band_ok,
        "psi3_spectrum_in_1_4_ok": psi3_spectrum_ok,
        "psi5_c0": psi5_counts.get(0, 0),
        "psi5_c2": psi5_counts.get(2, 0),
        "psi5_c12": psi5_counts.get(12, 0),
        "psi5_other_count": psi5_other,
        "psi5_spectrum_in_0_2_12_ok": psi5_spectrum_ok,
        "psi3_gcd_matches_direct_count": psi3_gcd_direct_matches,
        "psi5_gcd_matches_direct_count": psi5_gcd_direct_matches,
        "listed_psi5_matches_recurrence_derived_ok":
            listed_matches_standard_ok,
        "listed_psi5_c0": listed_psi5_counts.get(0, 0),
        "listed_psi5_c3": listed_psi5_counts.get(3, 0),
        "listed_psi5_c6": listed_psi5_counts.get(6, 0),
        "listed_psi5_c9": listed_psi5_counts.get(9, 0),
        "listed_psi5_c12": listed_psi5_counts.get(12, 0),
        "listed_psi5_spectrum_in_0_2_12_ok": (
            listed_psi5_counts.get(3, 0) == 0
            and listed_psi5_counts.get(6, 0) == 0
            and listed_psi5_counts.get(9, 0) == 0
            and listed_psi5_counts.get(12, 0) == 0
            and listed_psi5_counts.get(0, 0)
            + listed_psi5_counts.get(2, 0) == NUM_PRIMES
        ),
        "no_ecdlp_security_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": violations == 0 and hypothesis_holds,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8849 verification in {elapsed:.3f}s; "
          f"psi3={sorted(psi3_counts.items())}, "
          f"psi5={sorted(psi5_counts.items())}, "
          f"verdict={out['hypothesis_verdict']}, violations={violations}",
          file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
