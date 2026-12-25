#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8880 (ECDLP.R414J0.H1):
BLS24 Hayashida-Hayasaka-Teruya (HHT) hard-part factorization
  3 * Phi_24(p) = r(u) * ((u - 1)^2 * (p + u) * (p^2 + u^2) * (p^4 + u^4 - 1) + 3)
and exact integer divisibility Phi_24(p) / r = hht_num / 3 across 18 prime-pair
BLS24 seeds u == 1 (mod 3), including three >=300-bit cryptographic BLS24 primes
(315-bit BLS24-315, 319-bit BLS24-319, and 509-bit BLS24-509).

For every seed, verifies:
  - u == 1 (mod 3), r(u) = u^8 - u^4 + 1, p(u) = (u - 1)^2 * r(u) / 3 + u,
  - strong primality of both p and r (deterministic Miller-Rabin for <3.4e14,
    20-base Miller-Rabin for larger primes),
  - cleared HHT identity 3 * Phi_24(p) == r * hht_num,
  - exact divisibility hht_num % 3 == 0, Phi_24(p) % r == 0,
    Phi_24(p) // r == hht_num // 3 == 3 * k^2 * prod + 1 (k = (u - 1) // 3),
  - explicit degree-7 base-p Frobenius expansion of (p + u)(p^2 + u^2)(p^4 + u^4 - 1),
  - exact embedding degree ord_r(p) == 24 (p^24 == 1, p^12 != 1, p^8 != 1 mod r),
  - exact D = -3 CM norm 4*p - t^2 == 3*y^2 and G1 cofactor h1 * r == p + 1 - t,
  - live elliptic curve E_b : y^2 = x^3 + b over F_p with Hasse unique-multiple
    certification r > 4*sqrt(p) + 4 and unreduced [r]G = O, [r - 1]G = -G.

Emits flat timing-free scalar ECDLP_RESULT_JSON. Finite arithmetic verification
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import sys
import time

# 15 smallest prime-pair BLS24 seeds u == 1 (mod 3) plus 3 >=300-bit seeds
# (including standard 315-bit BLS24-315 u = -0xbfcfffff and 509-bit BLS24-509).
BLS24_SEEDS = (
    ("s00_u_m5", -5),
    ("s01_u_10", 10),
    ("s02_u_46", 46),
    ("s03_u_49", 49),
    ("s04_u_m68", -68),
    ("s05_u_m110", -110),
    ("s06_u_175", 175),
    ("s07_u_238", 238),
    ("s08_u_259", 259),
    ("s09_u_m332", -332),
    ("s10_u_643", 643),
    ("s11_u_661", 661),
    ("s12_u_799", 799),
    ("s13_u_1135", 1135),
    ("s14_u_m1193", -1193),
    ("bls24_315", -0xBFCFFFFF),
    ("bls24_319", -0xFFFFE3B4),
    ("bls24_509", -0x7FFFFFFFFE839),
)

MR_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
    31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
)


def is_probable_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, p):
    """Unreduced binary double-and-add (never reduces k modulo r)."""
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    res = None
    cur = P
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return res


def find_g1_curve_and_generator(p, r, h1):
    """Find smallest b >= 1 where E_b: y^2 = x^3 + b has a point G of exact order r."""
    for b in range(1, 100):
        for x in range(1, 30):
            rhs = (x * x % p * x + b) % p
            y = sqrt_mod(rhs, p)
            if y is None or y == 0:
                continue
            P = (x, y)
            G = ec_mul_unreduced(h1, P, p)
            if G is None:
                continue
            if ec_mul_unreduced(r, G, p) is None:
                negG = (G[0], (-G[1]) % p)
                if ec_mul_unreduced(r - 1, G, p) == negG:
                    return b, G
            else:
                break
    return None, None


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task": "T-8880",
        "theorem": "ECDLP.R414J0.H1",
        "seeds_total": len(BLS24_SEEDS),
        "seeds_ge_300_bits": 0,
        "seeds_ge_500_bits": 0,
        "primality_pairs_ok": 0,
        "cleared_hht_ok": 0,
        "exact_div_ok": 0,
        "unscaled_k_quotient_ok": 0,
        "base_p_expansion_ok": 0,
        "embedding_deg_24_ok": 0,
        "cm_norm_ok": 0,
        "g1_order_certified_ok": 0,
        "max_p_bits": 0,
        "max_r_bits": 0,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| seed | u | p_bits | r_bits | b | cleared | exact_div | k=24 | CM | G1 [r]G=O |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---|---|---|---|---|",
        file=sys.stderr,
    )

    for label, u in BLS24_SEEDS:
        u_mod3_ok = (u % 3 == 1)
        k_param = (u - 1) // 3
        r = u ** 8 - u ** 4 + 1
        p_num = (u - 1) ** 2 * r
        p_div3_ok = (p_num % 3 == 0)
        p = p_num // 3 + u
        t = u + 1
        h1_num = (u - 1) ** 2
        h1_ok = (h1_num % 3 == 0)
        h1 = h1_num // 3
        y_num = (u - 1) * (2 * u ** 4 - 1)
        y_ok = (y_num % 3 == 0)
        y = y_num // 3

        p_bits = p.bit_length()
        r_bits = r.bit_length()
        if p_bits >= 300:
            out["seeds_ge_300_bits"] += 1
        if p_bits >= 500:
            out["seeds_ge_500_bits"] += 1
        if p_bits > out["max_p_bits"]:
            out["max_p_bits"] = p_bits
        if r_bits > out["max_r_bits"]:
            out["max_r_bits"] = r_bits

        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        pair_prime_ok = (u_mod3_ok and p_div3_ok and p_prime and r_prime)
        if pair_prime_ok:
            out["primality_pairs_ok"] += 1

        # Cleared and exact HHT hard-part factorization
        phi24_p = p ** 8 - p ** 4 + 1
        prod = (p + u) * (p ** 2 + u ** 2) * (p ** 4 + u ** 4 - 1)
        hht_num = (u - 1) ** 2 * prod + 3
        cleared_ok = (3 * phi24_p == r * hht_num)
        if cleared_ok:
            out["cleared_hht_ok"] += 1

        exact_div_ok = (
            hht_num % 3 == 0
            and phi24_p % r == 0
            and (phi24_p // r) == (hht_num // 3)
        )
        if exact_div_ok:
            out["exact_div_ok"] += 1

        unscaled_q = 3 * k_param * k_param * prod + 1
        unscaled_ok = (phi24_p == r * unscaled_q and (hht_num // 3) == unscaled_q)
        if unscaled_ok:
            out["unscaled_k_quotient_ok"] += 1

        # Explicit base-p Frobenius expansion
        u4m1 = u ** 4 - 1
        base_p_poly = (
            p ** 7
            + u * p ** 6
            + (u ** 2) * p ** 5
            + (u ** 3) * p ** 4
            + u4m1 * p ** 3
            + u * u4m1 * p ** 2
            + (u ** 2) * u4m1 * p
            + (u ** 3) * u4m1
        )
        base_p_ok = (prod == base_p_poly)
        if base_p_ok:
            out["base_p_expansion_ok"] += 1

        # Exact embedding degree k = ord_r(p) == 24
        emb24_ok = (
            pow(p % r, 24, r) == 1
            and pow(p % r, 12, r) != 1
            and pow(p % r, 8, r) != 1
        )
        if emb24_ok:
            out["embedding_deg_24_ok"] += 1

        # D = -3 CM norm and G1 cofactor
        cm_ok = (
            h1_ok
            and y_ok
            and (h1 * r == p + 1 - t)
            and (4 * p - t * t == 3 * y * y)
            and (4 * (3 * p) - 3 * t * t == y_num * y_num)
        )
        if cm_ok:
            out["cm_norm_ok"] += 1

        # Live G1 curve certification (Hasse unique multiple + unreduced [r]G = O)
        hasse_unique_ok = (r > 4 * math.isqrt(p) + 4)
        b_found, G = find_g1_curve_and_generator(p, r, h1)
        g1_ok = (
            hasse_unique_ok
            and b_found is not None
            and G is not None
            and ((G[1] * G[1] - (G[0] ** 3 + b_found)) % p == 0)
        )
        if g1_ok:
            out["g1_order_certified_ok"] += 1

        row_ok = all([
            pair_prime_ok,
            cleared_ok,
            exact_div_ok,
            unscaled_ok,
            base_p_ok,
            emb24_ok,
            cm_ok,
            g1_ok,
        ])
        if not row_ok:
            violations += 1

        if label in ("s00_u_m5", "s01_u_10", "bls24_315", "bls24_319", "bls24_509"):
            out[f"{label}_u_str"] = str(u)
            out[f"{label}_p_bits"] = p_bits
            out[f"{label}_r_bits"] = r_bits
            out[f"{label}_b"] = b_found if b_found is not None else -1
            out[f"{label}_ok"] = row_ok
            if label == "bls24_315":
                out["bls24_315_p_hex"] = hex(p)
                out["bls24_315_r_hex"] = hex(r)
            elif label == "bls24_509":
                out["bls24_509_p_hex"] = hex(p)
                out["bls24_509_r_hex"] = hex(r)

        print(
            f"| {label} | {u} | {p_bits} | {r_bits} | {b_found} | "
            f"{cleared_ok} | {exact_div_ok} | {emb24_ok} | {cm_ok} | {g1_ok} |",
            file=sys.stderr,
        )

    n = len(BLS24_SEEDS)
    all_ok = (
        violations == 0
        and out["primality_pairs_ok"] == n
        and out["cleared_hht_ok"] == n
        and out["exact_div_ok"] == n
        and out["unscaled_k_quotient_ok"] == n
        and out["base_p_expansion_ok"] == n
        and out["embedding_deg_24_ok"] == n
        and out["cm_norm_ok"] == n
        and out["g1_order_certified_ok"] == n
        and out["seeds_ge_300_bits"] >= 3
        and out["max_p_bits"] >= 500
    )
    out["violations"] = violations
    out["all_checks_ok"] = all_ok
    out["ok"] = all_ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8880 verification in {elapsed:.3f}s; "
        f"seeds={n} ({out['seeds_ge_300_bits']} >=300-bit, max_p_bits={out['max_p_bits']}); "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
