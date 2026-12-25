#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8898 (ECDLP.R416J0.H3):
Unconditional KSS18 mod-21 integrality and u = 7 (mod 21) obstruction.

Definitions over integers:
  r343(u) = u^6 + 37 u^3 + 343
  t7(u)   = u^4 + 16 u + 7
  p21(u)  = u^8 + 5 u^7 + 7 u^6 + 37 u^5 + 188 u^4 + 259 u^3
            + 343 u^2 + 1763 u + 2401

Verifies all 2,001 integers u in [-1000, 1000] across all 21 residue
classes mod 21:
  - 343 | r343(u) <-> 7 | u and 7 | t7(u) <-> 7 | u;
  - for u = 7k, 21 | p21(7k) <-> k % 3 in {1,2} <-> u % 21 in {7,14};
  - at u = 21m + 7: 3 | p21(u)/21 and 3 | r343(u)/343;
  - at u = 21m + 14: (p21(u)/21) % 3 = 1, (r343(u)/343) % 3 = 1, and
    3 | (u^2 + 5u + 7).
Also verifies 15 explicit prime-pair KSS18 seeds u = 14 (mod 21): exact
formulas p = p21(u)/21, r = r343(u)/343, t = t7(u)/7, cofactor
h1 = 49(u^2+5u+7)/3 exact integer with h1*r = p+1-t, r % 3 = 1, and
strong probable-prime checks on p and r using fixed Miller-Rabin bases.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic experiment only; no ECDLP complexity or security claim.
"""
import json
import sys
import time

SEEDS_U = (
    3584, 29834, 34958, 71414, 72464,
    90230, 91952, 111986, 123746, 135170,
    148190, 173012, 174608, 194852, 196070,
)
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def kss_r(u):
    return u ** 6 + 37 * u ** 3 + 343


def kss_t(u):
    return u ** 4 + 16 * u + 7


def kss_p(u):
    return (u ** 8 + 5 * u ** 7 + 7 * u ** 6 + 37 * u ** 5 +
            188 * u ** 4 + 259 * u ** 3 + 343 * u ** 2 + 1763 * u + 2401)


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
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main():
    t0 = time.perf_counter()
    violations = 0

    class_count = [0] * 21
    class_ok = [True] * 21
    checked = 0
    r343_iff_ok = 0
    t7_iff_ok = 0
    p21_7k_iff_ok = 0
    mod21_equiv_ok = 0
    class7_obstruction_ok = 0
    class14_unique_ok = 0
    class14_cofactor_ok = 0

    for u in range(-1000, 1001):
        checked += 1
        res = u % 21
        class_count[res] += 1
        r = kss_r(u)
        t = kss_t(u)
        p = kss_p(u)
        ok = True

        c_r = ((r % 343 == 0) == (u % 7 == 0))
        if c_r:
            r343_iff_ok += 1
        else:
            ok = False
        c_t = ((t % 7 == 0) == (u % 7 == 0))
        if c_t:
            t7_iff_ok += 1
        else:
            ok = False

        if u % 7 == 0:
            k = u // 7
            k_in = (k % 3 == 1 or k % 3 == 2)
            c_p = ((p % 21 == 0) == k_in)
            c_eq = (((u % 21 == 7) or (u % 21 == 14)) == k_in)
            if c_p:
                p21_7k_iff_ok += 1
            else:
                ok = False
            if c_eq:
                mod21_equiv_ok += 1
            else:
                ok = False

        if res == 7:
            c7 = (
                p % 21 == 0
                and r % 343 == 0
                and (p // 21) % 3 == 0
                and (r // 343) % 3 == 0
            )
            if c7:
                class7_obstruction_ok += 1
            else:
                ok = False

        if res == 14:
            c14 = (
                p % 21 == 0
                and r % 343 == 0
                and (p // 21) % 3 == 1
                and (r // 343) % 3 == 1
            )
            if c14:
                class14_unique_ok += 1
            else:
                ok = False
            c14c = ((u * u + 5 * u + 7) % 3 == 0)
            if c14c:
                class14_cofactor_ok += 1
            else:
                ok = False

        if not ok:
            violations += 1
            class_ok[res] = False

    # Verify explicit prime-pair KSS18 seeds (u = 14 mod 21).
    seeds_total = len(SEEDS_U)
    seeds_u_mod21_ok = 0
    seeds_formula_ok = 0
    seeds_p_probable_prime_ok = 0
    seeds_r_probable_prime_ok = 0
    seeds_integrality_ok = 0
    seeds_r_mod3_ok = 0
    seals_bits = []
    for u in SEEDS_U:
        p21 = kss_p(u)
        r343 = kss_r(u)
        t7 = kss_t(u)
        if u % 21 == 14:
            seeds_u_mod21_ok += 1
        if p21 % 21 == 0 and r343 % 343 == 0 and t7 % 7 == 0:
            seeds_formula_ok += 1
            p = p21 // 21
            r = r343 // 343
            t = t7 // 7
            seals_bits.append(p.bit_length())
            if is_probable_prime(p):
                seeds_p_probable_prime_ok += 1
            if is_probable_prime(r):
                seeds_r_probable_prime_ok += 1
            num = u * u + 5 * u + 7
            if num % 3 == 0:
                h1 = 49 * (num // 3)
                if h1 * r == p + 1 - t:
                    seeds_integrality_ok += 1
            if r % 3 == 1:
                seeds_r_mod3_ok += 1
        else:
            violations += 1

    expected_range = 2001
    supported = (
        violations == 0
        and checked == expected_range
        and all(c > 0 for c in class_count)
        and all(class_ok)
        and r343_iff_ok == expected_range
        and t7_iff_ok == expected_range
        and p21_7k_iff_ok == sum(
            1 for u in range(-1000, 1001) if u % 7 == 0
        )
        and mod21_equiv_ok == p21_7k_iff_ok
        and class7_obstruction_ok == class_count[7]
        and class14_unique_ok == class_count[14]
        and class14_cofactor_ok == class_count[14]
        and seeds_total >= 15
        and seeds_u_mod21_ok == seeds_total
        and seeds_formula_ok == seeds_total
        and seeds_p_probable_prime_ok == seeds_total
        and seeds_r_probable_prime_ok == seeds_total
        and seeds_integrality_ok == seeds_total
        and seeds_r_mod3_ok == seeds_total
    )
    out = {
        "task": "T-8898",
        "theorem": "ECDLP.R416J0.H3",
        "range_min": -1000,
        "range_max": 1000,
        "range_checked": checked,
        "classes_total": 21,
        "classes_nonempty_count": sum(1 for c in class_count if c > 0),
        "classes_all_ok": all(class_ok),
        "r343_343_iff_ok": r343_iff_ok,
        "t7_7_iff_ok": t7_iff_ok,
        "p21_7k_dvd_iff_count": p21_7k_iff_ok,
        "p21_7k_mod21_equiv_count": mod21_equiv_ok,
        "class7_obstruction_ok": class7_obstruction_ok,
        "class14_unique_ok": class14_unique_ok,
        "class14_cofactor_ok": class14_cofactor_ok,
        "seeds_total": seeds_total,
        "seeds_u_14mod21_ok": seeds_u_mod21_ok,
        "seeds_formula_ok": seeds_formula_ok,
        "seeds_p_probable_prime_ok": seeds_p_probable_prime_ok,
        "seeds_r_probable_prime_ok": seeds_r_probable_prime_ok,
        "seeds_exact_integrality_ok": seeds_integrality_ok,
        "seeds_r_mod3_eq_1_ok": seeds_r_mod3_ok,
        "seeds_p_bits_min": min(seals_bits) if seals_bits else 0,
        "seeds_p_bits_max": max(seals_bits) if seals_bits else 0,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    for res in range(21):
        out[f"class_{res}_count"] = class_count[res]
        out[f"class_{res}_ok"] = class_ok[res]

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8898 verification in {elapsed:.3f}s; "
        f"range={checked}, classes nonempty="
        f"{sum(1 for c in class_count if c > 0)}/21, "
        f"class7_ok={class7_obstruction_ok}/{class_count[7]}, "
        f"class14_ok={class14_unique_ok}/{class_count[14]}, "
        f"seeds={seeds_integrality_ok}/{seeds_total}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
