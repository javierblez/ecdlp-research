#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9137 (ECDLP.R391.H2):
complete Edwards j-invariant j(E_d) = 16*(d^2+14d+1)^3/(d(1-d)^4),
d -> 1/d invariance, and agreement with short-Weierstrass j-invariant
across Ed448 and 10 small prime Edwards curves.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEED_NOTE = "deterministic"
SMALL_PRIMES = (1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061)
ED448_P = (1 << 448) - (1 << 224) - 1
ED448_D = (-39081) % ED448_P


def is_prime_trial(n):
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


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
             47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def edwards_j(d, p):
    num = 16 * pow((d * d + 14 * d + 1) % p, 3, p) % p
    den = d * pow((1 - d) % p, 4, p) % p
    if den == 0:
        return None
    return num * pow(den, -1, p) % p


def short_weierstrass_j_from_A(A, p):
    """j of Montgomery y^2 = x^3 + A x^2 + x via short Weierstrass shift."""
    inv3 = pow(3, -1, p)
    a4 = (1 - A * A * inv3) % p
    a6 = (2 * pow(A, 3, p) * pow(27, -1, p) - A * inv3) % p
    disc = (4 * pow(a4, 3, p) + 27 * a6 * a6) % p
    if disc == 0:
        return None
    return 1728 * 4 % p * pow(a4, 3, p) % p * pow(disc, -1, p) % p


def mont_j_from_A(A, p):
    num = 256 * pow((A * A - 3) % p, 3, p) % p
    den = (A * A - 4) % p
    if den == 0:
        return None
    return num * pow(den, -1, p) % p


def main():
    t0 = time.perf_counter()
    violations = 0
    # Ed448
    ed_p_ok = (ED448_P == (1 << 448) - (1 << 224) - 1 and
               is_probable_prime(ED448_P))
    ed_d_ok = (ED448_D == (-39081) % ED448_P and
               legendre(ED448_D, ED448_P) == -1)
    d_inv = pow(ED448_D, -1, ED448_P)
    ed_j = edwards_j(ED448_D, ED448_P)
    ed_j_inv = edwards_j(d_inv, ED448_P)
    A_ed = 2 * (1 + ED448_D) % ED448_P * pow((1 - ED448_D) % ED448_P,
                                            -1, ED448_P) % ED448_P
    ed_j_mont = mont_j_from_A(A_ed, ED448_P)
    ed_j_short = short_weierstrass_j_from_A(A_ed, ED448_P)
    ed_sym_ok = (ed_j is not None and ed_j == ed_j_inv)
    ed_agree_ok = (ed_j == ed_j_mont == ed_j_short)
    if not (ed_p_ok and ed_d_ok and ed_sym_ok and ed_agree_ok):
        violations += 1

    out = {
        "task_id": "T-9137",
        "ed448_p_prime_ok": ed_p_ok,
        "ed448_d_valid_nonsquare_ok": ed_d_ok,
        "ed448_symmetry_ok": ed_sym_ok,
        "ed448_j_agreement_ok": ed_agree_ok,
        "ed448_p": str(ED448_P),
        "ed448_d": str(ED448_D),
        "ed448_j": str(ed_j),
        "ed448_j_inv": str(ed_j_inv),
        "ed448_j_short": str(ed_j_short),
        "small_curves_total": len(SMALL_PRIMES),
        "all_small_primes_ok": True,
        "all_small_symmetry_ok": True,
        "all_small_j_agreement_ok": True,
        "all_small_nonsingular_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print("| p | d | j(E_d) | j(E_1/d) | j_short | sym | agree |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---|---|", file=sys.stderr)

    for idx, p in enumerate(SMALL_PRIMES):
        prime_ok = is_prime_trial(p)
        # Choose smallest nonsquare d >= 2 (so Edwards is complete).
        d = 2
        while d < p and legendre(d, p) != -1:
            d += 1
        d_ok = (d < p and legendre(d, p) == -1 and d != 1)
        nonsing = (d != 0 and d != 1)
        d_inv = pow(d, -1, p)
        j_ed = edwards_j(d, p)
        j_inv = edwards_j(d_inv, p)
        A = 2 * (1 + d) % p * pow((1 - d) % p, -1, p) % p
        j_mont = mont_j_from_A(A, p)
        j_short = short_weierstrass_j_from_A(A, p)
        sym_ok = (j_ed is not None and j_ed == j_inv)
        agree_ok = (j_ed == j_mont == j_short)
        local_ok = prime_ok and d_ok and nonsing and sym_ok and agree_ok
        if not local_ok:
            violations += 1
        out["all_small_primes_ok"] &= prime_ok
        out["all_small_nonsingular_ok"] &= nonsing
        out["all_small_symmetry_ok"] &= sym_ok
        out["all_small_j_agreement_ok"] &= agree_ok
        out.update({
            f"p{idx}": p,
            f"d{idx}": d,
            f"j_ed{idx}": j_ed,
            f"j_inv{idx}": j_inv,
            f"j_short{idx}": j_short,
            f"sym_ok{idx}": sym_ok,
            f"agree_ok{idx}": agree_ok,
            f"ok{idx}": local_ok,
        })
        print(f"| {p} | {d} | {j_ed} | {j_inv} | {j_short} | "
              f"{sym_ok} | {agree_ok} |", file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_small_primes_ok"]
        and out["all_small_nonsingular_ok"]
        and out["all_small_symmetry_ok"]
        and out["all_small_j_agreement_ok"]
        and ed_p_ok and ed_d_ok and ed_sym_ok and ed_agree_ok
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9137 in {elapsed:.3f}s; Ed448 sym/agree="
        f"{ed_sym_ok}/{ed_agree_ok}; small={len(SMALL_PRIMES)}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
