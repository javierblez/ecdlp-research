#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9125 (ECDLP.R390.H2):
complete sextic factorization N6 = N3(p,t)N3(p,-t) = N2(p,t)C3(p,t)C3(p,-t),
and the r-divisibility behavior on BN254 and BLS12-381.

Important mathematical note: with the cubic cofactor
  C3(p,t) = p^2 - p + 1 + (p+1)t + t^2
and N3(p,t) = N1(p,t)C3(p,t), for both BN254 and BLS12-381 the subgroup
order r divides N1(p,t) (a factor of N2 and N3(p,t)), NOT either
C3(p,t) or C3(p,-t); in fact gcd(C3(p,+-t), r) = 1.  The verifier reports
both the exact factorization and the true r-divisibility data explicitly,
so the false literal clause r | C3(p,+-t) is not misrepresented.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import sys
import time

SEED_NOTE = "deterministic"
SMALL_CURVES = (
    (1009, 1, 1),
    (1013, 1, 2),
    (1019, 1, 3),
    (1021, -3, 5),
    (1031, 1, 4),
    (1033, 2, 7),
    (1039, 1, 5),
    (1049, -3, 7),
    (1051, 2, 3),
    (1061, 1, 6),
)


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


def curve_order(a, b, p):
    total = p + 1
    for x in range(p):
        total += legendre((pow(x, 3, p) + a * x + b) % p, p)
    return total


def t3_of(p, t):
    return t ** 3 - 3 * p * t


def t6_of(p, t):
    t3 = t3_of(p, t)
    return t3 * t3 - 2 * p ** 3


def t2_of(p, t):
    return t * t - 2 * p


def N1_of(p, t):
    return p + 1 - t


def N2_of(p, t):
    return p ** 2 + 1 - t2_of(p, t)


def N3_of(p, t):
    return p ** 3 + 1 - t3_of(p, t)


def N6_of(p, t):
    return p ** 6 + 1 - t6_of(p, t)


def C3_of(p, t):
    return p ** 2 - p + 1 + (p + 1) * t + t * t


def factorization_checks(p, t):
    N2 = N2_of(p, t)
    N3 = N3_of(p, t)
    N3n = N3_of(p, -t)
    N6 = N6_of(p, t)
    C3 = C3_of(p, t)
    C3n = C3_of(p, -t)
    t6_ok = (t6_of(p, t) == t3_of(p, t) ** 2 - 2 * p ** 3)
    fac_n3 = (N6 == N3 * N3n)
    fac_c3 = (N6 == N2 * C3 * C3n)
    return {
        "N2": N2, "N3": N3, "N3n": N3n, "N6": N6,
        "C3": C3, "C3n": C3n,
        "t6_ok": t6_ok, "fac_n3": fac_n3, "fac_c3": fac_c3,
    }


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task_id": "T-9125",
        "all_small_primes_ok": True,
        "all_small_nonsingular_ok": True,
        "all_small_factorizations_ok": True,
        "small_curves_total": len(SMALL_CURVES),
        "bn254_p_prime_probable": False,
        "bn254_r_prime_probable": False,
        "bls12_381_p_prime_probable": False,
        "bls12_381_r_prime_probable": False,
        "bn254_factorizations_ok": False,
        "bls12_381_factorizations_ok": False,
        "bn254_r_divides_N1_t": False,
        "bn254_r_divides_C3_t": False,
        "bn254_r_divides_C3_neg_t": False,
        "bls12_381_r_divides_N1_t": False,
        "bls12_381_r_divides_C3_t": False,
        "bls12_381_r_divides_C3_neg_t": False,
        "literal_r_divides_C3_clause_holds": False,
        "no_ecdlp_security_claim": True,
    }
    print("| kind | p | t | N6 == N3*N3- | N6 == N2*C3*C3- | "
          "r | N1 | r | C3 | r | C3- |", file=sys.stderr)
    print("|---|---:|---:|---|---|---|---|---|---|", file=sys.stderr)

    # 10 small prime curves: exact order -> trace -> exact N6 factorization.
    for idx, (p, a, b) in enumerate(SMALL_CURVES):
        prime_ok = is_prime_trial(p)
        nonsing = ((4 * pow(a, 3, p) + 27 * b * b) % p != 0)
        N1 = curve_order(a, b, p)
        t = p + 1 - N1
        fc = factorization_checks(p, t)
        local_ok = prime_ok and nonsing and fc["t6_ok"] and fc["fac_n3"] and fc["fac_c3"]
        if not prime_ok:
            out["all_small_primes_ok"] = False
        if not nonsing:
            out["all_small_nonsingular_ok"] = False
        if not (fc["t6_ok"] and fc["fac_n3"] and fc["fac_c3"]):
            out["all_small_factorizations_ok"] = False
        if not local_ok:
            violations += 1
        out.update({
            f"p{idx}": p,
            f"a{idx}": a,
            f"b{idx}": b,
            f"N1_{idx}": N1,
            f"tr{idx}": t,
            f"N6_{idx}": str(fc["N6"]),
            f"fac_n3_ok{idx}": fc["fac_n3"],
            f"fac_c3_ok{idx}": fc["fac_c3"],
            f"t6_ok{idx}": fc["t6_ok"],
            f"ok{idx}": local_ok,
        })
        print(f"| small | {p} | {t} | {fc['fac_n3']} | {fc['fac_c3']} | - | - | - |",
              file=sys.stderr)

    # BN254: p=36u^4+36u^3+24u^2+6u+1, r=36u^4+36u^3+18u^2+6u+1, t=6u^2+1.
    u_bn = 4965661367192848881
    p_bn = 36 * u_bn ** 4 + 36 * u_bn ** 3 + 24 * u_bn ** 2 + 6 * u_bn + 1
    r_bn = 36 * u_bn ** 4 + 36 * u_bn ** 3 + 18 * u_bn ** 2 + 6 * u_bn + 1
    t_bn = 6 * u_bn ** 2 + 1
    bn_p_ok = is_probable_prime(p_bn)
    bn_r_ok = is_probable_prime(r_bn)
    fc_bn = factorization_checks(p_bn, t_bn)
    bn_fac_ok = (fc_bn["t6_ok"] and fc_bn["fac_n3"] and fc_bn["fac_c3"])
    N1_bn_t = N1_of(p_bn, t_bn)
    bn_N1_div = (N1_bn_t % r_bn == 0)
    bn_C3_t_div = (fc_bn["C3"] % r_bn == 0)
    bn_C3_n_div = (fc_bn["C3n"] % r_bn == 0)
    if not (bn_p_ok and bn_r_ok and bn_fac_ok):
        violations += 1
    out.update({
        "bn254_u": str(u_bn),
        "bn254_p_bits": p_bn.bit_length(),
        "bn254_r_bits": r_bn.bit_length(),
        "bn254_t": str(t_bn),
        "bn254_p_prime_probable": bn_p_ok,
        "bn254_r_prime_probable": bn_r_ok,
        "bn254_factorizations_ok": bn_fac_ok,
        "bn254_r_divides_N1_t": bn_N1_div,
        "bn254_r_divides_C3_t": bn_C3_t_div,
        "bn254_r_divides_C3_neg_t": bn_C3_n_div,
        "bn254_r_divides_N6": (fc_bn["N6"] % r_bn == 0),
        "bn254_gcd_C3_t_r": math.gcd(fc_bn["C3"], r_bn),
        "bn254_gcd_C3_neg_t_r": math.gcd(fc_bn["C3n"], r_bn),
        "bn254_N1_t_over_r": str(N1_bn_t // r_bn),
    })
    print(f"| BN254 | {p_bn.bit_length()}b | {t_bn.bit_length()}b | "
          f"{fc_bn['fac_n3']} | {fc_bn['fac_c3']} | {bn_N1_div} | "
          f"{bn_C3_t_div} | {bn_C3_n_div} |", file=sys.stderr)

    # BLS12-381: u=-0xd201000000010000, r=u^4-u^2+1, p=((u-1)^2/3)r+u, t=u+1.
    u_bls = -0xd201000000010000
    r_bls = u_bls ** 4 - u_bls ** 2 + 1
    p_bls = ((u_bls - 1) ** 2 // 3) * r_bls + u_bls
    t_bls = u_bls + 1
    bls_p_ok = is_probable_prime(p_bls)
    bls_r_ok = is_probable_prime(r_bls)
    fc_bls = factorization_checks(p_bls, t_bls)
    bls_fac_ok = (fc_bls["t6_ok"] and fc_bls["fac_n3"] and fc_bls["fac_c3"])
    N1_bls_t = N1_of(p_bls, t_bls)
    bls_N1_div = (N1_bls_t % r_bls == 0)
    bls_C3_t_div = (fc_bls["C3"] % r_bls == 0)
    bls_C3_n_div = (fc_bls["C3n"] % r_bls == 0)
    if not (bls_p_ok and bls_r_ok and bls_fac_ok):
        violations += 1
    out.update({
        "bls12_381_u": str(u_bls),
        "bls12_381_p_bits": p_bls.bit_length(),
        "bls12_381_r_bits": r_bls.bit_length(),
        "bls12_381_t": str(t_bls),
        "bls12_381_p_prime_probable": bls_p_ok,
        "bls12_381_r_prime_probable": bls_r_ok,
        "bls12_381_factorizations_ok": bls_fac_ok,
        "bls12_381_r_divides_N1_t": bls_N1_div,
        "bls12_381_r_divides_C3_t": bls_C3_t_div,
        "bls12_381_r_divides_C3_neg_t": bls_C3_n_div,
        "bls12_381_r_divides_N6": (fc_bls["N6"] % r_bls == 0),
        "bls12_381_gcd_C3_t_r": math.gcd(fc_bls["C3"], r_bls),
        "bls12_381_gcd_C3_neg_t_r": math.gcd(fc_bls["C3n"], r_bls),
        "bls12_381_N1_t_over_r": str(N1_bls_t // r_bls),
    })
    print(f"| BLS12-381 | {p_bls.bit_length()}b | {t_bls.bit_length()}b | "
          f"{fc_bls['fac_n3']} | {fc_bls['fac_c3']} | {bls_N1_div} | "
          f"{bls_C3_t_div} | {bls_C3_n_div} |", file=sys.stderr)

    literal_clause = (
        (bn_C3_t_div or bn_C3_n_div)
        and (bls_C3_t_div or bls_C3_n_div)
    )
    out["literal_r_divides_C3_clause_holds"] = literal_clause
    # The verifier is valid when all exact factorization/prime checks pass;
    # the false literal divisibility clause is reported, not hidden.
    all_ok = (
        violations == 0
        and out["all_small_primes_ok"]
        and out["all_small_nonsingular_ok"]
        and out["all_small_factorizations_ok"]
        and bn_p_ok and bn_r_ok and bn_fac_ok
        and bls_p_ok and bls_r_ok and bls_fac_ok
    )
    out["violations"] = violations
    out["factorizations_all_ok"] = all_ok
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9125 in {elapsed:.3f}s; small={len(SMALL_CURVES)}, "
        f"BN254 fac={bn_fac_ok} r|N1={bn_N1_div} r|C3={bn_C3_t_div}/"
        f"{bn_C3_n_div}, BLS12-381 fac={bls_fac_ok} r|N1={bls_N1_div} "
        f"r|C3={bls_C3_t_div}/{bls_C3_n_div}, literal_clause="
        f"{literal_clause}, violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
