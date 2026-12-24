#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8399 (ECDLP.R404J0.H3):
p_secp mod 12 = 7, folding divisibility, and pseudo-Mersenne CM criterion 3|c.

For k in {64, 96, 128}, enumerates c = 1..2000 for p = 2^(2k) - c and tests
probable primality (20-base Miller-Rabin).  Verifies:
  - p = 2^(2k) - c exact representation;
  - for every found prime p with p ≡ 1 (mod 3) (the j=0 ordinary CM case),
    3 divides c;
  - also records total prime counts and p≡1 mod3 counts per k;
  - verifies the algebraic criterion at p_secp: p_secp mod 12 = 7 and
    p_secp | (2^260 - 16*c_secp).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json

KS = (64, 96, 128)
C_LO = 1
C_HI = 2000
C_SECP = (1 << 32) + 977
P_SECP = (1 << 256) - C_SECP
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main():
    violations = 0
    out = {
        "task_id": "T-8399",
        "theorem": "ECDLP.R404J0.H3",
        "ks_tested_str": ",".join(str(k) for k in KS),
        "c_range_lo": C_LO,
        "c_range_hi": C_HI,
        "secp_p_mod12": P_SECP % 12,
        "secp_p_divides_2pow260_minus_16c_ok": (( (1 << 260) - 16 * C_SECP) % P_SECP == 0),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    if out["secp_p_mod12"] != 7 or not out["secp_p_divides_2pow260_minus_16c_ok"]:
        violations += 1
    total_primes = 0
    total_p1 = 0
    total_p1_div3 = 0
    for k in KS:
        n = 1 << (2 * k)
        primes = 0
        p1 = 0
        p1_bad = 0
        p2 = 0
        for c in range(C_LO, C_HI + 1):
            p = n - c
            if not is_probable_prime(p):
                continue
            primes += 1
            total_primes += 1
            if p % 3 == 1:
                p1 += 1
                total_p1 += 1
                if c % 3 == 0:
                    p1_bad += 0
                    total_p1_div3 += 1
                else:
                    p1_bad += 1
                    violations += 1
            elif p % 3 == 2:
                p2 += 1
            else:
                violations += 1
        out[f"k{k}_candidates_tested"] = C_HI - C_LO + 1
        out[f"k{k}_primes_found"] = primes
        out[f"k{k}_p1mod3_count"] = p1
        out[f"k{k}_p1mod3_all_c_div3_ok"] = (p1 > 0 and p1_bad == 0)
        out[f"k{k}_p2mod3_count"] = p2
        if primes == 0 or p1 == 0 or p1_bad != 0:
            violations += 1
    out["primes_found_total"] = total_primes
    out["p1mod3_total"] = total_p1
    out["p1mod3_c_div3_ok_total"] = total_p1_div3
    out["all_j0_p1mod3_primes_have_3_dividing_c"] = (
        total_p1 > 0 and total_p1_div3 == total_p1
    )
    out["violations"] = violations
    out["ok"] = violations == 0 and out["all_j0_p1mod3_primes_have_3_dividing_c"]
    print("T-8399 pseudo-Mersenne j=0 CM criterion verifier: k=64,96,128 c=1..2000.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
