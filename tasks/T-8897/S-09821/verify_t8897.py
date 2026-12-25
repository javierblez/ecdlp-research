#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8897 (ECDLP.R416J0.H2):
KSS18 cube-Frobenius collapse and cleared Phi_18 hard-part factorization.

Definitions:
  r343(u) = u^6 + 37*u^3 + 343
  p21(u)  = u^8 + 5u^7 + 7u^6 + 37u^5 + 188u^4 + 259u^3 + 343u^2
            + 1763u + 2401
  t7(u)   = u^4 + 16u + 7
  p = p21(u)/21, r = r343(u)/343, t = t7(u)/7 (for u = 14 mod 21),
  A = 7p, B = u(u^3+16),
  Q3(p,u) = (u^2+5u+7)(A^2+A*B+B^2) + 3(u^6+11u^3+18),
  Phi_18(p) = p^6 - p^3 + 1.

For 17 explicit prime-pair KSS18 seeds u = 14 (mod 21), including
316-bit and 348-bit base-field primes, verifies:
  - integer formulas and exact KSS18 cofactor/trace integrality;
  - fixed-base Miller-Rabin probable primality of p and r;
  - p^3 == -(u^3+18) (mod r);
  - exact integer division Phi_18(p)/r =
      (Q3(p,u)(p^3-u^3-19)+1029)/3;
  - exact embedding degree ord_r(p) = 18 (p^18=1, p^9!=1, p^6!=1 mod r).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEEDS = (
    3584, 29834, 34958, 71414, 72464, 90230, 91952, 111986,
    123746, 135170, 148190, 173012, 174608, 194852, 196070,
    1099511786996, -17592185904202,
)
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
            43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)


def r343(u):
    return u ** 6 + 37 * u ** 3 + 343


def p21(u):
    return (u ** 8 + 5 * u ** 7 + 7 * u ** 6 + 37 * u ** 5 +
            188 * u ** 4 + 259 * u ** 3 + 343 * u ** 2 +
            1763 * u + 2401)


def t7(u):
    return u ** 4 + 16 * u + 7


def is_probable_prime(n):
    if n < 2:
        return False
    for b in MR_BASES:
        if n == b:
            return True
        if n % b == 0:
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


def q3_value(p, u):
    A = 7 * p
    B = u * (u ** 3 + 16)
    return ((u * u + 5 * u + 7) * (A * A + A * B + B * B)
            + 3 * (u ** 6 + 11 * u ** 3 + 18))


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8897",
        "theorem": "ECDLP.R416J0.H2",
        "seeds_total": len(SEEDS),
        "u_mod21_14_ok": 0,
        "formula_integrality_ok": 0,
        "p_probable_prime_ok": 0,
        "r_probable_prime_ok": 0,
        "p3_congruence_ok": 0,
        "phi18_division_ok": 0,
        "embedding_order18_ok": 0,
        "trace_cofactor_integrality_ok": 0,
        "seeds_ge_300_bits": 0,
        "p_bits_min": 10 ** 9,
        "p_bits_max": 0,
        "r_bits_min": 10 ** 9,
        "r_bits_max": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| # | u | u mod21 | p bits | r bits | p prime | r prime | "
        "p^3 congr | Phi18/r exact | ord_r(p)=18 | ok |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---|---|---|---|---|---|",
        file=sys.stderr,
    )
    rows = []
    for idx, u in enumerate(SEEDS):
        u14 = (u % 21 == 14)
        r343_val = r343(u)
        p21_val = p21(u)
        t7_val = t7(u)
        div_ok = (r343_val % 343 == 0 and p21_val % 21 == 0
                  and t7_val % 7 == 0)
        if not (u14 and div_ok):
            violations += 1
            rows.append((idx, u, u % 21, 0, 0, False, False,
                         False, False, False, False))
            continue
        p = p21_val // 21
        r = r343_val // 343
        t = t7_val // 7
        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        # Trace/cofactor integrality h1*r = p+1-t, h1 = 49(u^2+5u+7)/3.
        num = u * u + 5 * u + 7
        trace_int_ok = (num % 3 == 0 and
                        (49 * (num // 3)) * r == p + 1 - t)
        # Cube-Frobenius congruence p^3 == -(u^3+18) mod r.
        p3_mod = pow(p, 3, r)
        u3_mod = pow(u, 3, r)
        p3_cong_ok = ((p3_mod + u3_mod + 18) % r == 0)
        # Cleared Phi_18 hard-part exact division.
        phi18 = p ** 6 - p ** 3 + 1
        q3v = q3_value(p, u)
        num_hard = q3v * (p ** 3 - u ** 3 - 19) + 1029
        hard_int_ok = (num_hard % 3 == 0)
        rhs_hard = num_hard // 3 if hard_int_ok else -1
        phi_division_ok = (hard_int_ok and phi18 == r * rhs_hard
                           and phi18 % r == 0)
        # Exact embedding degree ord_r(p) = 18.
        emb_ok = (pow(p, 18, r) == 1 and
                  pow(p, 9, r) != 1 and
                  pow(p, 6, r) != 1)
        pbits = p.bit_length()
        rbits = r.bit_length()
        ok = (u14 and div_ok and p_prime and r_prime and trace_int_ok
              and p3_cong_ok and phi_division_ok and emb_ok)
        if not ok:
            violations += 1
        out["u_mod21_14_ok"] += int(u14)
        out["formula_integrality_ok"] += int(div_ok)
        out["p_probable_prime_ok"] += int(p_prime)
        out["r_probable_prime_ok"] += int(r_prime)
        out["p3_congruence_ok"] += int(p3_cong_ok)
        out["phi18_division_ok"] += int(phi_division_ok)
        out["embedding_order18_ok"] += int(emb_ok)
        out["trace_cofactor_integrality_ok"] += int(trace_int_ok)
        out["seeds_ge_300_bits"] += int(pbits >= 300)
        out["p_bits_min"] = min(out["p_bits_min"], pbits)
        out["p_bits_max"] = max(out["p_bits_max"], pbits)
        out["r_bits_min"] = min(out["r_bits_min"], rbits)
        out["r_bits_max"] = max(out["r_bits_max"], rbits)
        rows.append((idx, u, u % 21, pbits, rbits, p_prime, r_prime,
                     p3_cong_ok, phi_division_ok, emb_ok, ok))
        print(
            f"| {idx} | {u} | {u % 21} | {pbits} | {rbits} | "
            f"{p_prime} | {r_prime} | {p3_cong_ok} | "
            f"{phi_division_ok} | {emb_ok} | {ok} |",
            file=sys.stderr,
        )

    all_ok = (violations == 0
              and out["u_mod21_14_ok"] == len(SEEDS)
              and out["formula_integrality_ok"] == len(SEEDS)
              and out["p_probable_prime_ok"] == len(SEEDS)
              and out["r_probable_prime_ok"] == len(SEEDS)
              and out["p3_congruence_ok"] == len(SEEDS)
              and out["phi18_division_ok"] == len(SEEDS)
              and out["embedding_order18_ok"] == len(SEEDS)
              and out["trace_cofactor_integrality_ok"] == len(SEEDS)
              and out["seeds_ge_300_bits"] >= 2)
    out.update({
        "all_seeds_ok": all_ok,
        "violations": violations,
        "ok": all_ok,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "computation_ok": violations == 0,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8897 verification in {elapsed:.3f}s; "
        f"seeds={len(SEEDS)}, p_bits={out['p_bits_min']}.."
        f"{out['p_bits_max']}, r_bits={out['r_bits_min']}.."
        f"{out['r_bits_max']}, seeds_ge_300={out['seeds_ge_300_bits']}, "
        f"p3={out['p3_congruence_ok']}/{len(SEEDS)}, "
        f"phi18={out['phi18_division_ok']}/{len(SEEDS)}, "
        f"embedding18={out['embedding_order18_ok']}/{len(SEEDS)}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if out["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
