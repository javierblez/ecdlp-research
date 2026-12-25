#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9254 (ECDLP.R419J0.H2):
BLS48 Hayashida-Hayasaka-Teruya k=48 hard-part factorization.

For five concrete prime BLS48 parameters u in
{-587, 2470, -3290, -4496, 5479} (u = 1 mod 3), with
  r(u) = u^16 - u^8 + 1,
  P3(u) = (u-1)^2*r(u) + 3*u = 3*p(u),
checks:
  - exact integrality P3(u) = 3*p and pair p, r probable prime
    (trial division + 32-base Miller-Rabin);
  - exact HHT hard-part factorization
      3*(p^16 - p^8 + 1)
        = r * ((u-1)^2*(p+u)*(p^2+u^2)*(p^4+u^4)*(p^8+u^8-1) + 3);
  - exact divisibility r | (p^16 - p^8 + 1), p^48 = 1 mod r, and
    p^d != 1 mod r for all proper divisors d in {1,2,3,4,6,8,12,16,24},
    certifying exact multiplicative order ord_r(p) = 48.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEED = 9254
SEEDS = (-587, 2470, -3290, -4496, 5479)
PROPER_DIVISORS_48 = (1, 2, 3, 4, 6, 8, 12, 16, 24)

MR_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in MR_BASES:
        if n == q:
            return True
        if n % q == 0:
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


def bls_r(u):
    return u ** 16 - u ** 8 + 1


def bls_p3(u):
    return (u - 1) ** 2 * bls_r(u) + 3 * u


def main():
    t0 = time.perf_counter()
    violations = 0
    p_bits = []
    r_bits = []
    prime_pair_ok = 0
    hht_ok = 0
    phi_div_ok = 0
    ord_ok = 0
    for u in SEEDS:
        r = bls_r(u)
        p3 = bls_p3(u)
        u_mod3 = u % 3
        if (u - 1) % 3 != 0 or p3 % 3 != 0:
            violations += 1
            p = 0
        else:
            p = p3 // 3
        pp = is_probable_prime(p)
        rp = is_probable_prime(r)
        if pp and rp:
            prime_pair_ok += 1
        else:
            violations += 1
        p_bits.append(str(p.bit_length()))
        r_bits.append(str(r.bit_length()))
        # Exact HHT factorization.
        T = ((p + u) * (p ** 2 + u ** 2) * (p ** 4 + u ** 4) *
             (p ** 8 + u ** 8 - 1))
        lhs = 3 * (p ** 16 - p ** 8 + 1)
        rhs = r * ((u - 1) ** 2 * T + 3)
        if lhs == rhs:
            hht_ok += 1
        else:
            violations += 1
        phi48 = p ** 16 - p ** 8 + 1
        if phi48 % r == 0 and pow(p, 48, r) == 1 and \
                all(pow(p, d, r) != 1 for d in PROPER_DIVISORS_48):
            phi_div_ok += 1
            ord_ok += 1
        else:
            violations += 1
        if u_mod3 != 1:
            violations += 1

    all_ok = (
        violations == 0
        and prime_pair_ok == len(SEEDS)
        and hht_ok == len(SEEDS)
        and phi_div_ok == len(SEEDS)
        and ord_ok == len(SEEDS)
    )
    out = {
        "task_id": "T-9254",
        "seed": SEED,
        "seeds": ",".join(str(u) for u in SEEDS),
        "parameters_checked": len(SEEDS),
        "all_u_1_mod3_ok": all(u % 3 == 1 for u in SEEDS),
        "p_bits": ",".join(p_bits),
        "r_bits": ",".join(r_bits),
        "prime_pair_probable_ok": prime_pair_ok,
        "hht_factorization_ok": hht_ok,
        "phi48_divisibility_ok": phi_div_ok,
        "ord_r_p_eq_48_ok": ord_ok,
        "mr_base_count": len(MR_BASES),
        "primality_method": "32base_MR_probable",
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9254 in {elapsed:.3f}s; params={len(SEEDS)}, "
        f"p/r primes={prime_pair_ok}, HHT={hht_ok}, "
        f"Phi48_div={phi_div_ok}, ord48={ord_ok}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
