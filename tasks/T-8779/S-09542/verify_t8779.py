#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8779 (ECDLP.R412J0.H1):
BN hard-part base-p decomposition p^4 - p^2 + 1 = r(lambda0 + lambda1 p
+ lambda2 p^2 + p^3) on exact BN254 (u = 4965661367192848881) and ten
smaller prime BN seeds.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite integer
arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

U_BN254 = 4965661367192848881
SMALL_SEEDS = [-55, -41, -15, -7, -3, -1, 1, 5, 7, 123]
SEED = 8779


def bn_p(u):
    return 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1


def bn_r(u):
    return 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1


def lam2(u):
    return 6 * u**2 + 1


def lam1(u):
    return -36 * u**3 - 18 * u**2 - 12 * u + 1


def lam0(u):
    return -36 * u**3 - 30 * u**2 - 18 * u - 2


def is_prime_64(n):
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
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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


def check_seed(u):
    p = bn_p(u)
    r = bn_r(u)
    l0, l1, l2 = lam0(u), lam1(u), lam2(u)
    lhs = p**4 - p**2 + 1
    rhs = r * (l0 + l1 * p + l2 * p**2 + p**3)
    return lhs == rhs, p, r


def main():
    t0 = time.perf_counter()
    violations = 0
    bn254_ok, p254, r254 = check_seed(U_BN254)
    if not bn254_ok:
        violations += 1

    small_ok = 0
    primes_ok = 0
    for u in SMALL_SEEDS:
        ok, p, r = check_seed(u)
        if ok:
            small_ok += 1
        else:
            violations += 1
        if is_prime_64(p) and is_prime_64(r):
            primes_ok += 1

    out = {
        "task": "T-8779",
        "theorem": "ECDLP.R412J0.H1",
        "bn254_u_hex": hex(U_BN254),
        "bn254_p_hex": hex(p254),
        "bn254_r_hex": hex(r254),
        "bn254_identity_ok": bn254_ok,
        "small_seeds_tested": len(SMALL_SEEDS),
        "small_seed_identities_ok": small_ok,
        "small_seed_pairs_prime_ok": primes_ok,
        "seeds_list": ",".join(str(x) for x in SMALL_SEEDS),
        "seed": SEED,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and bn254_ok
            and small_ok == len(SMALL_SEEDS)
            and primes_ok == len(SMALL_SEEDS)
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8779 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
