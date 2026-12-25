#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8781 (ECDLP.R412J0.H3):
BN CM norm 4p - t^2 = 3(6u^2+4u+1)^2, G2 cofactor N2 = r(r+12u^2),
and r(u) = 1 mod 6 on BN254 and 15 prime BN seeds.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite integer
arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

U_BN254 = 4965661367192848881
SEED = 8781


def bn_p(u):
    return 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1


def bn_r(u):
    return 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1


def bn_t(u):
    return 6 * u**2 + 1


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


def check_u(u):
    p = bn_p(u)
    r = bn_r(u)
    t = bn_t(u)
    cm = 4 * p - t * t == 3 * (6 * u * u + 4 * u + 1) ** 2
    trace = p + 1 - t == r
    cofactor = 2 * p - r == r + 12 * u * u
    mod6 = (r - 1) % 6 == 0
    n2 = r * (r + 12 * u * u)
    n2_ok = n2 == r * (2 * p - r)
    return all((cm, trace, cofactor, mod6, n2_ok)), p, r, t, n2


def main():
    t0 = time.perf_counter()
    violations = 0
    bn_ok, p254, r254, t254, n2_254 = check_u(U_BN254)
    if not bn_ok:
        violations += 1

    seeds = []
    for u in range(-200, 201):
        if u == 0:
            continue
        p = bn_p(u)
        r = bn_r(u)
        if is_prime_64(p) and is_prime_64(r):
            seeds.append(u)
            if len(seeds) == 15:
                break
    seeds_ok = 0
    for u in seeds:
        ok, _, _, _, _ = check_u(u)
        if ok:
            seeds_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8781",
        "theorem": "ECDLP.R412J0.H3",
        "bn254_u_hex": hex(U_BN254),
        "bn254_p_hex": hex(p254),
        "bn254_r_hex": hex(r254),
        "bn254_t_hex": hex(t254),
        "bn254_N2_hex": hex(n2_254),
        "bn254_all_identities_ok": bn_ok,
        "small_prime_seeds_tested": len(seeds),
        "small_prime_seeds_ok": seeds_ok,
        "seeds_list": ",".join(str(x) for x in seeds),
        "r_mod6_one_ok": ((r254 - 1) % 6 == 0
                          and all((bn_r(u) - 1) % 6 == 0 for u in seeds)),
        "seed": SEED,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and bn_ok
            and len(seeds) == 15
            and seeds_ok == 15
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8781 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
