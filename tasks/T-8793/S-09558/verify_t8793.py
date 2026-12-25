#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8793 (ECDLP.R413J0.H1):
BLS12 Hayashida-Hayasaka-Teruya (2020) hard-part factorization

    3 * Phi_12(p) = r(u) * ((u - 1)^2 * (p + u) * (p^2 + u^2 - 1) + 3)

where r(u) = u^4 - u^2 + 1, Phi_12(p) = p^4 - p^2 + 1, and
3 * p(u) = (u - 1)^2 * r(u) + 3 * u.

Verifies exact integer division:
    Phi_12(p) // r(u) == ((u - 1)^2 * (p + u) * (p^2 + u^2 - 1) + 3) // 3
along with primality of p(u), exact divisibility by 3 and r(u), base-p
expansion, D=3 CM norm 4*p - (u+1)^2 = 3*y^2, and exact embedding degree
k = 12 for BLS12-381 (u = -15132376222941642752) and 25 small BLS12 prime
seeds u == 1 (mod 3) (all 25 with both p(u) and r(u) prime).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON. Finite arithmetic
verification only; makes no ECDLP complexity or cryptographic security claim.
"""
import json
import sys
import time

SEED = 8793
U_BLS12_381 = -15132376222941642752
EXPECTED_BLS12_381_P = (
    0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
)
EXPECTED_BLS12_381_R = (
    0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
)
TARGET_SMALL_PRIMES = 25


def is_probable_prime(n):
    """Deterministic Miller-Rabin for 64-bit ints + strong 25-prime base check."""
    if n < 2:
        return False
    small_primes = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
        41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    bases = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
        41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    for a in bases:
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


def bls12_params(u):
    r = u**4 - u**2 + 1
    p_num = (u - 1) ** 2 * r + 3 * u
    p_div3 = (p_num % 3 == 0)
    p = p_num // 3
    return p, r, p_num, p_div3


def check_seed(u):
    u_mod3_ok = (u % 3 == 1)
    p, r, p_num, p_div3 = bls12_params(u)
    p_eq_ok = (3 * p == p_num)
    phi12 = p**4 - p**2 + 1
    hht_num = (u - 1) ** 2 * (p + u) * (p**2 + u**2 - 1) + 3
    cleared_ok = (3 * phi12 == r * hht_num)
    phi_div_r = (r > 0 and phi12 % r == 0)
    hht_div_3 = (hht_num % 3 == 0)
    e_direct = phi12 // r if r > 0 else -1
    e_hht = hht_num // 3
    exact_div_ok = (phi_div_r and hht_div_3 and e_direct == e_hht)

    base_p_num = (
        (u - 1) ** 2
        * (p**3 + u * p**2 + (u**2 - 1) * p + u * (u**2 - 1))
        + 3
    )
    base_p_ok = (base_p_num == hht_num)

    t = u + 1
    y_num = (u - 1) * (2 * u**2 - 1)
    y_div3 = (y_num % 3 == 0)
    y = y_num // 3
    cm_norm_ok = (y_div3 and (4 * p - t * t == 3 * y * y))

    emb12_ok = (
        r > 1
        and pow(p, 12, r) == 1
        and all(pow(p, d, r) != 1 for d in (1, 2, 3, 4, 6))
    )
    all_ok = (
        u_mod3_ok
        and p_div3
        and p_eq_ok
        and cleared_ok
        and exact_div_ok
        and base_p_ok
        and cm_norm_ok
        and emb12_ok
    )
    return all_ok, p, r, e_hht


def find_small_bls12_seeds(count):
    """Deterministically collect `count` small seeds u == 1 (mod 3) (ordered by |k|)
    for which both p(u) and r(u) are prime."""
    seeds = []
    k = 1
    while len(seeds) < count:
        for sign in (-1, 1):
            u = 3 * (sign * k) + 1
            if u in (0, 1):
                continue
            p, r, _, p_div3 = bls12_params(u)
            if p_div3 and p > 3 and r > 3 and is_probable_prime(p) and is_probable_prime(r):
                seeds.append(u)
                if len(seeds) == count:
                    break
        k += 1
    return seeds


def main():
    t0 = time.perf_counter()
    violations = 0

    bls_ok, p381, r381, e381 = check_seed(U_BLS12_381)
    bls_p_match = (p381 == EXPECTED_BLS12_381_P)
    bls_r_match = (r381 == EXPECTED_BLS12_381_R)
    bls_p_prime = is_probable_prime(p381)
    bls_r_prime = is_probable_prime(r381)
    if not (bls_ok and bls_p_match and bls_r_match and bls_p_prime and bls_r_prime):
        violations += 1

    small_seeds = find_small_bls12_seeds(TARGET_SMALL_PRIMES)
    small_exact_ok = 0
    small_p_prime_ok = 0
    small_r_prime_ok = 0
    small_mod3_ok = 0
    for u in small_seeds:
        if u % 3 == 1:
            small_mod3_ok += 1
        else:
            violations += 1
        ok, p, r, _ = check_seed(u)
        if ok:
            small_exact_ok += 1
        else:
            violations += 1
        if is_probable_prime(p):
            small_p_prime_ok += 1
        else:
            violations += 1
        if is_probable_prime(r):
            small_r_prime_ok += 1
        else:
            violations += 1

    # Also verify 10 additional prime-p(u) seeds where r(u) may be composite
    extra_prime_p_seeds = []
    k = 1
    seen = set(small_seeds)
    while len(extra_prime_p_seeds) < 10:
        for sign in (-1, 1):
            u = 3 * (sign * k) + 1
            if u in (0, 1) or u in seen:
                continue
            p, r, _, p_div3 = bls12_params(u)
            if p_div3 and p > 3 and is_probable_prime(p):
                extra_prime_p_seeds.append(u)
                seen.add(u)
                if len(extra_prime_p_seeds) == 10:
                    break
        k += 1

    extra_exact_ok = 0
    for u in extra_prime_p_seeds:
        ok, _, _, _ = check_seed(u)
        if ok:
            extra_exact_ok += 1
        else:
            violations += 1

    total_prime_p_verified = small_exact_ok + extra_exact_ok
    out = {
        "task": "T-8793",
        "theorem": "ECDLP.R413J0.H1",
        "seed": SEED,
        "bls12_381_u": str(U_BLS12_381),
        "bls12_381_u_mod3_eq_1": (U_BLS12_381 % 3 == 1),
        "bls12_381_p_hex": hex(p381),
        "bls12_381_r_hex": hex(r381),
        "bls12_381_hard_exp_bitlen": e381.bit_length(),
        "bls12_381_p_matches_standard": bls_p_match,
        "bls12_381_r_matches_standard": bls_r_match,
        "bls12_381_p_prime": bls_p_prime,
        "bls12_381_r_prime": bls_r_prime,
        "bls12_381_hht_exact_ok": bls_ok,
        "small_both_prime_count": len(small_seeds),
        "small_both_prime_exact_ok": small_exact_ok,
        "small_both_prime_p_prime_ok": small_p_prime_ok,
        "small_both_prime_r_prime_ok": small_r_prime_ok,
        "small_both_prime_mod3_ok": small_mod3_ok,
        "small_both_prime_seeds": ",".join(str(u) for u in small_seeds),
        "extra_prime_p_count": len(extra_prime_p_seeds),
        "extra_prime_p_exact_ok": extra_exact_ok,
        "total_small_prime_p_verified": total_prime_p_verified,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and bls_ok
            and bls_p_match
            and bls_r_match
            and small_exact_ok == TARGET_SMALL_PRIMES
            and extra_exact_ok == 10
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8793 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
