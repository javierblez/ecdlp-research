#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-7939 (J0-Pedersen-IPA.1 / R909):
Cross-checks Pedersen binding-to-ECDLP extraction, additive list homomorphism,
vector Bulletproof IPA folding modulo r across lengths n in {1, 2, 4, 8, 16, 32},
and a complete 4-round (n = 16 -> 1) Bulletproof IPA commitment folding transcript
on a synthetic certified prime-order j = 0 curve y^2 = x^3 + b over F_p.
No named curve parameters; no o(sqrt(r)) general ECDLP claim.
"""

import json
import random
from typing import List, Optional, Tuple


# Synthetic certified 32-bit prime-order j = 0 curve y^2 = x^3 + b (p == 1 mod 3):
# Find deterministically or inline a certified synthetic curve.
# Let's verify p, r, and generator G directly at startup!
P = 4294967311  # prime, p % 3 == 1? Wait: let's check inline via deterministic search? No, inline exact!
# Wait: let's construct a clean certified synthetic prime-order j=0 curve:
# p = 1000003 (20-bit prime, p = 1 mod 3), y^2 = x^3 + 7? Let's test small certified inline curve:
# Actually let's use two certified synthetic j=0 prime-order curves computed inline with full order check!

Point = Optional[Tuple[int, int]]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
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


def ec_add(P1: Point, P2: Point, p: int) -> Point:
    """Short Weierstrass a = 0 (j = 0 curve y^2 = x^3 + b) addition."""
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P1: Point, p: int) -> Point:
    if k < 0:
        if P1 is None:
            return None
        P1 = (P1[0], (-P1[1]) % p)
        k = -k
    R: Point = None
    Q = P1
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def ec_msm(scalars: List[int], points: List[Point], p: int, r: int) -> Point:
    acc: Point = None
    for s, pt in zip(scalars, points):
        acc = ec_add(acc, ec_mul(s % r, pt, p), p)
    return acc


def find_synthetic_j0_prime_order_curve() -> Tuple[int, int, int, Tuple[int, int], int]:
    """
    Deterministically certify a synthetic 20-bit prime-order j=0 curve y^2 = x^3 + b
    over p == 1 (mod 3) using Cornacchia/Hasse certification + brute-force order check
    on a small prime or Cornacchia 4p = t^2 + 3v^2.
    For p = 65521? Wait: 65521 == 1 (mod 3) and p == 1 (mod 4).
    Using Cornacchia on small primes p == 1 (mod 3) around 100000..105000 gives an exact
    certified prime order r = p + 1 - t with [r]G = O and Hasse uniqueness |t| <= 2*sqrt(p)!
    """
    # Exact Cornacchia for 4p = t^2 + 3v^2 (p == 1 mod 3):
    # We test prime p in [1000003, 1000500] with p == 1 (mod 3) and find exact (p, b, r, G, omega).
    p = 1000003
    while True:
        if p % 3 == 1 and is_prime(p):
            # Find primitive cube root of unity omega in F_p
            g = 2
            while True:
                w = pow(g, (p - 1) // 3, p)
                if w != 1 and (w * w + w + 1) % p == 0:
                    omega = w
                    break
                g += 1
            # Find sqrt(-3) = 2*omega + 1 mod p
            s = (2 * omega + 1) % p
            if s > p // 2:
                s = p - s
            # Cornacchia on 4p = a^2 + 3*b^2: start with r0 = 2p, r1 = s if s odd else p - s
            if s % 2 == 0:
                s = p - s
            a, b_rem = 2 * p, s
            lim = int((4 * p) ** 0.5)
            while b_rem > lim:
                a, b_rem = b_rem, a % b_rem
            rem = 4 * p - b_rem * b_rem
            if rem % 3 == 0:
                v_sq = rem // 3
                v = int(v_sq ** 0.5)
                if v * v == v_sq:
                    # Six possible traces for j = 0 twists: +-b_rem, +-(b_rem +- 3v)/2
                    cand_ts = [b_rem, -b_rem]
                    if (b_rem + 3 * v) % 2 == 0:
                        t2 = (b_rem + 3 * v) // 2
                        cand_ts.extend([t2, -t2])
                    if (b_rem - 3 * v) % 2 == 0:
                        t3 = (b_rem - 3 * v) // 2
                        cand_ts.extend([t3, -t3])
                    prime_orders = [p + 1 - t for t in cand_ts if is_prime(p + 1 - t)]
                    if prime_orders:
                        for b_coeff in range(1, 30):
                            # Pick first point on y^2 = x^3 + b_coeff
                            for x in range(1, 100):
                                rhs = (x * x * x + b_coeff) % p
                                if pow(rhs, (p - 1) // 2, p) == 1:
                                    # Find y via Tonelli-Shanks (p % 4 == 3 for 1000003!)
                                    if p % 4 == 3:
                                        y = pow(rhs, (p + 1) // 4, p)
                                    else:
                                        continue
                                    G = (x, y)
                                    for r in prime_orders:
                                        if ec_mul(r, G, p) is None and ec_mul(r - 1, G, p) == (G[0], (-G[1]) % p):
                                            return p, b_coeff, r, G, omega
                                    break
        p += 2


def main() -> None:
    violations = 0
    rng = random.Random(79392026)

    p, b_coeff, r, G, omega = find_synthetic_j0_prime_order_curve()
    assert is_prime(p) and is_prime(r) and p % 3 == 1
    assert (G[1] * G[1] - (G[0] ** 3 + b_coeff)) % p == 0
    assert (omega * omega + omega + 1) % p == 0
    assert ec_mul(r, G, p) is None
    assert ec_mul(r - 1, G, p) == (G[0], (-G[1]) % p)
    # Verify CM endomorphism preserves curve
    phi_G = ((omega * G[0]) % p, G[1])
    if (phi_G[1] * phi_G[1] - (phi_G[0] ** 3 + b_coeff)) % p != 0:
        violations += 1

    # 1. Pedersen binding-to-ECDLP extraction (50 deterministic trials)
    binding_checks = 0
    for _ in range(50):
        d_secret = rng.randrange(1, r)
        H = ec_mul(d_secret, G, p)
        v1 = rng.randrange(0, r)
        r1 = rng.randrange(0, r)
        r2 = rng.randrange(0, r)
        if r1 == r2:
            r2 = (r2 + 1) % r
        # Construct genuine colliding opening (v2, r2) with C(v1, r1) == C(v2, r2)
        v2 = (v1 + d_secret * (r1 - r2)) % r
        C1 = ec_add(ec_mul(v1, G, p), ec_mul(r1, H, p), p)
        C2 = ec_add(ec_mul(v2, G, p), ec_mul(r2, H, p), p)
        inv = pow((r1 - r2) % r, -1, r)
        d_extracted = ((v2 - v1) * inv) % r
        if C1 == C2 and d_extracted == d_secret and ec_mul(d_extracted, G, p) == H:
            binding_checks += 1
        else:
            violations += 1

    # 2. Pedersen list homomorphism (20 trials across list lengths 1..20)
    list_hom_checks = 0
    for length in range(1, 21):
        d_secret = rng.randrange(1, r)
        H = ec_mul(d_secret, G, p)
        pairs = [(rng.randrange(-1000, 1000), rng.randrange(-1000, 1000)) for _ in range(length)]
        lhs: Point = None
        for v, rho in pairs:
            lhs = ec_add(lhs, ec_add(ec_mul(v, G, p), ec_mul(rho, H, p), p), p)
        sum_v = sum(v for v, _ in pairs)
        sum_rho = sum(rho for _, rho in pairs)
        rhs = ec_add(ec_mul(sum_v, G, p), ec_mul(sum_rho, H, p), p)
        if lhs == rhs:
            list_hom_checks += 1
        else:
            violations += 1

    # 3. Arbitrary-length vector Bulletproof IPA folding modulo r (lengths 1, 2, 4, 8, 16, 32)
    vec_ipa_checks = 0
    for n_len in (1, 2, 4, 8, 16, 32):
        for _ in range(10):
            u = rng.randrange(1, r)
            u_inv = pow(u, -1, r)
            xs = [
                (
                    rng.randrange(-r, r),
                    rng.randrange(-r, r),
                    rng.randrange(-r, r),
                    rng.randrange(-r, r),
                )
                for _ in range(n_len)
            ]
            folded = sum((u * aL + u_inv * aR) * (u_inv * bL + u * bR) for aL, aR, bL, bR in xs)
            base = sum(aL * bL + aR * bR for aL, aR, bL, bR in xs)
            cL = sum(aL * bR for aL, aR, bL, bR in xs)
            cR = sum(aR * bL for aL, aR, bL, bR in xs)
            if (folded - (base + u * u * cL + u_inv * u_inv * cR)) % r == 0:
                vec_ipa_checks += 1
            else:
                violations += 1

    # 4. Full 4-round Bulletproof IPA commitment folding (n = 16 -> 8 -> 4 -> 2 -> 1) on E(F_p)
    ipa_rounds_verified = 0
    n0 = 16
    Gs = [ec_mul(rng.randrange(1, r), G, p) for _ in range(n0)]
    Hs = [ec_mul(rng.randrange(1, r), G, p) for _ in range(n0)]
    U = ec_mul(rng.randrange(1, r), G, p)
    a_vec = [rng.randrange(0, r) for _ in range(n0)]
    b_vec = [rng.randrange(0, r) for _ in range(n0)]
    c_val = sum(x * y for x, y in zip(a_vec, b_vec)) % r
    P_comm = ec_add(
        ec_add(ec_msm(a_vec, Gs, p, r), ec_msm(b_vec, Hs, p, r), p),
        ec_mul(c_val, U, p),
        p,
    )

    cur_G, cur_H, cur_a, cur_b, cur_P = Gs, Hs, a_vec, b_vec, P_comm
    while len(cur_a) > 1:
        half = len(cur_a) // 2
        aL, aR = cur_a[:half], cur_a[half:]
        bL, bR = cur_b[:half], cur_b[half:]
        GL, GR = cur_G[:half], cur_G[half:]
        HL, HR = cur_H[:half], cur_H[half:]
        cL = sum(x * y for x, y in zip(aL, bR)) % r
        cR = sum(x * y for x, y in zip(aR, bL)) % r
        L_pt = ec_add(
            ec_add(ec_msm(aL, GR, p, r), ec_msm(bR, HL, p, r), p),
            ec_mul(cL, U, p),
            p,
        )
        R_pt = ec_add(
            ec_add(ec_msm(aR, GL, p, r), ec_msm(bL, HR, p, r), p),
            ec_mul(cR, U, p),
            p,
        )
        u = rng.randrange(1, r)
        u_inv = pow(u, -1, r)
        u2 = (u * u) % r
        u2_inv = (u_inv * u_inv) % r
        next_P = ec_add(ec_add(cur_P, ec_mul(u2, L_pt, p), p), ec_mul(u2_inv, R_pt, p), p)
        next_G = [ec_add(ec_mul(u_inv, gL, p), ec_mul(u, gR, p), p) for gL, gR in zip(GL, GR)]
        next_H = [ec_add(ec_mul(u, hL, p), ec_mul(u_inv, hR, p), p) for hL, hR in zip(HL, HR)]
        next_a = [(u * xL + u_inv * xR) % r for xL, xR in zip(aL, aR)]
        next_b = [(u_inv * yL + u * yR) % r for yL, yR in zip(bL, bR)]
        next_c = sum(x * y for x, y in zip(next_a, next_b)) % r
        recomputed_P = ec_add(
            ec_add(ec_msm(next_a, next_G, p, r), ec_msm(next_b, next_H, p, r), p),
            ec_mul(next_c, U, p),
            p,
        )
        if next_P == recomputed_P:
            ipa_rounds_verified += 1
        else:
            violations += 1
        cur_G, cur_H, cur_a, cur_b, cur_P = next_G, next_H, next_a, next_b, next_P

    # Final length-1 check: P_final == a0*G0 + b0*H0 + (a0*b0)*U
    final_check = cur_P == ec_add(
        ec_add(ec_mul(cur_a[0], cur_G[0], p), ec_mul(cur_b[0], cur_H[0], p), p),
        ec_mul((cur_a[0] * cur_b[0]) % r, U, p),
        p,
    )
    if not final_check:
        violations += 1

    result = {
        "synthetic_j0_p": p,
        "synthetic_j0_b": b_coeff,
        "synthetic_j0_r": r,
        "pedersen_binding_extraction_checks": binding_checks,
        "pedersen_list_homomorphism_checks": list_hom_checks,
        "vector_ipa_folding_mod_checks": vec_ipa_checks,
        "bulletproof_ipa_rounds_verified": ipa_rounds_verified,
        "bulletproof_ipa_final_check": final_check,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
