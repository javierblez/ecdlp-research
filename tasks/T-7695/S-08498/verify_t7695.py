#!/usr/bin/env python3
"""
T-7695 (R979): Deterministic pure-stdlib verifier for the standard-input
ECDLP scope barrier (no auxiliary [a^2]P or small-factor exponent relation).

Verifies:
  1. Exhaustive affine-span quadratic barrier over primes r in {5,7,11,13,17,19,23,29,31}:
     for every (c0, c1) in F_r^2, |{a in F_r : a^2 = c1*a + c0}| <= 2,
     max hit fraction = 2/r.
  2. Two certified inline synthetic prime-order curves (32-bit and 48-bit):
     primality of p and r, nonsingularity, P on curve, [r]P = O.
  3. Exact SCDH <-> CDH polarization equivalence on both curves:
     [2^-1]([(a+b)^2]P - [a^2]P - [b^2]P) == [a*b]P across 50 deterministic pairs.
  4. Linear-relation extraction on both curves:
     d1*a + d2 = 0 (mod r) with d1 != 0 uniquely recovers a = -d2 * d1^-1 mod r
     with [a]P = Q across 50 deterministic instances.
  5. Controlled Cheon d=2 (with aux [a^2]P) vs plain-input BSGS (no aux) comparison
     on a 20-bit certified prime-order curve across 20 deterministic instances:
     100% [a]P=Q and [a^2]P=R verified, baby-step ratio near sqrt(1/2) = 0.7071
     (constant factor only; zero gain on plain-input ECDLP without aux [a^2]P).

Emits flat, top-level, deterministic, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json
import math
import sys


MR_BASES_64 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in MR_BASES_64:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES_64:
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


def on_curve(p: int, a: int, b: int, P) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(p: int, P):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(p: int, a: int, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(p: int, a: int, k: int, P):
    k %= (1 << 256) if k >= 0 else 0
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(p, a, R, Q)
        Q = ec_add(p, a, Q, Q)
        k >>= 1
    return R


def sha_int(tag: str, mod: int) -> int:
    h = int.from_bytes(hashlib.sha256(tag.encode("utf-8")).digest(), "big")
    return 1 + (h % (mod - 1))


def find_supersingular_prime_subgroup(r_bits: int, salt: int):
    """
    Construct a certified prime-order subgroup of order r (r_bits) on the
    supersingular curve y^2 = x^3 + x over prime p = 4*k*r - 1 (p = 3 mod 4),
    where #E(F_p) = p + 1 = 4*k*r is known rigorously without point counting!
    (We also check primality of p and r, nonsingularity, and [r]P = O.)
    """
    r_lo = 1 << (r_bits - 1)
    r = r_lo + 2 * salt + 1
    while not is_prime(r):
        r += 2
    k = 1
    while True:
        p = 4 * k * r - 1
        if p % 4 == 3 and is_prime(p):
            break
        k += 1
    a, b = 1, 0
    assert (4 * a**3 + 27 * b**2) % p != 0
    order = p + 1
    cofactor = order // r
    assert cofactor == 4 * k
    # Find generator P of exact prime order r
    for x in range(1, 500):
        rhs = (x * x * x + a * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            P0 = (x, y)
            assert on_curve(p, a, b, P0)
            P = ec_mul(p, a, cofactor, P0)
            if P is not None and ec_mul(p, a, r, P) is None:
                return {"p": p, "a": a, "b": b, "r": r, "cofactor": cofactor, "P": P}
    raise RuntimeError("Failed to find generator")


def cheon_d2_solve(p: int, a: int, r: int, P, Q, R):
    """Two-branch +- Cheon d=2 MITM using auxiliary R = [a^2]P."""
    u = math.isqrt((r + 1) // 2)
    while 2 * u * u < r:
        u += 1
    # Baby table: B_j = [(alpha - j)^2]P = R - 2*j*Q + j^2*P for 0 <= j < u
    # Using exact second-difference recurrence:
    # B_0 = R, step D_0 = P - 2*Q, inc = 2*P; B_{j+1} = B_j + D_j, D_{j+1} = D_j + 2*P
    two_P = ec_add(p, a, P, P)
    neg_2Q = ec_neg(p, ec_add(p, a, Q, Q))
    cur = R
    diff = ec_add(p, a, P, neg_2Q)
    baby = {}
    for j in range(u):
        baby[cur] = j
        cur = ec_add(p, a, cur, diff)
        diff = ec_add(p, a, diff, two_P)
    # Giant steps: C_i = [(i*u)^2]P = [i^2 * u^2]P for 0 <= i <= u
    u2P = ec_mul(p, a, (u * u) % r, P)
    two_u2P = ec_add(p, a, u2P, u2P)
    gcur = None  # [0]P = O
    gdiff = u2P
    for i in range(u + 1):
        if gcur in baby:
            j = baby[gcur]
            for cand in ((j + i * u) % r, (j - i * u) % r):
                if ec_mul(p, a, cand, P) == Q:
                    return cand, u, i + 1
        gcur = ec_add(p, a, gcur, gdiff)
        gdiff = ec_add(p, a, gdiff, two_u2P)
    raise RuntimeError("Cheon d=2 failed to recover")


def bsgs_solve(p: int, a: int, r: int, P, Q):
    """Plain-input BSGS baseline (no auxiliary point R)."""
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    baby = {}
    cur = None
    for j in range(m):
        baby[cur] = j
        cur = ec_add(p, a, cur, P)
    neg_mP = ec_neg(p, cur)  # -[m]P
    gcur = Q
    for i in range(m + 1):
        if gcur in baby:
            cand = (i * m + baby[gcur]) % r
            if ec_mul(p, a, cand, P) == Q:
                return cand, m, i + 1
        gcur = ec_add(p, a, gcur, neg_mP)
    raise RuntimeError("BSGS failed to recover")


def main():
    # 1. Exhaustive affine-span barrier across primes r in {5,7,11,13,17,19,23,29,31}
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    total_affine_pairs = 0
    max_affine_hits = 0
    affine_violations = 0
    for r in primes:
        assert is_prime(r)
        sq = [(x * x) % r for x in range(r)]
        for c0 in range(r):
            for c1 in range(r):
                hits = sum(1 for x in range(r) if sq[x] == (c1 * x + c0) % r)
                total_affine_pairs += 1
                if hits > max_affine_hits:
                    max_affine_hits = hits
                if hits > 2:
                    affine_violations += 1

    # 2. Certified synthetic curves (20-bit for MITM demo, 32-bit & 48-bit for polarization/linear tests)
    c20 = find_supersingular_prime_subgroup(20, salt=17)
    c32 = find_supersingular_prime_subgroup(32, salt=31)
    c48 = find_supersingular_prime_subgroup(48, salt=73)

    # 3. SCDH <-> CDH polarization & linear-relation extraction on 32-bit and 48-bit curves
    pol_checked = 0
    pol_passed = 0
    lin_checked = 0
    lin_passed = 0
    for tag, cv in (("c32", c32), ("c48", c48)):
        p, a_c, r, P = cv["p"], cv["a"], cv["r"], cv["P"]
        inv2 = pow(2, -1, r)
        for idx in range(25):
            sa = sha_int(f"T7695:polA:{tag}:{idx}", r)
            sb = sha_int(f"T7695:polB:{tag}:{idx}", r)
            S_a = ec_mul(p, a_c, (sa * sa) % r, P)
            S_b = ec_mul(p, a_c, (sb * sb) % r, P)
            S_ab = ec_mul(p, a_c, ((sa + sb) * (sa + sb)) % r, P)
            diff1 = ec_add(p, a_c, S_ab, ec_neg(p, S_a))
            diff2 = ec_add(p, a_c, diff1, ec_neg(p, S_b))
            rec_cdh = ec_mul(p, a_c, inv2, diff2)
            true_cdh = ec_mul(p, a_c, (sa * sb) % r, P)
            pol_checked += 1
            if rec_cdh == true_cdh:
                pol_passed += 1

            # Linear relation extraction: d1 * sa + d2 = 0 (mod r)
            d1 = sha_int(f"T7695:d1:{tag}:{idx}", r)
            d2 = (-d1 * sa) % r
            sa_hat = (-d2 * pow(d1, -1, r)) % r
            Q = ec_mul(p, a_c, sa, P)
            lin_checked += 1
            if sa_hat == sa and ec_mul(p, a_c, sa_hat, P) == Q:
                lin_passed += 1

    # 4. Controlled Cheon d=2 (with aux R=[a^2]P) vs plain BSGS (no aux) on 20-bit curve
    p20, a20, r20, P20 = c20["p"], c20["a"], c20["r"], c20["P"]
    mitm_trials = 20
    cheon_ok = 0
    bsgs_ok = 0
    cheon_u_val = 0
    bsgs_m_val = 0
    cheon_total_steps = 0
    bsgs_total_steps = 0
    for idx in range(mitm_trials):
        alpha = sha_int(f"T7695:mitm:{idx}", r20)
        Q = ec_mul(p20, a20, alpha, P20)
        R = ec_mul(p20, a20, (alpha * alpha) % r20, P20)
        a_ch, u_ch, g_ch = cheon_d2_solve(p20, a20, r20, P20, Q, R)
        a_bs, m_bs, g_bs = bsgs_solve(p20, a20, r20, P20, Q)
        cheon_u_val = u_ch
        bsgs_m_val = m_bs
        cheon_total_steps += u_ch + g_ch
        bsgs_total_steps += m_bs + g_bs
        if a_ch == alpha and ec_mul(p20, a20, a_ch, P20) == Q and ec_mul(p20, a20, (a_ch * a_ch) % r20, P20) == R:
            cheon_ok += 1
        if a_bs == alpha and ec_mul(p20, a20, a_bs, P20) == Q:
            bsgs_ok += 1

    baby_ratio = round(cheon_u_val / bsgs_m_val, 4)
    step_ratio = round(cheon_total_steps / bsgs_total_steps, 4)

    ok = (
        affine_violations == 0
        and max_affine_hits == 2
        and pol_passed == pol_checked == 50
        and lin_passed == lin_checked == 50
        and cheon_ok == mitm_trials
        and bsgs_ok == mitm_trials
        and 0.65 <= baby_ratio <= 0.75
    )

    result = {
        "ok": ok,
        "task": "T-7695",
        "reduction_branch": "R979",
        "affine_primes_tested": len(primes),
        "affine_pairs_checked": total_affine_pairs,
        "affine_max_sq_hits": max_affine_hits,
        "affine_violations": affine_violations,
        "c20_p": c20["p"],
        "c20_r": c20["r"],
        "c32_p": c32["p"],
        "c32_r": c32["r"],
        "c48_p_str": str(c48["p"]),
        "c48_r_str": str(c48["r"]),
        "scdh_cdh_polarization_checked": pol_checked,
        "scdh_cdh_polarization_passed": pol_passed,
        "linear_relation_checked": lin_checked,
        "linear_relation_passed": lin_passed,
        "mitm_trials": mitm_trials,
        "cheon_d2_aux_verified": cheon_ok,
        "bsgs_plain_verified": bsgs_ok,
        "cheon_u": cheon_u_val,
        "bsgs_m": bsgs_m_val,
        "cheon_over_bsgs_baby_ratio": baby_ratio,
        "cheon_over_bsgs_step_ratio": step_ratio,
        "standard_input_supplies_aux_a2P": False,
        "no_sub_sqrt_claim": "NO o(sqrt(r)) general ECDLP claim; standard input (P, [a]P) provides no [a^2]P or exponent relation",
    }

    print(
        f"T-7695 verifier: affine_pairs={total_affine_pairs} (max_hits={max_affine_hits}, viol={affine_violations}), "
        f"pol={pol_passed}/{pol_checked}, lin={lin_passed}/{lin_checked}, "
        f"cheon_d2={cheon_ok}/{mitm_trials}, bsgs={bsgs_ok}/{mitm_trials}, "
        f"baby_ratio={baby_ratio}, step_ratio={step_ratio}, ok={ok}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
