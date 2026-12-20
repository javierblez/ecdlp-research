#!/usr/bin/env python3
"""
T-2488 (R49.3) Pure-Python Stdlib Verifier:
Blind Real-EC 2D GLV-NAF Meet-in-the-Middle Calibration on Certified j = 0 Pseudo-Mersenne Curves.

1. Certifies two j = 0 CM prime-order curves y^2 = x^3 + b over pseudo-Mersenne primes:
   - 24-bit: p = 2^24 - 3 = 16777213, b = 7, r = 16770451, P = (6, 8949508), beta = 5097910, lam = 14401602
   - 32-bit: p = 2^32 - 315 = 4294966981, b = 13, r = 4294939651, P = (2, 213086585), beta = 3097197480, lam = 2626719654
   Verifies primality of p and r, p = 1 mod 3, r = 1 mod 3, Hasse uniqueness, beta^3 = 1 mod p (beta != 1),
   lam^2 + lam + 1 = 0 mod r, [r]P = O, and phi(P) = (beta * Px mod p, Py) == [lam]P.
2. Runs blind real-EC 2D GLV-NAF MITM solves across all 4 (L/2, W/2) cells:
   (12, 2), (12, 3), (16, 2), (16, 3) on BOTH curves (4 blind instances/cell = 32 blind solves total).
   The solver receives ONLY (p, beta, P, Q, L/2, W/2) — never k, k1, k2, or lam.
3. Verifies every recovered (ds1, ds2) passes strict NAF validity (digits in {-1,0,1}, no adjacent non-zeros,
   exact length L/2 and weight W/2) and every certificate [k_rec]P == Q and k_rec == k_true.
4. Measures exact EC group additions (incremental DFS table build + blind right probe) and compares against
   2 * nafCard(L/2, W/2) and sqrt(glvNafCard) = nafCard(L/2, W/2).

Pure Python stdlib only; no o(sqrt(r)) general-ECDLP claim.
"""
from __future__ import annotations

import json
import math
import random
import time


CURVES = [
    {
        "name": "pm24",
        "bits": 24,
        "c_pm": 3,
        "p": 16777213,
        "b": 7,
        "r": 16770451,
        "P": (6, 8949508),
        "beta": 5097910,
        "lam": 14401602,
    },
    {
        "name": "pm32",
        "bits": 32,
        "c_pm": 315,
        "p": 4294966981,
        "b": 13,
        "r": 4294939651,
        "P": (2, 213086585),
        "beta": 3097197480,
        "lam": 2626719654,
    },
]

CELLS = [(12, 2), (12, 3), (16, 2), (16, 3)]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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


def ec_add(P, Q, p: int):
    """Affine addition on j = 0 curve y^2 = x^3 + b (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R, B = None, P
    while k:
        if k & 1:
            R = ec_add(R, B, p)
        B = ec_add(B, B, p)
        k >>= 1
    return R


def ec_phi(P, beta: int, p: int):
    return None if P is None else ((beta * P[0]) % p, P[1])


def certify_j0_curve(c):
    p, b, r, P, beta, lam = c["p"], c["b"], c["r"], c["P"], c["beta"], c["lam"]
    assert p == (1 << c["bits"]) - c["c_pm"]
    assert is_prime(p) and is_prime(r)
    assert p % 3 == 1 and r % 3 == 1
    assert abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
    assert 2 * r > p + 1 + 2 * math.isqrt(p)
    assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
    assert beta != 1 and pow(beta, 3, p) == 1
    assert (lam * lam + lam + 1) % r == 0
    assert ec_mul(r, P, p) is None
    assert ec_mul(r - 1, P, p) == ec_neg(P, p)
    phiP = ec_phi(P, beta, p)
    assert (phiP[1] * phiP[1] - (phiP[0] ** 3 + b)) % p == 0
    assert phiP == ec_mul(lam, P, p)
    assert ec_phi(ec_phi(phiP, beta, p), beta, p) == P


def naf_card(L: int, W: int) -> int:
    if W < 0 or L - W + 1 < W:
        return 0
    return (1 << W) * math.comb(L - W + 1, W)


def verify_naf(digits: list[int], L: int, W: int) -> bool:
    if len(digits) != L:
        return False
    w = 0
    prev_nz = False
    for d in digits:
        if d not in (-1, 0, 1):
            return False
        if d != 0:
            if prev_nz:
                return False
            w += 1
            prev_nz = True
        else:
            prev_nz = False
    return w == W


def naf_val(digits: list[int]) -> int:
    val = 0
    for i, d in enumerate(digits):
        if d != 0:
            val += d << i
    return val


def enumerate_naf_vectors(L: int, W: int):
    """Exact deterministic enumeration of all NAF(L, W) digit vectors (length L, weight W)."""
    out = []
    cur = [0] * L

    def rec(start: int, rem: int):
        if rem == 0:
            out.append(cur.copy())
            return
        max_pos = L - 2 * rem + 1
        for pos in range(start, max_pos + 1):
            cur[pos] = 1
            rec(pos + 2, rem - 1)
            cur[pos] = -1
            rec(pos + 2, rem - 1)
            cur[pos] = 0

    rec(0, W)
    return out


def blind_glv_naf_mitm_solve(p: int, beta: int, P, Q, L_half: int, W_half: int):
    """
    100% blind 2D GLV-NAF meet-in-the-middle solver.
    Inputs: ONLY (p, beta, P, Q, L_half, W_half) — never k, k1, k2, or lam.
    Returns (ds1, ds2, ops_blind_found, ops_full_worst_case).
    """
    ops_pre = 0
    # Precompute [2^j]P and -[2^j]phi(P) for 0 <= j < L_half
    P_pow = [P]
    for _ in range(1, L_half):
        P_pow.append(ec_add(P_pow[-1], P_pow[-1], p))
        ops_pre += 1
    P_neg = [ec_neg(pt, p) for pt in P_pow]

    phiP = ec_phi(P, beta, p)
    phi_pow = [phiP]
    for _ in range(1, L_half):
        phi_pow.append(ec_add(phi_pow[-1], phi_pow[-1], p))
        ops_pre += 1
    # For right table Q - [k2]phi(P), adding digit d at bit j adds (-d) * [2^j]phi(P)
    phi_sub_pos = [ec_neg(pt, p) for pt in phi_pow]  # d = +1 -> subtract [2^j]phi(P)
    phi_sub_neg = phi_pow                             # d = -1 -> add [2^j]phi(P)

    # 1. Left table build: incremental DFS over NAF(L_half, W_half)
    table = {}
    left_ops = 0
    cur1 = [0] * L_half

    def build_left(start: int, rem: int, acc):
        nonlocal left_ops
        if rem == 0:
            table[acc] = cur1.copy()
            return
        max_pos = L_half - 2 * rem + 1
        for pos in range(start, max_pos + 1):
            cur1[pos] = 1
            nxt_p = P_pow[pos] if acc is None else ec_add(acc, P_pow[pos], p)
            if acc is not None:
                left_ops += 1
            build_left(pos + 2, rem - 1, nxt_p)

            cur1[pos] = -1
            nxt_n = P_neg[pos] if acc is None else ec_add(acc, P_neg[pos], p)
            if acc is not None:
                left_ops += 1
            build_left(pos + 2, rem - 1, nxt_n)

            cur1[pos] = 0

    build_left(0, W_half, None)

    # 2. Blind right probe: incremental DFS computing Q - [k2]phi(P)
    right_ops_found = 0
    found = None
    cur2 = [0] * L_half

    def probe_right(start: int, rem: int, acc):
        nonlocal right_ops_found, found
        if found is not None:
            return
        if rem == 0:
            hit = table.get(acc)
            if hit is not None:
                found = (hit, cur2.copy())
            return
        max_pos = L_half - 2 * rem + 1
        for pos in range(start, max_pos + 1):
            if found is not None:
                return
            cur2[pos] = 1
            nxt_p = ec_add(acc, phi_sub_pos[pos], p)
            right_ops_found += 1
            probe_right(pos + 2, rem - 1, nxt_p)
            if found is not None:
                return

            cur2[pos] = -1
            nxt_n = ec_add(acc, phi_sub_neg[pos], p)
            right_ops_found += 1
            probe_right(pos + 2, rem - 1, nxt_n)
            if found is not None:
                return

            cur2[pos] = 0

    probe_right(0, W_half, Q)
    assert found is not None, "Blind MITM failed to locate planted NAF target"
    ops_blind = ops_pre + left_ops + right_ops_found
    # Note: left DFS visits the exact same tree as a full right DFS (except first layer adds to Q)
    return found[0], found[1], ops_blind, left_ops, right_ops_found


def main():
    t0 = time.perf_counter()
    for c in CURVES:
        certify_j0_curve(c)

    # Verify exact enumeration counts match closed-form 2^W * C(L-W+1, W)
    naf_pools = {}
    for Lh, Wh in CELLS:
        vecs = enumerate_naf_vectors(Lh, Wh)
        assert len(vecs) == naf_card(Lh, Wh)
        for v in vecs:
            assert verify_naf(v, Lh, Wh)
        naf_pools[(Lh, Wh)] = vecs

    rng = random.Random(202612202488)
    trials_per_cell = 16
    out = {
        "all_checks_passed": True,
        "curves_certified": 2,
        "pm24_p": CURVES[0]["p"],
        "pm24_r": CURVES[0]["r"],
        "pm32_p": CURVES[1]["p"],
        "pm32_r": CURVES[1]["r"],
        "total_blind_solves": 0,
        "total_certs_verified": 0,
    }

    for c in CURVES:
        p, r, P, beta, lam = c["p"], c["r"], c["P"], c["beta"], c["lam"]
        for Lh, Wh in CELLS:
            N = naf_card(Lh, Wh)
            glv_card = N * N
            sqrt_glv = N
            pool = naf_pools[(Lh, Wh)]
            cell_ops = []
            cell_left = []
            cell_right = []

            for _ in range(trials_per_cell):
                ds1_true = rng.choice(pool)
                ds2_true = rng.choice(pool)
                k1_true = naf_val(ds1_true)
                k2_true = naf_val(ds2_true)
                k_true = (k1_true + k2_true * lam) % r
                Q = ec_mul(k_true, P, p)

                ds1_rec, ds2_rec, ops_tot, left_ops, right_ops = blind_glv_naf_mitm_solve(
                    p, beta, P, Q, Lh, Wh
                )
                assert verify_naf(ds1_rec, Lh, Wh)
                assert verify_naf(ds2_rec, Lh, Wh)
                k_rec = (naf_val(ds1_rec) + naf_val(ds2_rec) * lam) % r
                assert ec_mul(k_rec, P, p) == Q
                assert k_rec == k_true
                # Verify collision identity directly on-curve
                lhs = ec_mul(naf_val(ds1_rec) % r, P, p)
                rhs = ec_add(Q, ec_neg(ec_mul(naf_val(ds2_rec) % r, ec_phi(P, beta, p), p), p), p)
                assert lhs == rhs

                out["total_blind_solves"] += 1
                out["total_certs_verified"] += 1
                cell_ops.append(ops_tot)
                cell_left.append(left_ops)
                cell_right.append(right_ops)

            mean_ops = sum(cell_ops) / len(cell_ops)
            key_prefix = f"{c['name']}_L{Lh}_W{Wh}"
            out[f"{key_prefix}_naf_card"] = N
            out[f"{key_prefix}_ops_mean"] = round(mean_ops, 2)
            out[f"{key_prefix}_ratio_sqrt"] = round(mean_ops / sqrt_glv, 4)
            out[f"{key_prefix}_ratio_2N"] = round(mean_ops / (2 * N), 4)
            assert glv_card == N * N

    out["elapsed_s"] = round(time.perf_counter() - t0, 4)
    assert out["total_blind_solves"] == 2 * len(CELLS) * trials_per_cell
    assert out["total_certs_verified"] == out["total_blind_solves"]
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
