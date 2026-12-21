#!/usr/bin/env python3
"""
T-2516 Pure-Python Stdlib Verifier for PLONK Arithmetization, Grand-Product Permutation Soundness,
Zero-TVD Blinded Commitments, and <= k/r Batched Opening Soundness:

1. Concrete 4-gate cubic PLONK circuit (x^3 + x + 5 = y, m = 3*4 = 12 wire slots) over ZMod 37
   (primitive 4th root omega = 6, non-vacuous copy-constraint bound 2m/r = 24/37 < 1):
   - Exact vanishing factorization X^4 - 1 == prod_{i=0}^3 (X - omega^i).
   - Gate quotient divisibility by X^4 - 1 for honest witness (x = 3, y = 35).
   - Exhaustive check across ALL 37^2 = 1369 (beta, gamma) pairs for honest witness (1369/1369 pass +
     honest accumulator wrap-around Z_0 = Z_12 = 1 whenever all denominators != 0).
   - Exhaustive check across ALL 37^2 = 1369 (beta, gamma) pairs for a copy-violating witness
     (satisfies all 4 local gates, breaks copy c_0 == a_1): verifies bad-beta count <= 12,
     max roots per good beta <= 12, and total false collisions / 1369 <= 24/37!
2. Exhaustive ZMod 7 verification of:
   - Exact zero-TVD blinded commitment hiding across all 49 (v0, v1) pairs.
   - Batched opening soundness <= k/r (k = 3) across all 7 batching challenges.
3. FFT-friendly certified 17-bit curve E/F_262147 : y^2 = x^3 + x (r = 65537 = 2^16 + 1,
   primitive 4th root omega = 256):
   - Certifies prime p = 4*r - 1, prime r, [r]P = O, omega^4 = 1 mod r.
   - Runs 4-gate cubic PLONK circuit over ZMod 65537: vanishing factorization, gate quotient rem == 0,
     accumulator wrap-around Z_0 = Z_12 = 1, on-curve blinded Pedersen/KZG commitments, and batched
     opening verification & false-opening rejection.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import json
import random
import time
from fractions import Fraction


def poly_trim(p, r):
    p = [c % r for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b, r):
    n = max(len(a), len(b))
    return poly_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % r for i in range(n)], r)


def poly_sub(a, b, r):
    n = max(len(a), len(b))
    return poly_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % r for i in range(n)], r)


def poly_scale(c, a, r):
    c %= r
    return [] if c == 0 else poly_trim([(c * x) % r for x in a], r)


def poly_mul(a, b, r):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                out[i + j] = (out[i + j] + ca * cb) % r
    return poly_trim(out, r)


def poly_divmod(a, b, r):
    a, b = poly_trim(a, r), poly_trim(b, r)
    assert b
    db = len(b) - 1
    inv_lc = pow(b[-1], -1, r)
    q = [0] * max(0, len(a) - db)
    rem = list(a)
    while rem and len(rem) - 1 >= db:
        dd = len(rem) - 1 - db
        coef = (rem[-1] * inv_lc) % r
        q[dd] = coef
        for i in range(len(b)):
            rem[dd + i] = (rem[dd + i] - coef * b[i]) % r
        rem = poly_trim(rem, r)
    return poly_trim(q, r), rem


def poly_eval(a, x, r):
    res = 0
    for c in reversed(a):
        res = (res * x + c) % r
    return res


def lagrange_interp(xs, ys, r):
    res = []
    n = len(xs)
    for i in range(n):
        if ys[i] % r == 0:
            continue
        num = [1]
        den = 1
        for j in range(n):
            if i != j:
                num = poly_mul(num, [(-xs[j]) % r, 1], r)
                den = (den * (xs[i] - xs[j])) % r
        res = poly_add(res, poly_scale((ys[i] * pow(den, -1, r)) % r, num, r), r)
    return res


def build_4gate_cubic_plonk(r: int, omega: int, x_val: int, y_val: int):
    """
    4-gate cubic PLONK circuit x^3 + x + 5 = y over cyclic domain H = {omega^0..omega^3}:
      G0: a0*b0 - c0 = 0          (x * x = sym1)
      G1: a1*b1 - c1 = 0          (sym1 * x = sym2)
      G2: a2 + b2 - c2 = 0        (sym2 + x = v1)
      G3: a3 + 5 - y = 0          (v1 + 5 - y = 0)
    m = 12 flattened wire slots: [a0..a3, b0..b3, c0..c3] (indices 0..11).
    """
    H = [pow(omega, i, r) for i in range(4)]
    assert len(set(H)) == 4 and pow(omega, 4, r) == 1

    # Verify vanishing polynomial factorization X^4 - 1 == prod(X - omega^i)
    van = [1]
    for h in H:
        van = poly_mul(van, [(-h) % r, 1], r)
    assert van == [(-1) % r, 0, 0, 0, 1]

    # Selectors on H
    qL = lagrange_interp(H, [0, 0, 1, 1], r)
    qR = lagrange_interp(H, [0, 0, 1, 0], r)
    qO = lagrange_interp(H, [(-1) % r, (-1) % r, (-1) % r, 0], r)
    qM = lagrange_interp(H, [1, 1, 0, 0], r)
    qC = lagrange_interp(H, [0, 0, 0, 5 % r], r)
    pi = lagrange_interp(H, [0, 0, 0, (-y_val) % r], r)

    # Copy permutation sigma on 12 slots:
    # a0(0)->b0(4)->b1(5)->b2(6)->a0(0) [x]
    # c0(8)<->a1(1) [x^2], c1(9)<->a2(2) [x^3], c2(10)<->a3(3) [v1], fixed: 7, 11
    sigma = list(range(12))
    sigma[0], sigma[4], sigma[5], sigma[6] = 4, 5, 6, 0
    sigma[8], sigma[1] = 1, 8
    sigma[9], sigma[2] = 2, 9
    sigma[10], sigma[3] = 3, 10
    assert sorted(sigma) == list(range(12))

    # Distinct wire tags idTag[0..11] using cosets k1=1, k2=2, k3=3 (ensure all 12 distinct)
    cosets = [1, 2, 3]
    id_tag = [(k * h) % r for k in cosets for h in H]
    assert len(set(id_tag)) == 12

    # Honest wire values
    sym1 = (x_val * x_val) % r
    sym2 = (sym1 * x_val) % r
    v1 = (sym2 + x_val) % r
    assert (v1 + 5) % r == y_val % r
    a_vals = [x_val % r, sym1, sym2, v1]
    b_vals = [x_val % r, x_val % r, x_val % r, 0]
    c_vals = [sym1, sym2, v1, 0]
    f_honest = a_vals + b_vals + c_vals
    assert all(f_honest[sigma[i]] == f_honest[i] for i in range(12))

    a_p = lagrange_interp(H, a_vals, r)
    b_p = lagrange_interp(H, b_vals, r)
    c_p = lagrange_interp(H, c_vals, r)
    gate_poly = poly_add(
        poly_add(
            poly_add(poly_mul(qL, a_p, r), poly_mul(qR, b_p, r), r),
            poly_add(poly_mul(qO, c_p, r), poly_mul(poly_mul(qM, a_p, r), b_p, r), r),
            r,
        ),
        poly_add(qC, pi, r),
        r,
    )
    qH, rem = poly_divmod(gate_poly, van, r)
    assert rem == []

    return {
        "H": H,
        "van": van,
        "qH": qH,
        "sigma": sigma,
        "id_tag": id_tag,
        "f_honest": f_honest,
        "a_p": a_p,
        "b_p": b_p,
        "c_p": c_p,
    }


def check_zmod37_exhaustive():
    r, omega = 37, 6  # 6^2 = 36 = -1 mod 37, 6^4 = 1 mod 37
    x_val, y_val = 3, 35
    circ = build_4gate_cubic_plonk(r, omega, x_val, y_val)
    sigma, id_tag, f_hon = circ["sigma"], circ["id_tag"], circ["f_honest"]
    m = 12

    # 1. Exhaustive honest grand-product & accumulator wrap-around across all 37^2 = 1369 pairs
    honest_gp_ok = 0
    honest_acc_ok = 0
    for beta in range(r):
        for gamma in range(r):
            num_p = 1
            den_p = 1
            den_nz = True
            for i in range(m):
                num_p = (num_p * (f_hon[i] + beta * id_tag[i] + gamma)) % r
                di = (f_hon[i] + beta * id_tag[sigma[i]] + gamma) % r
                if di == 0:
                    den_nz = False
                den_p = (den_p * di) % r
            assert num_p == den_p
            honest_gp_ok += 1
            if den_nz:
                Z = 1
                for i in range(m):
                    ni = (f_hon[i] + beta * id_tag[i] + gamma) % r
                    di = (f_hon[i] + beta * id_tag[sigma[i]] + gamma) % r
                    Z = (Z * ni * pow(di, -1, r)) % r
                assert Z == 1
                honest_acc_ok += 1
    assert honest_gp_ok == r * r

    # 2. Copy-violating witness: satisfy ALL 4 gates locally for a WRONG output y_bad = 20,
    #    breaking copy constraint c0(8) == a1(1) (change a1 from 9 to 4, adjust sym2=12, v1=15, y_bad=20)
    f_bad = list(f_hon)
    f_bad[1] = 4   # a1 = 4 != c0 = 9 (copy violation!)
    f_bad[9] = (4 * 3) % r        # c1 = a1 * b1 = 12
    f_bad[2] = f_bad[9]           # a2 = 12
    f_bad[10] = (f_bad[2] + 3) % r  # c2 = 15
    f_bad[3] = f_bad[10]          # a3 = 15
    assert f_bad[sigma[8]] != f_bad[8]  # copy violated at i0 = 8

    i0 = 8
    bad_beta_cnt = 0
    max_good_gamma = 0
    false_accept_pairs = 0
    for beta in range(r):
        is_bad = any(
            (f_bad[i] + beta * id_tag[i]) % r == (f_bad[i0] + beta * id_tag[sigma[i0]]) % r
            for i in range(m)
        )
        if is_bad:
            bad_beta_cnt += 1
        row_hits = 0
        for gamma in range(r):
            num_p = 1
            den_p = 1
            for i in range(m):
                num_p = (num_p * (f_bad[i] + beta * id_tag[i] + gamma)) % r
                den_p = (den_p * (f_bad[i] + beta * id_tag[sigma[i]] + gamma)) % r
            if num_p == den_p:
                row_hits += 1
                false_accept_pairs += 1
        if not is_bad:
            max_good_gamma = max(max_good_gamma, row_hits)

    assert bad_beta_cnt <= m
    assert max_good_gamma <= m
    assert Fraction(false_accept_pairs, r * r) <= Fraction(2 * m, r) < 1
    return {
        "honest_pairs": honest_gp_ok,
        "honest_acc_ok": honest_acc_ok,
        "bad_beta_cnt": bad_beta_cnt,
        "max_good_gamma": max_good_gamma,
        "false_accept_pairs": false_accept_pairs,
    }


def check_zmod7_hiding_and_batching():
    r = 7
    h_sc = 3
    # 1. Exact zero-TVD hiding over all 49 (v0, v1) pairs
    hiding_pairs = 0
    for v0 in range(r):
        for v1 in range(r):
            d0 = {(v0 + b * h_sc) % r for b in range(r)}
            d1 = {(v1 + b * h_sc) % r for b in range(r)}
            assert d0 == d1 and len(d0) == r
            hiding_pairs += 1
    assert hiding_pairs == 49

    # 2. Batched opening soundness <= k/r for k = 3 (4 openings, at least one false)
    k = 3
    rng = random.Random(202612212516)
    max_batch_hits = 0
    batch_tests = 25
    for _ in range(batch_tests):
        errs = [rng.randrange(0, r) for _ in range(k + 1)]
        if all(e == 0 for e in errs):
            errs[2] = 1
        hits = sum(
            1 for v in range(r)
            if sum(errs[j] * pow(v, j, r) for j in range(k + 1)) % r == 0
        )
        assert hits <= k
        max_batch_hits = max(max_batch_hits, hits)
    return hiding_pairs, batch_tests, max_batch_hits


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k: int, P, p: int, r: int):
    k %= r
    R, B = None, P
    while k:
        if k & 1:
            R = ec_add(R, B, p)
        B = ec_add(B, B, p)
        k >>= 1
    return R


def check_fft_curve_262147():
    p = 262147  # 4 * 65537 - 1
    r = 65537   # 2^16 + 1 (FFT-friendly Fermat prime)
    omega = 256  # 256^2 = 65536 = -1 mod 65537 => primitive 4th root of unity
    assert is_prime(p) and is_prime(r)
    assert p == 4 * r - 1 and r == (1 << 16) + 1
    assert pow(omega, 2, r) == r - 1 and pow(omega, 4, r) == 1

    # Find generator P of E(F_p)[r]
    P = None
    for x in range(1, 100):
        rhs = (x * x * x + x) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            cand = (x, y)
            pt = ec_add(ec_add(cand, cand, p), ec_add(cand, cand, p), p)
            if pt is not None:
                P = pt
                break
    assert P is not None and ec_mul(r, P, p, r) is None

    # Build 4-gate cubic PLONK circuit over ZMod 65537 (x = 17 => y = 17^3 + 17 + 5 = 4935)
    circ = build_4gate_cubic_plonk(r, omega, 17, 4935)
    sigma, id_tag, f_hon = circ["sigma"], circ["id_tag"], circ["f_honest"]

    rng = random.Random(202612212516)
    tau = rng.randrange(10, r - 1)
    h_sc = rng.randrange(2, r - 1)
    H_pt = ec_mul(h_sc, P, p, r)

    # Accumulator wrap-around check for 5 random (beta, gamma)
    acc_ok = 0
    for _ in range(5):
        beta = rng.randrange(1, r)
        gamma = rng.randrange(1, r)
        Z = 1
        for i in range(12):
            ni = (f_hon[i] + beta * id_tag[i] + gamma) % r
            di = (f_hon[i] + beta * id_tag[sigma[i]] + gamma) % r
            assert di != 0
            Z = (Z * ni * pow(di, -1, r)) % r
        assert Z == 1
        acc_ok += 1

    # On-curve blinded polynomial commitments and batched opening at z
    polys = [circ["a_p"], circ["b_p"], circ["c_p"], circ["qH"]]
    z = rng.randrange(10, r - 1)
    v_ch = rng.randrange(2, r - 1)
    blinds = [rng.randrange(1, r) for _ in polys]
    evals = [poly_eval(fp, z, r) for fp in polys]
    commits = [
        ec_add(ec_mul(poly_eval(fp, tau, r), P, p, r), ec_mul(b, H_pt, p, r), p)
        for fp, b in zip(polys, blinds)
    ]

    # Combined polynomial & commitment check: C_comb = [f_comb(tau)]P + [b_comb]H
    f_comb = []
    b_comb = 0
    y_comb = 0
    C_comb = None
    for j, (fp, bj, yj, Cj) in enumerate(zip(polys, blinds, evals, commits)):
        vj = pow(v_ch, j, r)
        f_comb = poly_add(f_comb, poly_scale(vj, fp, r), r)
        b_comb = (b_comb + vj * bj) % r
        y_comb = (y_comb + vj * yj) % r
        C_comb = ec_add(C_comb, ec_mul(vj, Cj, p, r), p)

    assert C_comb == ec_add(ec_mul(poly_eval(f_comb, tau, r), P, p, r), ec_mul(b_comb, H_pt, p, r), p)
    # Quotient opening (f_comb(X) - y_comb) / (X - z)
    w_poly, w_rem = poly_divmod(poly_sub(f_comb, [y_comb], r), [(-z) % r, 1], r)
    assert w_rem == []
    # Check KZG-style evaluation identity at trapdoor tau:
    # C_comb - [y_comb]P - [b_comb]H == [(tau - z) * w(tau)]P
    lhs_open = ec_add(
        C_comb,
        ec_mul((-y_comb - b_comb * h_sc) % r, P, p, r),
        p,
    )
    rhs_open = ec_mul(((tau - z) * poly_eval(w_poly, tau, r)) % r, P, p, r)
    assert lhs_open == rhs_open

    # Tampered opening y_comb + 1 rejected
    lhs_bad = ec_add(
        C_comb,
        ec_mul((-(y_comb + 1) - b_comb * h_sc) % r, P, p, r),
        p,
    )
    assert lhs_bad != rhs_open

    return p, r, acc_ok


def main():
    t0 = time.perf_counter()
    z37 = check_zmod37_exhaustive()
    z7_hiding, z7_batch_tests, z7_batch_max = check_zmod7_hiding_and_batching()
    p_fft, r_fft, fft_acc = check_fft_curve_262147()

    all_ok = (
        z37["honest_pairs"] == 1369
        and z37["bad_beta_cnt"] <= 12
        and z37["max_good_gamma"] <= 12
        and z37["false_accept_pairs"] * 37 <= 24 * 1369
        and z7_hiding == 49
        and z7_batch_max <= 3
        and fft_acc == 5
    )
    out = {
        "all_checks_passed": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "zmod37_honest_pairs": z37["honest_pairs"],
        "zmod37_honest_acc_ok": z37["honest_acc_ok"],
        "zmod37_bad_beta_cnt": z37["bad_beta_cnt"],
        "zmod37_max_good_gamma": z37["max_good_gamma"],
        "zmod37_false_accept_pairs": z37["false_accept_pairs"],
        "zmod37_bound_2m_over_r_num": 24,
        "zmod37_bound_2m_over_r_den": 37,
        "zmod7_hiding_pairs": z7_hiding,
        "zmod7_batch_tests": z7_batch_tests,
        "zmod7_batch_max_hits": z7_batch_max,
        "fft_curve_p": p_fft,
        "fft_curve_r": r_fft,
        "fft_acc_wraparound_ok": fft_acc,
    }
    assert all_ok
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
