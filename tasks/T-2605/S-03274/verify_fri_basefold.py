#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for FRILowDegreeAndBaseFold (Library #60)."""
import itertools
import json
import random
import time

P = 97  # prime field F_97 (has multiplicative subgroup of order 16, 32, 96)


def poly_eval(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % P
    return acc


def fri_fold_poly(coeffs, alpha):
    n = (len(coeffs) + 1) // 2
    out = [0] * n
    for i in range(n):
        ev = coeffs[2 * i] if 2 * i < len(coeffs) else 0
        od = coeffs[2 * i + 1] if 2 * i + 1 < len(coeffs) else 0
        out[i] = (ev + alpha * od) % P
    return out


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122160)
    inv2 = pow(2, -1, P)

    # 1. FRI 4-round recursive folding on degree < 16 polynomial over F_97
    coeffs = [rng.randrange(P) for _ in range(16)]
    alphas = [rng.randrange(1, P) for _ in range(4)]
    cur = list(coeffs)
    coset_checks = 0
    for r in range(4):
        alpha = alphas[r]
        nxt = fri_fold_poly(cur, alpha)
        assert len(nxt) == len(cur) // 2
        # Check coset identity across 10 nonzero points
        for x in range(1, 11):
            px = poly_eval(cur, x)
            pmx = poly_eval(cur, (-x) % P)
            lhs = poly_eval(nxt, (x * x) % P)
            rhs = ((px + pmx) * inv2 + alpha * (px - pmx) * pow((2 * x) % P, -1, P)) % P
            assert lhs == rhs
            coset_checks += 1
        cur = nxt
    assert len(cur) == 1  # reduced to constant!

    # 2. FRI single-coset soundness against cheating (v_pos, v_neg)
    x0 = 5
    v_pos_bad = (poly_eval(coeffs, x0) + 1) % P
    v_neg_ok = poly_eval(coeffs, (-x0) % P)
    false_alphas = 0
    for alpha in range(P):
        claimed = ((v_pos_bad + v_neg_ok) * inv2 + alpha * (v_pos_bad - v_neg_ok) * pow((2 * x0) % P, -1, P)) % P
        true_val = poly_eval(fri_fold_poly(coeffs, alpha), (x0 * x0) % P)
        if claimed == true_val:
            false_alphas += 1
    assert false_alphas <= 1

    # 3. BaseFold 4-round foldable linear code == multilinear evaluation!
    k = 4
    enc0_scale = 7  # linear base code enc0(x) = 7 * x
    # Nonzero twiddle tables for levels 0..3
    T = [{b: rng.randrange(1, P) for b in itertools.product((0, 1), repeat=lvl)} for lvl in range(k)]

    def bf_enc(lvl, m):
        if lvl == 0:
            return {(): (enc0_scale * m[()]) % P}
        mL = {b: m[(0,) + b] for b in itertools.product((0, 1), repeat=lvl - 1)}
        mR = {b: m[(1,) + b] for b in itertools.product((0, 1), repeat=lvl - 1)}
        cL = bf_enc(lvl - 1, mL)
        cR = bf_enc(lvl - 1, mR)
        out = {}
        for j in itertools.product((0, 1), repeat=lvl - 1):
            tw = T[lvl - 1][j]
            out[(0,) + j] = (cL[j] + tw * cR[j]) % P
            out[(1,) + j] = (cL[j] - tw * cR[j]) % P
        return out

    m_msg = {b: rng.randrange(P) for b in itertools.product((0, 1), repeat=k)}
    rs = [rng.randrange(P) for _ in range(k)]
    cw = bf_enc(k, m_msg)
    cur_cw = cw
    cur_m = m_msg
    for lvl in range(k, 0, -1):
        r = rs[k - lvl]
        nxt_cw = {}
        nxt_m = {}
        for j in itertools.product((0, 1), repeat=lvl - 1):
            c0, c1 = cur_cw[(0,) + j], cur_cw[(1,) + j]
            tw = T[lvl - 1][j]
            nxt_cw[j] = ((1 - r) * (c0 + c1) * inv2 + r * (c0 - c1) * pow((2 * tw) % P, -1, P)) % P
            nxt_m[j] = ((1 - r) * cur_m[(0,) + j] + r * cur_m[(1,) + j]) % P
        assert nxt_cw == bf_enc(lvl - 1, nxt_m)
        cur_cw, cur_m = nxt_cw, nxt_m
    assert cur_cw[()] == (enc0_scale * cur_m[()]) % P

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field_p": P,
        "fri_rounds": 4,
        "fri_coset_checks": coset_checks,
        "fri_false_alphas": false_alphas,
        "basefold_depth_k": k,
        "basefold_mle_exact": True,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
