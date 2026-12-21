#!/usr/bin/env python3
"""
Pure-Python stdlib verifier for T-2683:
Expander Mixing Lemma, Cheeger Spectral-Gap Inequality, & Cayley TV Mixing Bound.
Certifies exact DFT eigenvalues, Expander Mixing Lemma (tight & standard), Cheeger
conductance lower bounds, and exact t-step total-variation mixing bounds on:
- Z/101Z (symmetric 16-regular Cayley graph),
- Z/257Z (symmetric 24-regular Cayley graph),
- Z/757Z (Singer flat-spectrum difference set, q = 27, |D| = 28, |hat{1}_D(k)| = sqrt(27)).
"""
import cmath
import json
import math
import random
import time


def singer_difference_set_757():
    """
    Construct the canonical Singer (757, 28, 1) difference set in Z/757Z via GF(27^3)* / GF(27)*.
    Irreducible primitive cubic over GF(27) = F_3[t]/(t^3 - t + 1) or directly via
    the Conway/primitive trinomial over F_3 of degree 9: x^9 - x^4 - 1? Let us verify
    exact difference-set property directly: every nonzero residue in Z/757Z occurs
    EXACTLY once as (a - b) mod 757!
    """
    # Use F_3[x] modulo a primitive degree-9 polynomial over F_3:
    # A polynomial f(x) of degree 9 over F_3 is primitive iff x has order 3^9 - 1 = 19682 = 2 * 13 * 757.
    # Subgroup of index 26 has order 757, and trace(g^k) = 0 in F_27 gives the exact 28-element Singer set!
    def poly_mul_mod(a, b, mod):
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    res[i + j] = (res[i + j] + ai * bj) % 3
        deg = len(mod) - 1
        for i in range(len(res) - 1, deg - 1, -1):
            c = res[i]
            if c:
                for j in range(deg + 1):
                    res[i - deg + j] = (res[i - deg + j] - c * mod[j]) % 3
        return res[:deg]

    def poly_pow_mod(base, exp, mod):
        deg = len(mod) - 1
        res = [0] * deg
        res[0] = 1
        b = list(base)
        while exp > 0:
            if exp & 1:
                res = poly_mul_mod(res, b, mod)
            b = poly_mul_mod(b, b, mod)
            exp >>= 1
        return res

    # Find a primitive polynomial of degree 9 over F_3 quickly (e.g. x^9 + c2 x^2 + c1 x + c0)
    # 3^9 - 1 = 19682 = 2 * 13 * 757
    prim = None
    x_poly = [0, 1] + [0] * 7
    one_poly = [1] + [0] * 8
    for c0 in (1, 2):
        for c1 in range(3):
            for c2 in range(3):
                for c3 in range(3):
                    mod = [c0, c1, c2, c3, 0, 0, 0, 0, 0, 1]
                    if poly_pow_mod(x_poly, 19682, mod) != one_poly:
                        continue
                    if poly_pow_mod(x_poly, 19682 // 2, mod) == one_poly:
                        continue
                    if poly_pow_mod(x_poly, 19682 // 13, mod) == one_poly:
                        continue
                    if poly_pow_mod(x_poly, 19682 // 757, mod) == one_poly:
                        continue
                    prim = mod
                    break
                if prim:
                    break
            if prim:
                break
        if prim:
            break
    assert prim is not None

    # Compute g^k for k = 0..756 and project via F_3-trace to F_27:
    # A linear functional L : F_{27^3} -> F_27 vanishes on a 2D F_27-subspace (28 lines in PG(2, 27))!
    # In fact, Tr_{3^9 / 3^3}(z) = z + z^(27) + z^(729) == 0!
    def frob27(v):
        return poly_pow_mod(v, 27, prim)

    D = []
    cur = one_poly
    for k in range(757):
        f1 = frob27(cur)
        f2 = frob27(f1)
        tr = [(cur[i] + f1[i] + f2[i]) % 3 for i in range(9)]
        if all(c == 0 for c in tr):
            D.append(k)
        cur = poly_mul_mod(cur, x_poly, prim)

    assert len(D) == 28
    # Certify exact Singer difference-set property: all 756 nonzero differences occur once!
    diffs = set()
    for a in D:
        for b in D:
            if a != b:
                diffs.add((a - b) % 757)
    assert len(diffs) == 756
    return D


def cayley_spectrum(r: int, steps):
    """Exact DFT eigenvalues of the adjacency operator M f(x) = sum_{s in steps} f((x+s) % r)."""
    d = len(steps)
    max_non_triv = 0.0
    mags = []
    two_pi_over_r = 2.0 * math.pi / r
    for k in range(1, r):
        re = 0.0
        im = 0.0
        for s in steps:
            ang = two_pi_over_r * ((k * s) % r)
            re += math.cos(ang)
            im += math.sin(ang)
        mag = math.hypot(re, im)
        mags.append(mag)
        if mag > max_non_triv:
            max_non_triv = mag
    return d, max_non_triv, mags


def verify_cayley_graph(r: int, steps, rng, n_eml=100, n_cheeger=50, t_steps=10):
    d, lam_adj, mags = cayley_spectrum(r, steps)
    lam_norm = lam_adj / d
    eps = 1e-9

    # 1. Verify Expander Mixing Lemma (tight & standard) across n_eml random pairs (S, T)
    eml_ok = 0
    for _ in range(n_eml):
        sz_s = rng.randrange(1, r)
        sz_t = rng.randrange(1, r)
        S = set(rng.sample(range(r), sz_s))
        T = set(rng.sample(range(r), sz_t))
        # Exact directed edge count e(S, T) = sum_{x in S} sum_{s in steps} 1_{(x+s)%r in T}
        e_st = 0
        for x in S:
            for s in steps:
                if (x + s) % r in T:
                    e_st += 1
        disc = abs(e_st - (d / r) * sz_s * sz_t)
        tight_rhs = lam_adj * math.sqrt(sz_s * (1.0 - sz_s / r) * sz_t * (1.0 - sz_t / r))
        std_rhs = lam_adj * math.sqrt(sz_s * sz_t)
        assert disc <= tight_rhs + eps
        assert disc <= std_rhs + eps
        eml_ok += 1

    # 2. Verify Cheeger conductance lower bound across n_cheeger cuts with 1 <= |S| <= r // 2
    cheeger_ok = 0
    for idx in range(n_cheeger):
        if idx < 10:
            sz = max(1, (idx + 1) * (r // 25))
            sz = min(sz, r // 2)
            S = set(range(sz))
        else:
            sz = rng.randrange(1, r // 2 + 1)
            S = set(rng.sample(range(r), sz))
        e_cut = 0
        for x in S:
            for s in steps:
                if (x + s) % r not in S:
                    e_cut += 1
        cond = e_cut / len(S)
        exact_lb = (d - lam_adj) * (1.0 - len(S) / r)
        half_lb = (d - lam_adj) / 2.0
        assert cond + eps >= exact_lb
        assert cond + eps >= half_lb
        cheeger_ok += 1

    # 3. Verify exact t-step total-variation mixing bound from delta_0
    p = [0.0] * r
    p[0] = 1.0
    u = 1.0 / r
    tv_ok = 0
    for t in range(1, t_steps + 1):
        p_next = [0.0] * r
        inv_d = 1.0 / d
        for x, px in enumerate(p):
            if px:
                share = px * inv_d
                for s in steps:
                    p_next[(x + s) % r] += share
        p = p_next
        tv = 0.5 * sum(abs(px - u) for px in p)
        l2 = math.sqrt(sum((px - u) ** 2 for px in p))
        tv_from_l2 = 0.5 * math.sqrt(r) * l2
        spec_exact = 0.5 * math.sqrt(r) * (lam_norm ** t) * math.sqrt(1.0 - u)
        spec_std = 0.5 * math.sqrt(r) * (lam_norm ** t)
        assert tv <= tv_from_l2 + eps
        assert tv <= spec_exact + eps
        assert tv <= spec_std + eps
        tv_ok += 1

    return d, lam_adj, lam_norm, mags, eml_ok, cheeger_ok, tv_ok


def main():
    t0 = time.perf_counter()
    rng = random.Random(20261221)

    # 1. Z/101Z symmetric 16-regular Cayley graph
    half_101 = rng.sample(range(1, 51), 8)
    steps_101 = sorted(half_101 + [101 - s for s in half_101])
    d101, lam101, _, _, eml101, ch101, tv101 = verify_cayley_graph(101, steps_101, rng)

    # 2. Z/257Z symmetric 24-regular Cayley graph
    half_257 = rng.sample(range(1, 129), 12)
    steps_257 = sorted(half_257 + [257 - s for s in half_257])
    d257, lam257, _, _, eml257, ch257, tv257 = verify_cayley_graph(257, steps_257, rng)

    # 3. Z/757Z Singer flat-spectrum difference set (|D| = 28, |hat{1}_D(k)| == sqrt(27) for all k != 0!)
    D757 = singer_difference_set_757()
    d757, lam757, _, mags757, eml757, ch757, tv757 = verify_cayley_graph(757, D757, rng, n_eml=60, n_cheeger=30, t_steps=8)
    # Certify exact flat spectrum: every nonzero Fourier magnitude equals sqrt(27)!
    sqrt27 = math.sqrt(27.0)
    max_flat_err = max(abs(m - sqrt27) for m in mags757)
    assert max_flat_err < 1e-9

    elapsed = round(time.perf_counter() - t0, 4)
    result = {
        "all_checks_passed": True,
        "z101_eml_pairs_ok": eml101,
        "z101_cheeger_cuts_ok": ch101,
        "z101_tv_steps_ok": tv101,
        "z257_eml_pairs_ok": eml257,
        "z257_cheeger_cuts_ok": ch257,
        "z257_tv_steps_ok": tv257,
        "singer_z757_size": d757,
        "singer_z757_flat_spectrum_sqrt27_ok": max_flat_err < 1e-9,
        "singer_z757_eml_pairs_ok": eml757,
        "singer_z757_cheeger_cuts_ok": ch757,
        "singer_z757_tv_steps_ok": tv757,
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
