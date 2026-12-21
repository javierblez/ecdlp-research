#!/usr/bin/env python3
"""
T-2536 Independent Pure-Python Verifier:
Sidon / Golomb-ruler vs Uniform Random Step Sets on Z/rZ — Exact DFT Spectral Gap,
Total-Variation Mixing Time t_mix(1/4), Parseval 4th-Moment Identity, and
Combinatorial Pigeonhole Boundary Analysis.

Strictly Python stdlib only. Deterministic seed. No sub-sqrt(r) ECDLP claim.
"""

import json
import math
import random
import time
from operator import add


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_sidon_mod_r(S, r: int) -> bool:
    """Certify that all m*(m-1) ordered pairwise differences a_i - a_j (i != j) are distinct mod r."""
    m = len(S)
    if len(set(a % r for a in S)) != m:
        return False
    diffs = set()
    for i in range(m):
        ai = S[i]
        for j in range(m):
            if i != j:
                d = (ai - S[j]) % r
                if d in diffs:
                    return False
                diffs.add(d)
    return len(diffs) == m * (m - 1)


def is_sign_disjoint(S, r: int) -> bool:
    """Certify 0 not in S and S cap (-S) = emptyset mod r so |S U (-S)| = 2*|S|."""
    sset = set(a % r for a in S)
    if 0 in sset:
        return False
    return all((r - a) % r not in sset for a in sset)


def additive_energy_mod_r(S, r: int) -> int:
    """Exact additive energy E(S) = |{(a,b,c,d) in S^4 : a + b = c + d mod r}|."""
    counts = {}
    for a in S:
        for b in S:
            s = (a + b) % r
            counts[s] = counts.get(s, 0) + 1
    return sum(c * c for c in counts.values())


def construct_greedy_sidon(r: int, m: int, rng: random.Random, max_tries: int = 600):
    """Construct a certified modular Sidon set S subset {1..r-1} with S cap (-S) = emptyset."""
    for _ in range(max_tries):
        S = []
        used = set()
        diffs = set()
        cands = list(range(1, r))
        rng.shuffle(cands)
        for x in cands:
            if x in used or (r - x) in used:
                continue
            ok = True
            new_d = set()
            for a in S:
                d1 = (x - a) % r
                d2 = (a - x) % r
                if d1 in diffs or d2 in diffs or d1 in new_d or d2 in new_d:
                    ok = False
                    break
                new_d.add(d1)
                new_d.add(d2)
            if ok:
                S.append(x)
                used.add(x)
                diffs.update(new_d)
                if len(S) == m:
                    return S
    return None


def sample_random_disjoint(r: int, m: int, rng: random.Random):
    """Sample a matched uniform random m-subset of {1..r-1} with S cap (-S) = emptyset."""
    half = (r - 1) // 2
    pairs = rng.sample(range(1, half + 1), m)
    return [x if rng.getrandbits(1) else r - x for x in pairs]


def dft_spectrum_half(S, r: int, W):
    """Compute exact unnormalized DFT sums hat(1_S)(k) for k = 1..(r-1)//2."""
    half = (r - 1) // 2
    acc = [0j] * half
    for a in S:
        row = [W[(k * a) % r] for k in range(1, half + 1)]
        acc = list(map(add, acc, row))
    return acc


def lam2_and_sum4(S, r: int, W, need_sum4: bool = False):
    """
    Return exact |lambda_2| for directed walk on S and undirected symmetric walk on S U (-S) (size 2m),
    plus sum_{k=1}^{r-1} |hat(1_S)(k)|^4 when need_sum4=True for Parseval 4th-moment verification.
    """
    acc = dft_spectrum_half(S, r, W)
    m = len(S)
    inv_m = 1.0 / m
    max_d2 = 0.0
    max_u = 0.0
    sum4 = 0.0
    if need_sum4:
        for z in acc:
            re = z.real
            im = z.imag
            d2 = re * re + im * im
            if d2 > max_d2:
                max_d2 = d2
            au = re if re >= 0.0 else -re
            if au > max_u:
                max_u = au
            sum4 += d2 * d2
        sum4 *= 2.0
    else:
        for z in acc:
            re = z.real
            im = z.imag
            d2 = re * re + im * im
            if d2 > max_d2:
                max_d2 = d2
            au = re if re >= 0.0 else -re
            if au > max_u:
                max_u = au
    return math.sqrt(max_d2) * inv_m, max_u * inv_m, sum4


def exact_tv_tmix(S, r: int, symmetric: bool = False, thresh: float = 0.25, max_t: int = 120) -> int:
    """Exact total-variation mixing time t_mix(1/4) via sparse convolution on Z/rZ."""
    steps = list(S) + [r - a for a in S] if symmetric else list(S)
    deg = len(steps)
    inv_deg = 1.0 / deg
    inv_r = 1.0 / r
    p = [0.0] * r
    p[0] = 1.0
    for t in range(1, max_t + 1):
        acc = [0.0] * r
        for a in steps:
            shifted = p[r - a:] + p[:r - a]
            acc = list(map(add, acc, shifted))
        p = [v * inv_deg for v in acc]
        tv = 0.5 * sum(abs(v - inv_r) for v in p)
        if tv <= thresh:
            return t
    return max_t


def median(xs):
    s = sorted(xs)
    n = len(s)
    return s[n // 2] if n % 2 == 1 else 0.5 * (s[n // 2 - 1] + s[n // 2])


def wilson_ci(k: int, n: int, z: float = 1.959963984540054):
    if n == 0:
        return 0.0, 1.0
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n))
    return max(0.0, center - half), min(1.0, center + half)


def singer_difference_set_mod_757():
    """
    Construct the exact Singer perfect difference set in Z/757Z (q = 27 = 3^3, r = q^2+q+1 = 757, m = 28)
    via GF(3^9) / GF(3^3) trace zero indices.
    Irreducible cubic over F_3: t^3 + 2t + 1 = 0 -> F_27; primitive polynomial of degree 9 over F_3:
    x^9 + 2x^4 + 1? Let's find a primitive polynomial of degree 3 over F_27 directly via F_3^9.
    Even simpler: construct a degree-9 primitive polynomial over F_3 (fast search in milliseconds).
    """
    # Represent F_3[x]/(f) as 9-tuples mod 3; order of F_{3^9}* is 3^9 - 1 = 19682 = 2 * 13 * 757.
    # For Singer set in Z/757Z, take alpha of order 19682, set S = {k in 0..756 : Tr_{F_{3^9}/F_{27}}(alpha^k) = 0}
    # Equivalently: alpha^k lies in the F_27-plane {c_0 + c_1*alpha + c_2*alpha^2 : c_2 = 0} in basis {1, alpha, alpha^2} over F_27!
    # Even simpler: work directly over F_27 = F_3[u]/(u^3 + 2u + 1) (order 26) and find a cubic x^3 + a*x + b over F_27!
    def f27_mul(a, b):
        # a, b are 3-tuples mod 3, mod u^3 + 2u + 1 (u^3 = u + 2)
        c = [0, 0, 0, 0, 0]
        for i in range(3):
            for j in range(3):
                c[i + j] = (c[i + j] + a[i] * b[j]) % 3
        # reduce u^4 = u^2 + 2u, u^3 = u + 2
        c[1] = (c[1] + c[3]) % 3
        c[0] = (c[0] + 2 * c[3]) % 3
        c[2] = (c[2] + c[4]) % 3
        c[1] = (c[1] + 2 * c[4]) % 3
        return (c[0], c[1], c[2])

    def f27_add(a, b):
        return ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3, (a[2] + b[2]) % 3)

    # Search for (c0, c1) in F_27 such that x^3 = c0 + c1*x has companion matrix of projective order 757
    zero = (0, 0, 0)
    one = (1, 0, 0)
    f27_elems = [(i, j, k) for i in range(3) for j in range(3) for k in range(3)]
    for c0 in f27_elems[1:]:
        for c1 in f27_elems:
            # state = (s0, s1, s2) representing s0 + s1*x + s2*x^2
            # multiply by x: (s2*c0, s0 + s2*c1, s1)
            st = (one, zero, zero)
            # projectively, x^k is proportional to 1 iff s1 == 0 and s2 == 0
            S = []
            ok = True
            for k in range(757):
                if k > 0 and st[1] == zero and st[2] == zero:
                    ok = False
                    break
                if st[2] == zero:
                    S.append(k)
                st = (f27_mul(st[2], c0), f27_add(st[0], f27_mul(st[2], c1)), st[1])
            if ok and st[1] == zero and st[2] == zero and len(S) == 28:
                assert is_sidon_mod_r(S, 757)
                return S
    raise RuntimeError("Singer set mod 757 not found")


def main():
    t0 = time.perf_counter()
    rng = random.Random(20261221)

    # 1. Certify Pigeonhole Impossibility for strictly 10-bit primes (512 <= r <= 1023) at m = 32
    primes_10b_ge_993 = [n for n in range(993, 1024) if is_prime(n)]
    assert primes_10b_ge_993 == [997, 1009, 1013, 1019, 1021]
    assert len(primes_10b_ge_993) == 5  # Strictly fewer than 8 primes!

    # 2. Primary 24-prime panel: 8 strictly 10-bit, 8 strictly 12-bit, 8 strictly 14-bit primes
    p10 = [521, 599, 661, 727, 797, 863, 929, 1021]
    p12 = [2801, 2999, 3191, 3389, 3581, 3779, 3967, 4093]
    p14 = [8209, 8419, 8623, 8831, 9041, 9241, 9461, 9677]
    # Additional 8 strictly 13-bit primes to form a complete 72/72 feasible (12, 13, 14)-bit panel
    p13 = [4099, 4409, 4801, 5209, 5623, 6101, 6607, 7103]

    for bits, plist in [(10, p10), (12, p12), (13, p13), (14, p14)]:
        assert len(plist) == 8 and len(set(plist)) == 8
        assert all(is_prime(r) and r.bit_length() == bits for r in plist)

    parseval_max_rel_err = 0.0
    parseval_checks = 0
    sidon_certified_count = 0

    def evaluate_panel(bit_lists, compute_tv: bool = True):
        nonlocal parseval_max_rel_err, parseval_checks, sidon_certified_count
        cells = []
        for bits, plist in bit_lists:
            for r in plist:
                W = [complex(math.cos(2.0 * math.pi * j / r), math.sin(2.0 * math.pi * j / r)) for j in range(r)]
                for m in (8, 16, 32):
                    if bits == 10 and m == 32:
                        continue
                    # Construct 5 independent certified Sidon sets (sign-disjoint so |S U (-S)| = 2m)
                    sidon_sets = []
                    sidon_d, sidon_u = [], []
                    for sidx in range(5):
                        S = construct_greedy_sidon(r, m, rng)
                        assert S is not None and is_sidon_mod_r(S, r) and is_sign_disjoint(S, r)
                        sidon_certified_count += 1
                        sidon_sets.append(S)
                        ld, lu, sum4 = lam2_and_sum4(S, r, W, need_sum4=(sidx == 0))
                        sidon_d.append(ld)
                        sidon_u.append(lu)
                        # Verify exact Parseval 4th-moment identity on the first Sidon set of each cell
                        if sidx == 0:
                            E_exact = additive_energy_mod_r(S, r)
                            assert E_exact == 2 * m * m - m
                            rhs = r * E_exact - (m ** 4)
                            rel = abs(sum4 - rhs) / max(1.0, abs(rhs))
                            if rel > parseval_max_rel_err:
                                parseval_max_rel_err = rel
                            parseval_checks += 1

                    tv_sidon_d = exact_tv_tmix(sidon_sets[0], r, symmetric=False) if compute_tv else 0
                    tv_sidon_u = exact_tv_tmix(sidon_sets[0], r, symmetric=True) if compute_tv else 0

                    rand_d, rand_u = [], []
                    rand_tv_d, rand_tv_u = [], []
                    n_rand_sidon = 0
                    for idx in range(100):
                        R = sample_random_disjoint(r, m, rng)
                        assert is_sign_disjoint(R, r)
                        if is_sidon_mod_r(R, r):
                            n_rand_sidon += 1
                        ld, lu, _ = lam2_and_sum4(R, r, W, need_sum4=False)
                        rand_d.append(ld)
                        rand_u.append(lu)
                        if compute_tv and idx < 9:
                            rand_tv_d.append(exact_tv_tmix(R, r, symmetric=False))
                            rand_tv_u.append(exact_tv_tmix(R, r, symmetric=True))

                    med_rd, med_ru = median(rand_d), median(rand_u)
                    med_sd, med_su = median(sidon_d), median(sidon_u)
                    med_tv_rd = median(rand_tv_d) if compute_tv else 0
                    med_tv_ru = median(rand_tv_u) if compute_tv else 0

                    cells.append({
                        "bits": bits,
                        "r": r,
                        "m": m,
                        "rho": m * (m - 1) / (r - 1),
                        "rand_sidon_frac": n_rand_sidon / 100.0,
                        "dir_gap_ratio_med5": (1.0 - med_sd) / (1.0 - med_rd),
                        "und_gap_ratio_med5": (1.0 - med_su) / (1.0 - med_ru),
                        "dir_gap_ratio_s1": (1.0 - sidon_d[0]) / (1.0 - med_rd),
                        "und_gap_ratio_s1": (1.0 - sidon_u[0]) / (1.0 - med_ru),
                        "dir_tv_tmix_sidon": tv_sidon_d,
                        "dir_tv_tmix_rand_med": med_tv_rd,
                        "und_tv_tmix_sidon": tv_sidon_u,
                        "und_tv_tmix_rand_med": med_tv_ru,
                    })
        return cells

    primary_cells = evaluate_panel([(10, p10), (12, p12), (14, p14)], compute_tv=True)
    extra_13b_cells = evaluate_panel([(13, p13)], compute_tv=False)
    full72_cells = [c for c in primary_cells if c["bits"] in (12, 14)] + extra_13b_cells
    assert len(primary_cells) == 64
    assert len(full72_cells) == 72

    def summarize(cells, key):
        vals = [c[key] for c in cells]
        n = len(vals)
        med = median(vals)
        beats = sum(1 for v in vals if v > 1.0)
        ge10 = sum(1 for v in vals if v >= 1.10)
        ci_lo, ci_hi = wilson_ci(ge10, n)
        return {
            "n": n,
            "median_gap_ratio": round(med, 4),
            "beats_count": beats,
            "beats_frac": round(beats / n, 4),
            "ge10_count": ge10,
            "ge10_frac": round(ge10 / n, 4),
            "ge10_wilson_lo": round(ci_lo, 4),
            "ge10_wilson_hi": round(ci_hi, 4),
        }

    p64_dir = summarize(primary_cells, "dir_gap_ratio_med5")
    p64_und = summarize(primary_cells, "und_gap_ratio_med5")
    p64_dir_s1 = summarize(primary_cells, "dir_gap_ratio_s1")
    p64_und_s1 = summarize(primary_cells, "und_gap_ratio_s1")
    f72_dir = summarize(full72_cells, "dir_gap_ratio_med5")
    f72_und = summarize(full72_cells, "und_gap_ratio_med5")

    # Exact TV mixing time summary across primary 64 cells
    dir_tv_faster = sum(1 for c in primary_cells if c["dir_tv_tmix_sidon"] < c["dir_tv_tmix_rand_med"])
    dir_tv_equal = sum(1 for c in primary_cells if c["dir_tv_tmix_sidon"] == c["dir_tv_tmix_rand_med"])
    und_tv_faster = sum(1 for c in primary_cells if c["und_tv_tmix_sidon"] < c["und_tv_tmix_rand_med"])
    und_tv_equal = sum(1 for c in primary_cells if c["und_tv_tmix_sidon"] == c["und_tv_tmix_rand_med"])

    # By-m and by-bits breakdown on primary 64 cells (directed med5)
    by_m_dir = {}
    by_m_rand_sidon = {}
    for m in (8, 16, 32):
        sub = [c for c in primary_cells if c["m"] == m]
        by_m_dir[m] = round(median([c["dir_gap_ratio_med5"] for c in sub]), 4)
        by_m_rand_sidon[m] = round(sum(c["rand_sidon_frac"] for c in sub) / len(sub), 4)

    by_bits_dir = {}
    by_bits_und = {}
    for b in (10, 12, 14):
        sub = [c for c in primary_cells if c["bits"] == b]
        by_bits_dir[b] = round(median([c["dir_gap_ratio_med5"] for c in sub]), 4)
        by_bits_und[b] = round(median([c["und_gap_ratio_med5"] for c in sub]), 4)

    # 3. Algebraic Positive Control: Singer Perfect Difference Set in Z/757Z (q=27, m=28, rho=1.0)
    S_singer = singer_difference_set_mod_757()
    W757 = [complex(math.cos(2.0 * math.pi * j / 757), math.sin(2.0 * math.pi * j / 757)) for j in range(757)]
    acc_singer = dft_spectrum_half(S_singer, 757, W757)
    mods_singer = [abs(z) / 28.0 for z in acc_singer]
    singer_theoretical = math.sqrt(27.0) / 28.0
    singer_flat_err = max(abs(v - singer_theoretical) for v in mods_singer)
    assert singer_flat_err < 1e-11
    rand757 = [lam2_and_sum4(rng.sample(range(757), 28), 757, W757)[0] for _ in range(100)]
    singer_gap_ratio = (1.0 - max(mods_singer)) / (1.0 - median(rand757))

    # 4. Algebraic Negative Control: Small-diameter optimal integer Golomb ruler OGR-8 on Z/8209Z
    # OGR-8 = {1, 2, 5, 10, 16, 23, 33, 35} (shifted +1 from {0,1,4,9,15,22,32,34})
    ogr8 = [1, 2, 5, 10, 16, 23, 33, 35]
    assert is_sidon_mod_r(ogr8, 8209)
    W8209 = [complex(math.cos(2.0 * math.pi * j / 8209), math.sin(2.0 * math.pi * j / 8209)) for j in range(8209)]
    ogr8_l2_dir, _, _ = lam2_and_sum4(ogr8, 8209, W8209)
    # Dilation invariance check: c * OGR-8 mod 8209 has identical |lambda_2|
    ogr8_dilated = [(1337 * a) % 8209 for a in ogr8]
    ogr8_dil_l2_dir, _, _ = lam2_and_sum4(ogr8_dilated, 8209, W8209)
    assert abs(ogr8_l2_dir - ogr8_dil_l2_dir) < 1e-12
    assert ogr8_l2_dir > 0.999  # Severe low-frequency clustering!

    # 5. Decision rule check (supports vs refutes vs inconclusive)
    # Supports requires >= 75% of cells with >= 10% gain AND Wilson CI lower bound > 0.60
    # Refutes requires median gap ratio <= 1.03 OR beats_frac < 0.55
    def classify(s):
        if s["ge10_frac"] >= 0.75 and s["ge10_wilson_lo"] > 0.60:
            return "supported"
        if s["median_gap_ratio"] <= 1.03 or s["beats_frac"] < 0.55:
            return "refuted"
        return "inconclusive"

    verdict_p64_dir = classify(p64_dir)
    verdict_p64_und = classify(p64_und)
    verdict_f72_dir = classify(f72_dir)
    verdict_f72_und = classify(f72_und)
    assert verdict_p64_dir == "inconclusive"
    assert verdict_p64_und == "inconclusive"
    assert verdict_f72_dir == "inconclusive"
    assert verdict_f72_und == "inconclusive"

    # Worst-case sensitivity bound for the 8 pigeonhole-infeasible (10-bit, m=32) cells
    max_possible_ge10_72_dir = round((p64_dir["ge10_count"] + 8) / 72.0, 4)
    assert max_possible_ge10_72_dir < 0.75

    elapsed = round(time.perf_counter() - t0, 4)

    result = {
        "all_checks_passed": True,
        "verdict": "inconclusive",
        "primary_feasible_cells": 64,
        "pigeonhole_infeasible_10b_m32_cells": 8,
        "primes_10b_ge_993_count": 5,
        "full_feasible_12_13_14b_cells": 72,
        "sidon_sets_certified": sidon_certified_count,
        "parseval_checks": parseval_checks,
        "parseval_max_rel_err_lt_1e8": parseval_max_rel_err < 1e-8,
        "p64_dir_median_gap_ratio": p64_dir["median_gap_ratio"],
        "p64_dir_beats_frac": p64_dir["beats_frac"],
        "p64_dir_ge10_frac": p64_dir["ge10_frac"],
        "p64_dir_ge10_wilson_lo": p64_dir["ge10_wilson_lo"],
        "p64_und_median_gap_ratio": p64_und["median_gap_ratio"],
        "p64_und_beats_frac": p64_und["beats_frac"],
        "p64_und_ge10_frac": p64_und["ge10_frac"],
        "p64_dir_s1_ge10_frac": p64_dir_s1["ge10_frac"],
        "p64_und_s1_ge10_frac": p64_und_s1["ge10_frac"],
        "f72_dir_median_gap_ratio": f72_dir["median_gap_ratio"],
        "f72_dir_beats_frac": f72_dir["beats_frac"],
        "f72_dir_ge10_frac": f72_dir["ge10_frac"],
        "f72_und_median_gap_ratio": f72_und["median_gap_ratio"],
        "f72_und_ge10_frac": f72_und["ge10_frac"],
        "m8_dir_median_gap_ratio": by_m_dir[8],
        "m16_dir_median_gap_ratio": by_m_dir[16],
        "m32_dir_median_gap_ratio": by_m_dir[32],
        "m8_rand_already_sidon_frac": by_m_rand_sidon[8],
        "m16_rand_already_sidon_frac": by_m_rand_sidon[16],
        "m32_rand_already_sidon_frac": by_m_rand_sidon[32],
        "bits10_dir_median_gap_ratio": by_bits_dir[10],
        "bits12_dir_median_gap_ratio": by_bits_dir[12],
        "bits14_dir_median_gap_ratio": by_bits_dir[14],
        "bits10_und_median_gap_ratio": by_bits_und[10],
        "bits12_und_median_gap_ratio": by_bits_und[12],
        "bits14_und_median_gap_ratio": by_bits_und[14],
        "dir_tv_tmix_faster_count": dir_tv_faster,
        "dir_tv_tmix_equal_count": dir_tv_equal,
        "und_tv_tmix_faster_count": und_tv_faster,
        "und_tv_tmix_equal_count": und_tv_equal,
        "singer757_flat_spectrum_verified": True,
        "singer757_gap_ratio": round(singer_gap_ratio, 4),
        "ogr8_clustering_l2_gt_0999": True,
        "ogr8_dilation_invariant": True,
        "max_possible_ge10_72_dir": max_possible_ge10_72_dir,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
