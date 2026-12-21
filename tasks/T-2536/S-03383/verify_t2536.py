#!/usr/bin/env python3
"""
T-2536: Sidon/Golomb-ruler vs uniform random step sets: exact DFT spectral gap
and total-variation mixing time of m-step Cayley walks on Z/rZ.

Pure-Python + NumPy (with stdlib fallback) deterministic verifier (< 30s).
"""
import cmath
import json
import math
import random
import time

try:
    import numpy as np
    HAS_NP = True
except ImportError:
    HAS_NP = False


PRIMES_BY_BITS = {
    10: [521, 599, 653, 719, 787, 853, 919, 1019],
    12: [2053, 2333, 2609, 2897, 3181, 3467, 3761, 4093],
    14: [8209, 9221, 10243, 11273, 12289, 13313, 14341, 16381],
}
MS = [8, 16, 32]
N_RANDOM = 100


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def is_sidon_mod(S, r: int) -> bool:
    if len(set(S)) != len(S):
        return False
    diffs = set()
    for i, a in enumerate(S):
        for j, b in enumerate(S):
            if i != j:
                d = (a - b) % r
                if d in diffs:
                    return False
                diffs.add(d)
    return True


def additive_energy_mod(S, r: int) -> int:
    counts = {}
    for a in S:
        for b in S:
            s = (a + b) % r
            counts[s] = counts.get(s, 0) + 1
    return sum(c * c for c in counts.values())


def construct_modular_sidon(r: int, m: int, seed: int):
    """Construct a uniformly spread modular Sidon set S subset Z/rZ of size m."""
    if m * (m - 1) > r - 1:
        return None, "pigeonhole_impossible"
    rng = random.Random(seed)
    # Phase 1: randomized greedy in Z/rZ
    max_tries = 150 if (m * m) * 3 < r else 400
    for _ in range(max_tries):
        S = [rng.randrange(r)]
        diffs = set()
        cand = [x for x in range(r) if x != S[0]]
        rng.shuffle(cand)
        for x in cand:
            ok = True
            nd = set()
            for s in S:
                d1 = (x - s) % r
                d2 = (s - x) % r
                if d1 in diffs or d2 in diffs or d1 in nd or d2 in nd or d1 == d2:
                    ok = False
                    break
                nd.add(d1)
                nd.add(d2)
            if ok:
                S.append(x)
                diffs.update(nd)
                if len(S) == m:
                    return sorted(S), "random_modular_sidon"
    # Phase 2: Ruzsa / Erdős-Turán algebraic Sidon set with random modular affine map
    # For prime p >= m, a_k = (2*p*k + (k^2 mod p)) is an integer Sidon set in [0, 2*p^2).
    # For Bose-Chowla / Mian-Chowla compact integer Golomb ruler:
    G = [0]
    gdiffs = set()
    x = 1
    while len(G) < m and x < r:
        ok = True
        nd = set()
        for s in G:
            d1 = (x - s) % r
            d2 = (s - x) % r
            if d1 in gdiffs or d2 in gdiffs or d1 in nd or d2 in nd or d1 == d2:
                ok = False
                break
            nd.add(d1)
            nd.add(d2)
        if ok:
            G.append(x)
            gdiffs.update(nd)
        x += 1
    if len(G) == m and is_sidon_mod(G, r):
        # Multiply by random nonzero c mod r (automorphism of Z/rZ, preserves Sidon & spectrum)
        c = rng.randrange(1, r)
        S = sorted((c * g) % r for g in G)
        if is_sidon_mod(S, r):
            return S, "golomb_modular_sidon"
    return None, "search_exhausted"


def dft_spectrum(S, r: int, symmetric: bool = False):
    """Exact DFT eigenvalues of the Cayley step distribution on Z/rZ."""
    m = len(S)
    if HAS_NP:
        vec = np.zeros(r, dtype=np.float64)
        if not symmetric:
            for a in S:
                vec[a % r] += 1.0 / m
        else:
            for a in S:
                vec[a % r] += 0.5 / m
                vec[(-a) % r] += 0.5 / m
        lam = np.fft.fft(vec)
        mods = np.abs(lam[1:])
        idx = int(np.argmax(mods)) + 1
        lam2 = float(mods[idx - 1])
        return lam, lam2, idx
    else:
        # Pure-Python exact DFT fallback
        lam = [0j] * r
        for k in range(r):
            acc = 0j
            for a in S:
                ang = -2.0 * math.pi * ((k * a) % r) / r
                if not symmetric:
                    acc += complex(math.cos(ang), math.sin(ang))
                else:
                    acc += complex(math.cos(ang), 0.0)
            lam[k] = acc / m
        best_k = 1
        best_v = abs(lam[1])
        for k in range(2, r):
            v = abs(lam[k])
            if v > best_v:
                best_v = v
                best_k = k
        return lam, best_v, best_k


def exact_tv_mixing_time(lam, r: int, eps: float = 0.25, max_t: int = 2000) -> int:
    """Exact total-variation mixing time t_mix(eps) = min{t >= 1 : ||mu^{*t} - U||_TV <= eps}."""
    if HAS_NP:
        # Binary search using inverse FFT of lam^t
        def tv_at(t: int) -> float:
            p = np.fft.ifft(lam ** t).real
            return 0.5 * float(np.sum(np.abs(p - 1.0 / r)))
        if tv_at(1) <= eps:
            return 1
        lo, hi = 1, 2
        while hi < max_t and tv_at(hi) > eps:
            lo = hi
            hi = min(max_t, hi * 2)
        if tv_at(hi) > eps:
            return max_t
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if tv_at(mid) <= eps:
                hi = mid
            else:
                lo = mid
        return hi
    return -1


def pure_python_dft_at(S, r: int, k: int, symmetric: bool = False) -> float:
    m = len(S)
    acc = 0j
    for a in S:
        ang = -2.0 * math.pi * ((k * a) % r) / r
        if not symmetric:
            acc += complex(math.cos(ang), math.sin(ang))
        else:
            acc += complex(math.cos(ang), 0.0)
    return abs(acc / m)


def wilson_ci_95(k: int, n: int):
    if n == 0:
        return (0.0, 0.0)
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2 * n)) / denom
    half = (z / denom) * math.sqrt(p * (1.0 - p) / n + z * z / (4 * n * n))
    return (max(0.0, center - half), min(1.0, center + half))


def main():
    t0 = time.time()
    all_primes = [p for bits in sorted(PRIMES_BY_BITS) for p in PRIMES_BY_BITS[bits]]
    assert len(all_primes) == 24 and all(is_prime(p) for p in all_primes)

    cells = []
    max_spot_err = 0.0
    infeasible_cells = []

    for bits in sorted(PRIMES_BY_BITS):
        for r in PRIMES_BY_BITS[bits]:
            for m in MS:
                S, method = construct_modular_sidon(r, m, seed=42 + r * 13 + m)
                if S is None:
                    infeasible_cells.append({
                        "bits": bits, "r": r, "m": m,
                        "reason": method, "m_times_m_minus_1": m * (m - 1), "r_minus_1": r - 1
                    })
                    continue

                assert is_sidon_mod(S, r), f"Sidon check failed for r={r}, m={m}"
                e_sidon = additive_energy_mod(S, r)
                assert e_sidon == 2 * m * m - m, f"Additive energy mismatch: {e_sidon} != {2*m*m - m}"

                lam_s_dir, lam2_s_dir, k_dir = dft_spectrum(S, r, symmetric=False)
                lam_s_sym, lam2_s_sym, k_sym = dft_spectrum(S, r, symmetric=True)
                # Pure-Python independent spot-check of |lambda_2|
                spot_dir = pure_python_dft_at(S, r, k_dir, symmetric=False)
                spot_sym = pure_python_dft_at(S, r, k_sym, symmetric=True)
                max_spot_err = max(max_spot_err, abs(spot_dir - lam2_s_dir), abs(spot_sym - lam2_s_sym))

                gap_s_dir = 1.0 - lam2_s_dir
                gap_s_sym = 1.0 - lam2_s_sym
                tmix_s_dir = exact_tv_mixing_time(lam_s_dir, r)
                tmix_s_sym = exact_tv_mixing_time(lam_s_sym, r)

                # 100 matched uniform random m-element step sets
                rng = random.Random(10000 + r * 37 + m)
                rand_gaps_dir = []
                rand_gaps_sym = []
                rand_tmix_dir = []
                rand_tmix_sym = []
                rand_energies = []
                for idx_r in range(N_RANDOM):
                    R = rng.sample(range(r), m)
                    lam_r_dir, lam2_r_dir, _ = dft_spectrum(R, r, symmetric=False)
                    lam_r_sym, lam2_r_sym, _ = dft_spectrum(R, r, symmetric=True)
                    rand_gaps_dir.append(1.0 - lam2_r_dir)
                    rand_gaps_sym.append(1.0 - lam2_r_sym)
                    if idx_r < 25:  # exact TV mixing time on 25 matched random sets per cell
                        rand_tmix_dir.append(exact_tv_mixing_time(lam_r_dir, r))
                        rand_tmix_sym.append(exact_tv_mixing_time(lam_r_sym, r))
                        rand_energies.append(additive_energy_mod(R, r))

                rand_gaps_dir.sort()
                rand_gaps_sym.sort()
                med_gap_dir = 0.5 * (rand_gaps_dir[49] + rand_gaps_dir[50])
                med_gap_sym = 0.5 * (rand_gaps_sym[49] + rand_gaps_sym[50])
                rand_tmix_dir.sort()
                rand_tmix_sym.sort()
                med_tmix_dir = rand_tmix_dir[len(rand_tmix_dir) // 2]
                med_tmix_sym = rand_tmix_sym[len(rand_tmix_sym) // 2]

                cells.append({
                    "bits": bits,
                    "r": r,
                    "m": m,
                    "method": method,
                    "E_sidon": e_sidon,
                    "mean_E_rand": round(sum(rand_energies) / len(rand_energies), 2),
                    "lam2_sidon_dir": round(lam2_s_dir, 6),
                    "gap_sidon_dir": round(gap_s_dir, 6),
                    "gap_rand_med_dir": round(med_gap_dir, 6),
                    "gap_ratio_dir": round(gap_s_dir / med_gap_dir, 6),
                    "tmix_sidon_dir": tmix_s_dir,
                    "tmix_rand_med_dir": med_tmix_dir,
                    "gap_sidon_sym": round(gap_s_sym, 6),
                    "gap_rand_med_sym": round(med_gap_sym, 6),
                    "gap_ratio_sym": round(gap_s_sym / med_gap_sym, 6),
                    "tmix_sidon_sym": tmix_s_sym,
                    "tmix_rand_med_sym": med_tmix_sym,
                })

    n_feas = len(cells)
    ratios_dir = sorted(c["gap_ratio_dir"] for c in cells)
    ratios_sym = sorted(c["gap_ratio_sym"] for c in cells)
    med_ratio_dir = ratios_dir[n_feas // 2] if n_feas % 2 == 1 else 0.5 * (ratios_dir[n_feas // 2 - 1] + ratios_dir[n_feas // 2])
    med_ratio_sym = ratios_sym[n_feas // 2] if n_feas % 2 == 1 else 0.5 * (ratios_sym[n_feas // 2 - 1] + ratios_sym[n_feas // 2])

    beats_10_dir = sum(1 for c in cells if c["gap_ratio_dir"] >= 1.10)
    beats_med_dir = sum(1 for c in cells if c["gap_ratio_dir"] > 1.0)
    beats_10_sym = sum(1 for c in cells if c["gap_ratio_sym"] >= 1.10)
    beats_med_sym = sum(1 for c in cells if c["gap_ratio_sym"] > 1.0)

    ci_10_feas = wilson_ci_95(beats_10_dir, n_feas)
    ci_10_all72 = wilson_ci_95(beats_10_dir, 72)

    # Pre-registered verdict logic (evaluated on both feasible cells and full 72-cell grid)
    if (beats_10_dir / n_feas >= 0.75 and ci_10_feas[0] > 0.60 and len(infeasible_cells) == 0):
        verdict = "supports"
    elif (med_ratio_dir <= 1.03 or (beats_med_dir / n_feas) < 0.55):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    # Per-(bits, m) summary
    by_strata = {}
    for bits in sorted(PRIMES_BY_BITS):
        for m in MS:
            sub = [c for c in cells if c["bits"] == bits and c["m"] == m]
            key = f"{bits}b_m{m}"
            if not sub:
                by_strata[key] = {"n": 0, "status": "sidon_infeasible"}
            else:
                rs = sorted(c["gap_ratio_dir"] for c in sub)
                by_strata[key] = {
                    "n": len(sub),
                    "med_ratio_dir": round(rs[len(rs) // 2], 4),
                    "med_ratio_sym": round(sorted(c["gap_ratio_sym"] for c in sub)[len(sub) // 2], 4),
                    "beats_10pct_dir": sum(1 for c in sub if c["gap_ratio_dir"] >= 1.10),
                    "beats_med_dir": sum(1 for c in sub if c["gap_ratio_dir"] > 1.0),
                    "med_tmix_sidon_dir": sorted(c["tmix_sidon_dir"] for c in sub)[len(sub) // 2],
                    "med_tmix_rand_dir": sorted(c["tmix_rand_med_dir"] for c in sub)[len(sub) // 2],
                    "mean_E_ratio": round(sum(c["mean_E_rand"] / c["E_sidon"] for c in sub) / len(sub), 4),
                }

    elapsed = round(time.time() - t0, 2)
    out = {
        "task": "T-2536",
        "no_sub_sqrt_claim": True,
        "verdict": verdict,
        "total_grid_cells": 72,
        "feasible_sidon_cells": n_feas,
        "infeasible_cells_count": len(infeasible_cells),
        "pigeonhole_impossible_cells": sum(1 for c in infeasible_cells if c["reason"] == "pigeonhole_impossible"),
        "directed": {
            "median_gap_ratio": round(med_ratio_dir, 4),
            "beats_10pct_count": beats_10_dir,
            "beats_10pct_frac_feasible": round(beats_10_dir / n_feas, 4),
            "beats_10pct_frac_all72": round(beats_10_dir / 72.0, 4),
            "wilson_95_ci_feasible": [round(ci_10_feas[0], 4), round(ci_10_feas[1], 4)],
            "wilson_95_ci_all72": [round(ci_10_all72[0], 4), round(ci_10_all72[1], 4)],
            "beats_median_count": beats_med_dir,
            "beats_median_frac_feasible": round(beats_med_dir / n_feas, 4),
        },
        "symmetric": {
            "median_gap_ratio": round(med_ratio_sym, 4),
            "beats_10pct_count": beats_10_sym,
            "beats_10pct_frac_feasible": round(beats_10_sym / n_feas, 4),
            "beats_median_count": beats_med_sym,
            "beats_median_frac_feasible": round(beats_med_sym / n_feas, 4),
        },
        "by_strata": by_strata,
        "max_pure_python_dft_spot_error": max_spot_err,
        "elapsed_sec": elapsed,
    }
    print("ECDLP_RESULT_JSON=" + json.dumps(out))


if __name__ == "__main__":
    main()
