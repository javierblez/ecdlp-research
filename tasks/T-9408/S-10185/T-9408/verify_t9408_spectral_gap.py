#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9408 (D-09):
Computes the exact second-largest eigenvalue modulus |lambda_2(P)| of k-branch
r-adding Pollard-rho circulant Cayley transition matrices on Z/rZ for
r in {503, 751, 1009} and k in {4, 8, 16} (20 independent random step sets per
(r, k) pair = 180 graphs), testing whether |lambda_2| <= 2/sqrt(k) holds on
>90% of step sets for k in {8, 16}, and comparing against both the non-abelian
2/sqrt(k) bound and the abelian extreme-value / Alon-Roichman scaling sqrt(ln((r-1)/2)/k).
"""

import json
import math
import random
import sys
import time


SEED = 9408
PRIMES = [503, 751, 1009]
BRANCHES = [4, 8, 16]
TRIALS = 20


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def exact_dft_lambda2(r: int, offsets, cos_tab, sin_tab):
    """Compute exact circulant eigenvalues lambda_m = (1/k) sum_j exp(2*pi*i*m*s_j/r)
    for all m = 0..r-1, verify lambda_0 = 1, conjugate symmetry, and Parseval identity,
    and return (|lambda_2|, argmax_m, parseval_err)."""
    k = len(offsets)
    inv_k = 1.0 / k
    # m = 0 check
    l0 = 1.0
    sum_sq = l0 * l0
    max_mod = 0.0
    argmax_m = 1

    # By symmetry |lambda_{r-m}| == |lambda_m|, compute m = 1..(r-1)//2 and verify r-m
    half = (r - 1) // 2
    sym_err = 0.0
    for m in range(1, half + 1):
        re = 0.0
        im = 0.0
        for s in offsets:
            idx = (m * s) % r
            re += cos_tab[idx]
            im += sin_tab[idx]
        re *= inv_k
        im *= inv_k
        mod_sq = re * re + im * im
        mod = math.sqrt(mod_sq)
        sum_sq += 2.0 * mod_sq
        if mod > max_mod:
            max_mod = mod
            argmax_m = m

    # Independent check of conjugate symmetry on argmax_m
    m_conj = r - argmax_m
    re_c = sum(cos_tab[(m_conj * s) % r] for s in offsets) * inv_k
    im_c = sum(sin_tab[(m_conj * s) % r] for s in offsets) * inv_k
    sym_err = abs(math.hypot(re_c, im_c) - max_mod)

    # Exact Parseval identity for circulant P:
    # sum_{m=0}^{r-1} |lambda_m|^2 = r * sum_{x=0}^{r-1} P(0, x)^2 = (r / k^2) * sum_x mult(x)^2
    counts = {}
    for s in offsets:
        counts[s] = counts.get(s, 0) + 1
    expected_parseval = (r / (k * k)) * sum(c * c for c in counts.values())
    parseval_err = abs(sum_sq - expected_parseval)

    return max_mod, argmax_m, parseval_err, sym_err


def verify_eigenvector_direct(r: int, offsets, m: int, expected_mod: float) -> float:
    """Directly apply the r x r transition matrix P to the Fourier character v_j = exp(2*pi*i*m*j/r)
    on entry j = 0 (and j = 1) to independently cross-check (P v)_j = lambda_m * v_j."""
    k = len(offsets)
    # (P v)_0 = (1/k) sum_{s in offsets} v_s = (1/k) sum exp(2*pi*i*m*s/r)
    two_pi_over_r = 2.0 * math.pi / r
    re0 = sum(math.cos(two_pi_over_r * ((m * s) % r)) for s in offsets) / k
    im0 = sum(math.sin(two_pi_over_r * ((m * s) % r)) for s in offsets) / k
    # (P v)_1 = (1/k) sum v_{1 + s} = lambda_m * v_1
    re1 = sum(math.cos(two_pi_over_r * ((m * (1 + s)) % r)) for s in offsets) / k
    im1 = sum(math.sin(two_pi_over_r * ((m * (1 + s)) % r)) for s in offsets) / k
    v1_re = math.cos(two_pi_over_r * m)
    v1_im = math.sin(two_pi_over_r * m)
    rhs1_re = re0 * v1_re - im0 * v1_im
    rhs1_im = re0 * v1_im + im0 * v1_re
    err = max(abs(math.hypot(re0, im0) - expected_mod), math.hypot(re1 - rhs1_re, im1 - rhs1_im))
    return err


def percentile(sorted_vals, q: float) -> float:
    """Linear-interpolated percentile (0 <= q <= 1)."""
    n = len(sorted_vals)
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = min(n - 1, lo + 1)
    frac = pos - lo
    return sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    for r in PRIMES:
        if not is_prime(r):
            violations += 1

    cos_tables = {}
    sin_tables = {}
    for r in PRIMES:
        step = 2.0 * math.pi / r
        cos_tables[r] = [math.cos(step * j) for j in range(r)]
        sin_tables[r] = [math.sin(step * j) for j in range(r)]

    # Run both: (A) distinct k-element subsets S subset Z/rZ \ {0} (standard r-adding walk),
    # and check if sampling with replacement from Z/rZ changes anything (note: practically identical!).
    # Use sampling without replacement from Z/rZ (strictly k distinct offsets s_1..s_k).
    stats_flat = {}
    k8_16_total = 0
    k8_16_pass = 0
    all_total = 0
    all_pass = 0
    max_parseval_err = 0.0
    max_sym_err = 0.0
    max_eigvec_err = 0.0

    for r in PRIMES:
        cos_t = cos_tables[r]
        sin_t = sin_tables[r]
        for k in BRANCHES:
            bound = 2.0 / math.sqrt(k)
            nb_bound = 2.0 * math.sqrt(k - 1) / k
            abelian_ev_pred = min(1.0, math.sqrt(math.log((r - 1) / 2.0) / k))

            l2_vals = []
            pass_cnt = 0
            for _ in range(TRIALS):
                # Uniformly random k-subset of Z/rZ (nonzero or full Z/rZ; full Z/rZ per description)
                offsets = rng.sample(range(r), k)
                l2, argm, perr, serr = exact_dft_lambda2(r, offsets, cos_t, sin_t)
                eerr = verify_eigenvector_direct(r, offsets, argm, l2)
                if perr > max_parseval_err:
                    max_parseval_err = perr
                if serr > max_sym_err:
                    max_sym_err = serr
                if eerr > max_eigvec_err:
                    max_eigvec_err = eerr
                if perr > 1e-9 or serr > 1e-12 or eerr > 1e-12:
                    violations += 1
                l2_vals.append(l2)
                if l2 <= bound:
                    pass_cnt += 1

            svals = sorted(l2_vals)
            mean_v = sum(svals) / len(svals)
            med_v = percentile(svals, 0.50)
            p95_v = percentile(svals, 0.95)
            frac = pass_cnt / TRIALS

            prefix = f"r{r}_k{k}"
            stats_flat[f"{prefix}_mean_l2"] = round(mean_v, 6)
            stats_flat[f"{prefix}_median_l2"] = round(med_v, 6)
            stats_flat[f"{prefix}_p95_l2"] = round(p95_v, 6)
            stats_flat[f"{prefix}_min_l2"] = round(svals[0], 6)
            stats_flat[f"{prefix}_max_l2"] = round(svals[-1], 6)
            stats_flat[f"{prefix}_frac_le_2_over_sqrtk"] = round(frac, 4)
            stats_flat[f"{prefix}_abelian_ev_pred"] = round(abelian_ev_pred, 6)
            stats_flat[f"{prefix}_ratio_mean_to_bound"] = round(mean_v / bound, 4)

            all_total += TRIALS
            all_pass += pass_cnt
            if k in (8, 16):
                k8_16_total += TRIALS
                k8_16_pass += pass_cnt

    # Also test sampling WITH replacement from Z/rZ for k in {8, 16} to confirm robustness
    rng_repl = random.Random(SEED + 1)
    repl_k8_16_pass = 0
    repl_k8_16_total = 0
    for r in PRIMES:
        cos_t = cos_tables[r]
        sin_t = sin_tables[r]
        for k in (8, 16):
            bound = 2.0 / math.sqrt(k)
            for _ in range(TRIALS):
                offsets = [rng_repl.randrange(r) for _ in range(k)]
                l2, _, perr, _ = exact_dft_lambda2(r, offsets, cos_t, sin_t)
                if perr > 1e-9:
                    violations += 1
                if l2 <= bound:
                    repl_k8_16_pass += 1
                repl_k8_16_total += 1

    # Also test Alon-Roichman regime k = 32 on r = 1009 to confirm crossover where |lambda_2| drops below 2/sqrt(k)?
    # Wait: even at k = 32, sqrt(ln(504)/32) = 2.49 / sqrt(32) > 2 / sqrt(32)!
    # Because sqrt(ln((r-1)/2) / k) / (2 / sqrt(k)) = sqrt(ln((r-1)/2)) / 2 > 1 is INDEPENDENT of k!
    # Check k = 32 and k = 64 at r = 1009 to demonstrate this exact k-independent Rayleigh extreme-value ratio!
    k32_l2 = []
    k64_l2 = []
    for _ in range(TRIALS):
        l32, _, _, _ = exact_dft_lambda2(1009, rng.sample(range(1009), 32), cos_tables[1009], sin_tables[1009])
        l64, _, _, _ = exact_dft_lambda2(1009, rng.sample(range(1009), 64), cos_tables[1009], sin_tables[1009])
        k32_l2.append(l32)
        k64_l2.append(l64)
    k32_pass_frac = sum(1 for x in k32_l2 if x <= 2.0 / math.sqrt(32)) / TRIALS
    k64_pass_frac = sum(1 for x in k64_l2 if x <= 2.0 / math.sqrt(64)) / TRIALS

    frac_k8_16 = k8_16_pass / k8_16_total
    verdict = "supports" if frac_k8_16 > 0.90 else "refutes"

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9408_spectral_gap.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9408",
        "verdict": verdict,
        "primes_tested": PRIMES,
        "branches_tested": BRANCHES,
        "trials_per_pair": TRIALS,
        "total_graphs_evaluated": all_total,
        "bound_k4": round(2.0 / math.sqrt(4), 6),
        "bound_k8": round(2.0 / math.sqrt(8), 6),
        "bound_k16": round(2.0 / math.sqrt(16), 6),
        "pooled_k8_16_pass_count": k8_16_pass,
        "pooled_k8_16_total": k8_16_total,
        "pooled_k8_16_pass_fraction": round(frac_k8_16, 4),
        "pooled_all_pass_fraction": round(all_pass / all_total, 4),
        "with_replacement_k8_16_pass_fraction": round(repl_k8_16_pass / repl_k8_16_total, 4),
        "r1009_k32_mean_l2": round(sum(k32_l2) / len(k32_l2), 6),
        "r1009_k32_pass_fraction": round(k32_pass_frac, 4),
        "r1009_k64_mean_l2": round(sum(k64_l2) / len(k64_l2), 6),
        "r1009_k64_pass_fraction": round(k64_pass_frac, 4),
        "max_parseval_error_le_1e9": max_parseval_err <= 1e-9,
        "max_symmetry_error_le_1e12": max_sym_err <= 1e-12,
        "max_eigenvector_error_le_1e12": max_eigvec_err <= 1e-12,
        "violations": violations,
    }
    out.update(stats_flat)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
