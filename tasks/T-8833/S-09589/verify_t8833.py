#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8833:
Empirical Hamming weight and non-zero digit density of width-w NAF
(w in {2, 3, 4, 5}) across 10,000 uniformly random 256-bit scalars
k in [2^255, 2^256 - 1] vs. the asymptotic 1/(w + 1) law.

For each w in {2, 3, 4, 5} across all 10,000 scalars (40,000 encodings):
  - Verifies exact reconstruction sum_i d_i * 2^i == k;
  - Verifies digit alphabet d_i == 0 or (d_i odd and |d_i| <= 2^{w-1} - 1);
  - Verifies w-NAF spacing invariant (gap >= w between any two nonzero digits);
  - Computes empirical mean density rho_w = E[HW(NAF_w(k)) / len(NAF_w(k))],
    standard deviation, |rho_w - 1/(w+1)|, mean HW, mean length, and total
    addition + precomputation cost 2^{w-2} - 1 + HW(NAF_w(k));
  - Tests both hypothesis bounds: |rho_w - 1/(w+1)| <= 0.004 for all w in
    {2, 3, 4, 5} and |rho_2 - 1/3| < 0.002, and identifies optimal w.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON. Finite arithmetic
verification only; makes no ECDLP security claim.
"""
import json
import math
import random
import sys
import time

SEED = 8833
NUM_SCALARS = 10000
WIDTHS = (2, 3, 4, 5)


def wnaf_encode(k, w):
    mod = 1 << w
    half = 1 << (w - 1)
    mask = mod - 1
    digits = []
    n = k
    while n > 0:
        if n & 1:
            d = n & mask
            if d >= half:
                d -= mod
            n -= d
        else:
            d = 0
        digits.append(d)
        n >>= 1
    return digits


def verify_wnaf(digits, k, w):
    """Return (recon_ok, alphabet_ok, spacing_ok, hw)."""
    max_abs = (1 << (w - 1)) - 1
    recon = 0
    alphabet_ok = True
    spacing_ok = True
    hw = 0
    last_nz = -w - 1
    for i, d in enumerate(digits):
        if d != 0:
            hw += 1
            if (d & 1) == 0 or abs(d) > max_abs:
                alphabet_ok = False
            if i - last_nz < w:
                spacing_ok = False
            last_nz = i
            recon += d << i
    recon_ok = (recon == k) and (len(digits) > 0) and (digits[-1] > 0)
    return recon_ok, alphabet_ok, spacing_ok, hw


def main():
    t0 = time.perf_counter()
    violations = 0

    rng = random.Random(SEED)
    lo = 1 << 255
    hi = 1 << 256
    scalars = [rng.randrange(lo, hi) for _ in range(NUM_SCALARS)]

    out = {
        "task": "T-8833",
        "seed": SEED,
        "num_scalars": NUM_SCALARS,
        "scalar_bits": 256,
        "total_encodings": NUM_SCALARS * len(WIDTHS),
        "no_ecdlp_security_claim": True,
    }

    all_within_0004 = True
    w2_within_0002 = False
    total_recon_ok = 0
    total_spacing_ok = 0
    total_alphabet_ok = 0
    best_w = None
    best_cost = float("inf")

    print(
        "| w | 1/(w+1) | Empirical rho_w | Std(rho_w) | |rho_w - 1/(w+1)| | Mean HW | Mean Len | Precomp | Mean Total Adds |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)

    for w in WIDTHS:
        recon_ok_cnt = 0
        spacing_ok_cnt = 0
        alphabet_ok_cnt = 0
        densities = []
        hw_sum = 0
        len_sum = 0
        precomp = (1 << (w - 2)) - 1

        for k in scalars:
            digits = wnaf_encode(k, w)
            r_ok, a_ok, s_ok, hw = verify_wnaf(digits, k, w)
            if r_ok:
                recon_ok_cnt += 1
            else:
                violations += 1
            if a_ok:
                alphabet_ok_cnt += 1
            else:
                violations += 1
            if s_ok:
                spacing_ok_cnt += 1
            else:
                violations += 1
            hw_sum += hw
            len_sum += len(digits)
            densities.append(hw / len(digits))

        total_recon_ok += recon_ok_cnt
        total_spacing_ok += spacing_ok_cnt
        total_alphabet_ok += alphabet_ok_cnt

        mean_rho = sum(densities) / NUM_SCALARS
        var_rho = sum((x - mean_rho) ** 2 for x in densities) / NUM_SCALARS
        std_rho = math.sqrt(var_rho)
        asymp = 1.0 / (w + 1)
        abs_err = abs(mean_rho - asymp)
        mean_hw = hw_sum / NUM_SCALARS
        mean_len = len_sum / NUM_SCALARS
        mean_total_adds = precomp + mean_hw

        within_0004 = (abs_err <= 0.004)
        if not within_0004:
            all_within_0004 = False
        if w == 2:
            w2_within_0002 = (abs_err < 0.002)

        if mean_total_adds < best_cost:
            best_cost = mean_total_adds
            best_w = w

        print(
            f"| {w} | {asymp:.6f} | {mean_rho:.6f} | {std_rho:.6f} | {abs_err:.6f} | "
            f"{mean_hw:.3f} | {mean_len:.3f} | {precomp} | {mean_total_adds:.3f} |",
            file=sys.stderr,
        )

        out.update({
            f"w{w}_recon_ok": recon_ok_cnt,
            f"w{w}_alphabet_ok": alphabet_ok_cnt,
            f"w{w}_spacing_ok": spacing_ok_cnt,
            f"w{w}_asymp_density": round(asymp, 6),
            f"w{w}_empirical_rho": round(mean_rho, 6),
            f"w{w}_std_rho": round(std_rho, 6),
            f"w{w}_abs_err": round(abs_err, 6),
            f"w{w}_within_0004": within_0004,
            f"w{w}_mean_hw": round(mean_hw, 4),
            f"w{w}_mean_len": round(mean_len, 4),
            f"w{w}_precomp_adds": precomp,
            f"w{w}_mean_total_adds": round(mean_total_adds, 4),
        })

    # Exact analytical cross-check of the finite-length NAF_2 boundary bias
    # on exact 16-bit integers k in [2^15, 2^16 - 1]: E[HW] = n/3 + 7/9, E[L] = n + 2/3,
    # giving finite-length excess E[HW/L] - 1/3 ~ (5/9) / (n + 2/3) = 0.002165 > 0.002 at n=256.
    n16_hw = 0
    n16_len = 0
    n16_cnt = 1 << 15
    for k16 in range(1 << 15, 1 << 16):
        d16 = wnaf_encode(k16, 2)
        n16_hw += sum(1 for d in d16 if d != 0)
        n16_len += len(d16)
    n16_mean_hw = n16_hw / n16_cnt
    n16_mean_len = n16_len / n16_cnt
    n16_formula_ok = (
        abs(n16_mean_hw - (16.0 / 3.0 + 7.0 / 9.0)) < 1e-4
        and abs(n16_mean_len - (16.0 + 2.0 / 3.0)) < 1e-4
    )
    if not n16_formula_ok:
        violations += 1
    w2_analytic_bias_256 = (5.0 / 9.0) / (256.0 + 2.0 / 3.0)

    hypothesis_holds = (
        violations == 0
        and total_recon_ok == NUM_SCALARS * len(WIDTHS)
        and total_spacing_ok == NUM_SCALARS * len(WIDTHS)
        and total_alphabet_ok == NUM_SCALARS * len(WIDTHS)
        and all_within_0004
        and w2_within_0002
    )
    out.update({
        "total_recon_ok": total_recon_ok,
        "total_alphabet_ok": total_alphabet_ok,
        "total_spacing_ok": total_spacing_ok,
        "all_within_0004": all_within_0004,
        "w2_within_0002": w2_within_0002,
        "w2_analytic_finite_bias_256": round(w2_analytic_bias_256, 6),
        "n16_exact_formula_ok": n16_formula_ok,
        "optimal_w_min_total_adds": best_w,
        "optimal_w_mean_total_adds": round(best_cost, 4),
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": (
            violations == 0
            and total_recon_ok == NUM_SCALARS * len(WIDTHS)
            and total_spacing_ok == NUM_SCALARS * len(WIDTHS)
            and total_alphabet_ok == NUM_SCALARS * len(WIDTHS)
        ),
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8833 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
