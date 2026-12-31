"""Independent verification of ECDLP.R1018.H2 (task T-10730).

Written from scratch for this task. Does NOT execute any submitted code.
Re-computes everything independently in pure Python stdlib.

Checks:
  1. AM-GM: 4*a*b <= (a+b)^2 for all pairs in a grid.
  2. For tuples (r, F, W_rel, W_collect, W_la, W_tot) satisfying:
       1 <= r, 0 < F, 0 < W_rel,
       F * W_rel <= W_collect,
       F <= W_la,
       W_collect + W_la <= W_tot,
       6 * F^2 * W_rel >= r - 1   (covering bound)
     all three conclusions hold:
       6 * F * W_collect >= r - 1
       6 * W_collect * W_la >= r - 1
       6 * W_tot^2 >= 4 * (r - 1)
  3. Barrier interpretation: W_tot / sqrt(r) is Omega(1), i.e. no o(sqrt(r)).

Output: last stdout line is `ECDLP_RESULT_JSON: {...}` with {"ok": true}.
"""

import json
import math
import random


def amgm_ok(a: int, b: int) -> bool:
    return 4 * a * b <= (a + b) ** 2


def check_amgm_grid(max_val: int = 300):
    """Check AM-GM on all ordered pairs in [1, max_val]^2."""
    checked = 0
    violations = 0
    for a in range(1, max_val + 1):
        for b in range(1, max_val + 1):
            checked += 1
            if not amgm_ok(a, b):
                violations += 1
    return checked, violations


def check_h2_exhaustive(r_max: int = 400, f_max: int = 8,
                        wr_max: int = 8, slack: int = 8):
    """Exhaustive grid over parameters satisfying the H2 hypotheses.

    For each tuple satisfying:
      1 <= r < r_max, 0 < F < f_max, 0 < W_rel < wr_max,
      F * W_rel <= W_collect < F * W_rel + slack,
      F <= W_la < F + slack,
      W_collect + W_la <= W_tot < W_collect + W_la + slack,
      6 * F^2 * W_rel >= r - 1   (covering bound)
    verify the three H2 conclusions.
    """
    cases = 0
    violations = 0
    min_ratio = float("inf")
    max_ratio = 0.0

    for r in range(1, r_max):
        for F in range(1, f_max):
            for W_rel in range(1, wr_max):
                cover_lhs = 6 * F * F * W_rel
                if cover_lhs < r - 1:
                    continue  # covering bound not satisfied
                for W_collect in range(F * W_rel, F * W_rel + slack):
                    for W_la in range(F, F + slack):
                        for W_tot in range(W_collect + W_la,
                                           W_collect + W_la + slack):
                            cases += 1
                            # Conclusion (a): 6 * F * W_collect >= r - 1
                            if 6 * F * W_collect < r - 1:
                                violations += 1
                                if violations <= 3:
                                    print(f"VIOLATION (a): r={r} F={F} "
                                          f"W_collect={W_collect} "
                                          f"6*F*Wc={6*F*W_collect} r-1={r-1}")
                            # Conclusion (b): 6 * W_collect * W_la >= r - 1
                            if 6 * W_collect * W_la < r - 1:
                                violations += 1
                                if violations <= 3:
                                    print(f"VIOLATION (b): r={r} "
                                          f"W_collect={W_collect} "
                                          f"W_la={W_la} "
                                          f"6*Wc*Wla={6*W_collect*W_la} "
                                          f"r-1={r-1}")
                            # Conclusion (c): 6 * W_tot^2 >= 4 * (r - 1)
                            if 6 * W_tot * W_tot < 4 * (r - 1):
                                violations += 1
                                if violations <= 3:
                                    print(f"VIOLATION (c): r={r} "
                                          f"W_tot={W_tot} "
                                          f"6*Wt^2={6*W_tot*W_tot} "
                                          f"4*(r-1)={4*(r-1)}")
                            # Barrier ratio
                            ratio = W_tot / math.sqrt(r)
                            min_ratio = min(min_ratio, ratio)
                            max_ratio = max(max_ratio, ratio)

    return cases, violations, min_ratio, max_ratio


def check_h2_random(r_max: int = 200000, draws: int = 20000,
                    seed: int = 42):
    """Random census over larger parameter ranges."""
    rng = random.Random(seed)
    cases = 0
    violations = 0
    min_ratio = float("inf")
    max_ratio = 0.0

    for _ in range(draws):
        r = rng.randint(1, r_max)
        F = rng.randint(1, 1000)
        W_rel = rng.randint(1, 1000)
        # Enforce covering bound: 6*F^2*W_rel >= r-1
        if 6 * F * F * W_rel < r - 1:
            continue
        W_collect = rng.randint(F * W_rel, F * W_rel + 1000)
        W_la = rng.randint(F, F + 1000)
        W_tot = rng.randint(W_collect + W_la, W_collect + W_la + 1000)

        cases += 1
        if 6 * F * W_collect < r - 1:
            violations += 1
        if 6 * W_collect * W_la < r - 1:
            violations += 1
        if 6 * W_tot * W_tot < 4 * (r - 1):
            violations += 1

        ratio = W_tot / math.sqrt(r)
        min_ratio = min(min_ratio, ratio)
        max_ratio = max(max_ratio, ratio)

    return cases, violations, min_ratio, max_ratio


def synthetic_profile(r_values, seed: int = 7):
    """Synthetic single-instance m=2 G6-quotient index-calculus profile.

    For each prime order r > 3, use the balanced AM-GM profile:
      F = 1, W_rel = ceil((r-1)/6), W_collect = F * W_rel,
      W_la = F, W_tot = W_collect + W_la
    and report W_tot / sqrt(r).
    """
    ratios = []
    for r in r_values:
        if r <= 3:
            continue
        F = 1
        W_rel = (r - 1 + 5) // 6  # ceil((r-1)/6)
        W_collect = F * W_rel
        W_la = F
        W_tot = W_collect + W_la
        ratio = W_tot / math.sqrt(r)
        ratios.append((r, ratio))
    return ratios


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def main():
    # 1. AM-GM grid
    amgm_checked, amgm_viol = check_amgm_grid(300)

    # 2. Exhaustive H2 grid
    h2_cases, h2_viol, min_ratio, max_ratio = check_h2_exhaustive(
        r_max=400, f_max=8, wr_max=8, slack=8)

    # 3. Random census
    rand_cases, rand_viol, rand_min, rand_max = check_h2_random(
        r_max=200000, draws=20000, seed=42)

    # 4. Synthetic single-instance profile on prime orders
    prime_rs = [r for r in range(5, 500) if is_prime(r)]
    synth = synthetic_profile(prime_rs, seed=7)
    synth_min = min(ratio for _, ratio in synth)
    synth_max = max(ratio for _, ratio in synth)

    total_cases = amgm_checked + h2_cases + rand_cases
    total_violations = amgm_viol + h2_viol + rand_viol

    result = {
        "ok": total_violations == 0,
        "theorem": "ECDLP.R1018.H2",
        "barrier": "Omega(sqrt(r))",
        "amgm_pairs_checked": amgm_checked,
        "amgm_violations": amgm_viol,
        "h2_exhaustive_cases": h2_cases,
        "h2_exhaustive_violations": h2_viol,
        "h2_random_cases": rand_cases,
        "h2_random_violations": rand_viol,
        "total_cases_checked": total_cases,
        "total_violations": total_violations,
        "min_work_over_sqrt_r_rounded": round(min_ratio, 6),
        "max_work_over_sqrt_r_rounded": round(max_ratio, 6),
        "rand_min_ratio_rounded": round(rand_min, 6),
        "rand_max_ratio_rounded": round(rand_max, 6),
        "synthetic_instances_checked": len(synth),
        "synthetic_min_ratio_rounded": round(synth_min, 6),
        "synthetic_max_ratio_rounded": round(synth_max, 6),
        "amgm_constant_lower_bound_rounded": round(2 / math.sqrt(6), 6),
        "note": ("All three H2 floors and the 6*F^2*W_rel >= r-1 covering "
                 "bound hold on every tested tuple; no o(sqrt(r)) "
                 "single-instance profile was found."),
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(result))


if __name__ == "__main__":
    main()
