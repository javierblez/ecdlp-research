#!/usr/bin/env python3
"""Deterministic verifier for T-11059 (ECDLP.R1130.H2).

Pure-stdlib numerical cross-check of the integer implication
  (k >= rho+1, B_p >= 1, B_coeff >= k*B_p, C_lift >= B_coeff,
   num >= 1, N_sieve*num >= den, W_lift >= N_sieve*C_lift,
   W_rel >= k^2, W_tot >= W_lift + W_rel)
  => num*W_tot >= den*(k*B_p) + num*(rho+1)^2
over an exhaustive small grid, edge cases, and deterministic large samples.
The universal proof is the Lean 4 artifact R1130.lean.
"""
import json
import random


def check(k, rho, B_p, B_coeff, C_lift, N_sieve, num, den,
          W_lift, W_rel, W_tot):
    if not (k >= rho + 1 and B_p >= 1 and B_coeff >= k * B_p
            and C_lift >= B_coeff and num >= 1 and N_sieve * num >= den
            and W_lift >= N_sieve * C_lift and W_rel >= k * k
            and W_tot >= W_lift + W_rel):
        return True
    return num * W_tot >= den * (k * B_p) + num * (rho + 1) ** 2


def main():
    grid_cases = 0
    grid_passed = 0
    for k in range(0, 13):
        for rho in range(0, k):
            for B_p in range(1, 4):
                for eB in (0, 1, 2):
                    B_coeff = k * B_p + eB
                    for eC in (0, 2):
                        C_lift = B_coeff + eC
                        for N_sieve in range(0, 5):
                            for num in range(1, 4):
                                dens = {0, 1, N_sieve * num}
                                for den in sorted(dens):
                                    if N_sieve * num < den:
                                        continue
                                    for eL in (0, 2):
                                        W_lift = N_sieve * C_lift + eL
                                        for eR in (0, 2):
                                            W_rel = k * k + eR
                                            for eT in (0, 2):
                                                W_tot = W_lift + W_rel + eT
                                                grid_cases += 1
                                                if check(
                                                    k, rho, B_p, B_coeff,
                                                    C_lift, N_sieve, num, den,
                                                    W_lift, W_rel, W_tot,
                                                ):
                                                    grid_passed += 1

    rng = random.Random(11302)
    samples = 0
    passed = 0
    for _ in range(5000):
        rho = rng.randint(0, 10**5)
        k = rho + 1 + rng.randint(0, 10**3)
        B_p = rng.randint(1, 10**3)
        B_coeff = k * B_p + rng.randint(0, 10**4)
        C_lift = B_coeff + rng.randint(0, 10**4)
        N_sieve = rng.randint(1, 10**4)
        num = rng.randint(1, 10**4)
        den = rng.randint(0, N_sieve * num)
        W_lift = N_sieve * C_lift + rng.randint(0, 10**6)
        W_rel = k * k + rng.randint(0, 10**6)
        W_tot = W_lift + W_rel + rng.randint(0, 10**6)
        samples += 1
        if check(k, rho, B_p, B_coeff, C_lift, N_sieve, num, den,
                 W_lift, W_rel, W_tot):
            passed += 1

    edges = [
        # (k,rho,Bp,Bcoeff,Clift,N,num,den,Wlift,Wrel,Wtot)
        (1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2),
        (1, 0, 1, 2, 2, 2, 3, 6, 4, 1, 5),
        (4, 3, 2, 8, 9, 5, 7, 35, 45, 16, 61),
        (4, 3, 2, 9, 10, 1, 100, 1, 10, 17, 27),
        (0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0),
    ]
    edge_ok = True
    for row in edges:
        k, rho, Bp, Bc, Cl, N, num, den, Wl, Wr, Wt = row
        # only check when hypotheses hold
        hyp = (k >= rho + 1 and Bp >= 1 and Bc >= k * Bp
               and Cl >= Bc and num >= 1 and N * num >= den
               and Wl >= N * Cl and Wr >= k * k and Wt >= Wl + Wr)
        if hyp and not check(*row):
            edge_ok = False

    summary = {
        "ok": (grid_cases == grid_passed and samples == passed and edge_ok),
        "grid_cases_checked": grid_cases,
        "grid_cases_passed": grid_passed,
        "all_grid_H2_inequalities": grid_cases == grid_passed,
        "large_samples_checked": samples,
        "large_samples_passed": passed,
        "all_large_H2_inequalities": samples == passed,
        "edge_cases_ok": edge_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
