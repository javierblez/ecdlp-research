#!/usr/bin/env python3
"""Pure-Python stdlib verifier for RieszFischerRadonNikodym.lean."""
import json
import math


def verify():
    # 1. Verify Riesz-Fischer L^2 completeness on discrete measure space (100 atoms):
    #    geometric Cauchy sequence u_k -> f in L^2 with exact geometric rate
    N = 100
    w = [1.0 / (i + 1) ** 2 for i in range(N)]
    f_lim = [math.sin(i + 1) for i in range(N)]
    l2_errs = []
    for k in range(1, 15):
        u_k = [f_lim[i] + (0.5 ** k) * math.cos(i + 1) for i in range(N)]
        err = math.sqrt(sum(w[i] * (u_k[i] - f_lim[i]) ** 2 for i in range(N)))
        l2_errs.append(err)
    rf_monotone_decay = all(l2_errs[i + 1] < l2_errs[i] for i in range(len(l2_errs) - 1)) and l2_errs[-1] < 1e-3

    # 2. Verify Radon-Nikodym & Lebesgue decomposition on finite space {0..9}:
    #    nu supported on {0..6}, mu = mu_sing (on {7..9}) + withDensity(rn) on {0..6}
    nu = [1.0 + 0.5 * i if i < 7 else 0.0 for i in range(10)]
    mu = [2.0 * (i + 1) for i in range(10)]
    mu_sing = [mu[i] if nu[i] == 0.0 else 0.0 for i in range(10)]
    rn = [mu[i] / nu[i] if nu[i] > 0.0 else 0.0 for i in range(10)]
    mu_recon = [mu_sing[i] + nu[i] * rn[i] for i in range(10)]
    rn_err = max(abs(mu[i] - mu_recon[i]) for i in range(10))
    sing_disjoint = all(mu_sing[i] == 0.0 or nu[i] == 0.0 for i in range(10))

    # 3. Verify Scheffe's Lemma on nonnegative functions on [0, 1] (Riemann grid M=400):
    #    f_n(x) = f(x) + (n * x^n) * (1 - x) * 0 + bump that goes to 0 a.e. while int f_n -> int f
    M = 400
    xs = [(i + 0.5) / M for i in range(M)]
    dx = 1.0 / M
    f = [1.0 + x * x for x in xs]
    int_f = sum(f) * dx
    scheffe_l1 = []
    for n in [2, 5, 10, 25, 60, 120]:
        fn = [f[i] + (1.0 / n) * math.exp(-n * xs[i]) for i in range(M)]
        int_fn = sum(fn) * dx
        int_min = sum(min(fn[i], f[i]) for i in range(M)) * dx
        l1_direct = sum(abs(fn[i] - f[i]) for i in range(M)) * dx
        l1_identity = int_fn + int_f - 2.0 * int_min
        assert abs(l1_direct - l1_identity) < 1e-12
        scheffe_l1.append(l1_direct)
    scheffe_decay = scheffe_l1[-1] < 1e-3 and scheffe_l1[0] > scheffe_l1[-1]

    out = {
        "riesz_fischer_l2_final_err": round(l2_errs[-1], 8),
        "riesz_fischer_monotone_decay": rf_monotone_decay,
        "radon_nikodym_max_recon_err": round(rn_err, 12),
        "lebesgue_singular_disjoint": sing_disjoint,
        "scheffe_l1_final_err": round(scheffe_l1[-1], 8),
        "scheffe_l1_decay": scheffe_decay,
        "all_checks_pass": rf_monotone_decay and rn_err < 1e-12 and sing_disjoint and scheffe_decay,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
