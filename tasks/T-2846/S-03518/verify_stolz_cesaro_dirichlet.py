#!/usr/bin/env python3
"""Pure-Python stdlib verifier for StolzCesaroDirichlet.lean."""
import json
import math


def verify():
    # 1. Stolz-Cesaro: a_n = sum_{k=1}^n k^2, b_n = n^3 => (a_{n+1}-a_n)/(b_{n+1}-b_n) -> 1/3 => a_n/b_n -> 1/3
    N = 1000
    a_n = sum(k * k for k in range(1, N + 1))
    b_n = N ** 3
    sc_err = abs(a_n / b_n - 1.0 / 3.0)

    # 2. Cauchy Cesaro arithmetic mean & geometric mean for x_k = 2 + 1/(k+1) -> 2
    xs = [2.0 + 1.0 / (k + 1) for k in range(N)]
    arith_mean = sum(xs) / N
    geom_mean = math.exp(sum(math.log(x) for x in xs) / N)
    arith_err = abs(arith_mean - 2.0)
    geom_err = abs(geom_mean - 2.0)

    # 3. Exact Abel summation by parts identity on random-like deterministic sequences
    a = [1.0 / (k + 1) for k in range(50)]
    b = [math.sin(k + 1) for k in range(50)]
    B = [0.0]
    for v in b:
        B.append(B[-1] + v)
    m, n = 7, 41
    lhs = sum(a[k] * b[k] for k in range(m, n))
    rhs = a[n - 1] * B[n] - a[m] * B[m] + sum((a[k] - a[k + 1]) * B[k + 1] for k in range(m, n - 1))
    abel_err = abs(lhs - rhs)

    # 4. Dirichlet & Leibniz convergence:
    #    Leibniz sum_{k=0}^{N-1} (-1)^k / (k+1) -> ln(2)
    leibniz = sum(((-1.0) ** k) / (k + 1) for k in range(5000))
    leibniz_err = abs(leibniz - math.log(2.0))
    #    Dirichlet sum_{k=1}^{N} sin(k)/k -> (pi - 1)/2
    dirich = sum(math.sin(k) / k for k in range(1, 5001))
    dirich_err = abs(dirich - (math.pi - 1.0) / 2.0)

    out = {
        "stolz_cesaro_err": round(sc_err, 6),
        "cauchy_arith_mean_err": round(arith_err, 6),
        "cauchy_geom_mean_err": round(geom_err, 6),
        "abel_identity_err": round(abel_err, 14),
        "leibniz_ln2_err": round(leibniz_err, 6),
        "dirichlet_sinc_err": round(dirich_err, 6),
        "all_checks_pass": (
            sc_err < 1e-3
            and arith_err < 1e-2
            and geom_err < 1e-2
            and abel_err < 1e-12
            and leibniz_err < 1e-3
            and dirich_err < 1e-3
        ),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
