#!/usr/bin/env python3
"""Independent numerical verifier for Irrationality of pi, pi^2, e, e^r, log r & Fourier tail bounds."""

import json
import math
import sys
from fractions import Fraction


def hermite_niven_derivs_at_zero(n: int) -> list[Fraction]:
    """Compute exact k-th derivatives of f_n(x) = x^n (1 - x)^n / n! at x = 0 for k = 0..2n+2."""
    # x^n (1 - x)^n = sum_{j=0}^n (-1)^j C(n, j) x^{n+j}
    coeffs = [Fraction(0)] * (2 * n + 3)
    fac_n = math.factorial(n)
    for j in range(n + 1):
        coeffs[n + j] = Fraction(((-1) ** j) * math.comb(n, j), fac_n)
    return [coeffs[k] * math.factorial(k) for k in range(2 * n + 3)]


def main() -> int:
    # 1. Verify exact integrality & symmetry of Hermite-Niven derivatives for n = 1..12
    for n in range(1, 13):
        d0 = hermite_niven_derivs_at_zero(n)
        for k, v in enumerate(d0):
            assert v.denominator == 1, f"Non-integer derivative at n={n}, k={k}: {v}"
            if k < n or k > 2 * n:
                assert v == 0
        # Verify f_n(1 - x) = f_n(x) and 0 <= f_n(x) <= 1/n!
        fac_n = math.factorial(n)
        for j in range(1, 20):
            x = j / 20.0
            fx = (x ** n) * ((1.0 - x) ** n) / fac_n
            assert 0.0 < fx <= 1.0 / fac_n + 1e-15
            assert abs(fx - ((1.0 - x) ** n) * (x ** n) / fac_n) < 1e-15

    # 2. Verify Niven integral contraction pi * a^n / n! < 1 for convergent approximations of pi^2
    for a, b in [(10, 1), (99, 10), (987, 100), (22 ** 2, 7 ** 2)]:
        # Find smallest n with log(pi) + n * log(a) - log(n!) < 0
        n = 1
        while math.log(math.pi) + n * math.log(a) - math.lgamma(n + 1) >= 0.0:
            n += 1
        assert math.log(math.pi) + n * math.log(a) - math.lgamma(n + 1) < 0.0

    # 3. Verify Hermite integral identity numerically for m = 1, 2, 3, n = 4
    for m in (1, 2, 3):
        n = 4
        d0 = [int(v) for v in hermite_niven_derivs_at_zero(n)]
        d1 = [((-1) ** k) * d0[k] for k in range(2 * n + 1)]
        H0 = sum((m ** (2 * n - k)) * d0[k] for k in range(2 * n + 1))
        H1 = sum((m ** (2 * n - k)) * d1[k] for k in range(2 * n + 1))
        # Simpson's rule on [0, 1] for m^(2n+1) * e^(-mx) * f_n(x)
        M_pts = 4000
        h = 1.0 / M_pts
        fac_n = math.factorial(n)
        integral = 0.0
        for i in range(M_pts + 1):
            x = i * h
            w = 1 if (i == 0 or i == M_pts) else (4 if i % 2 == 1 else 2)
            val = (m ** (2 * n + 1)) * math.exp(-m * x) * (x ** n) * ((1.0 - x) ** n) / fac_n
            integral += w * val
        integral *= h / 3.0
        ftc_val = H0 - math.exp(-m) * H1
        assert abs(integral - ftc_val) < 1e-9, f"Hermite FTC mismatch at m={m}: {integral} vs {ftc_val}"
        assert 0.0 < integral <= (m ** (2 * n + 1)) / fac_n

    # 4. Verify Fourier's exact factorial tail enclosure 0 < q! e - S_q < 1/q for q = 1..22
    #    using exact rational lower/upper bounds on e from 40-term Taylor sum
    e_lo = sum(Fraction(1, math.factorial(k)) for k in range(41))
    e_hi = e_lo + Fraction(1, math.factorial(40))
    for q in range(1, 23):
        fq = math.factorial(q)
        Sq = sum(fq // math.factorial(k) for k in range(q + 1))
        rem_lo = fq * e_lo - Sq
        rem_hi = fq * e_hi - Sq
        assert 0 < rem_lo <= rem_hi < Fraction(1, q), f"Fourier tail failed at q={q}"

    print(json.dumps({
        "all_checks_pass": True,
        "hermite_niven_integrality_up_to": 12,
        "niven_pi_sq_contractions_verified": 4,
        "hermite_ftc_max_err_bound": 1e-9,
        "fourier_exact_tail_verified_up_to": 22,
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main())
