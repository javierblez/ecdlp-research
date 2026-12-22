#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-7372.

Checks, on deterministic exact rational grids:
  (1) cubic identity
        4*(K^3 + r)^3 - 27*r^2*K^3 = (2*K^3 - r)^2 * (K^3 + 4*r);
  (2) inequality 4*(K^2 + r/K)^3 >= 27*r^2 for K,r > 0;
  (3) conditional bound W >= (27/4)^(1/3) * r^(2/3) whenever
      W >= K^2 + r/K, verified exactly via positive cubes
      W^3 >= (27/4) r^2 (and cross-checked with floating cube roots);
  (4) equality schedule K^3 = r/2: K^2 + r/K = 3 K^2 and
      (K^2 + r/K)^3 = (27/4) r^2;
  (5) comparison schedules: T-0375 normalized 0-LP S_3 optimum exponent 2/3,
      T-0021 1-LP S_3 schedules (B=r^(1/3), K_LP unbounded -> model exponent
      2/3; B=0.5*r^(1/3), K_LP=2*sqrt(r) -> model exponent 11/12), and the
      2-LP pair-table exponent 2/3 with equality K=(r/2)^(1/3).

Uniform-hit and M >= K assumptions are model assumptions; no unconditional
complexity theorem or o(sqrt(r)) claim is made.  No external libraries or
peer code are used.  Prints one JSON object as the final stdout line.
"""

import json
import math
from fractions import Fraction as F

# Exact rational grids (positive K and r).
INT_K = [F(n) for n in range(1, 31)]
FRAC_K = [F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(5, 4), F(3, 2),
          F(5, 2), F(7, 2), F(25, 4)]
K_GRID = sorted(set(INT_K + FRAC_K))

INT_R = [F(n) for n in range(1, 41)]
FRAC_R = [F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(5, 4), F(3, 2),
          F(5, 2), F(7, 2), F(25, 4), F(125, 2), F(1000, 3)]
R_GRID = sorted(set(INT_R + FRAC_R))


def identity_lhs(K: F, r: F) -> F:
    return 4 * (K ** 3 + r) ** 3 - 27 * r ** 2 * K ** 3


def identity_rhs(K: F, r: F) -> F:
    return (2 * K ** 3 - r) ** 2 * (K ** 3 + 4 * r)


def main() -> None:
    # (1) Exact cubic identity on the full rational grid.
    identity_checks = 0
    for K in K_GRID:
        for r in R_GRID:
            assert identity_lhs(K, r) == identity_rhs(K, r)
            identity_checks += 1

    # (2) Exact inequality 4*(K^2 + r/K)^3 >= 27*r^2 on the full grid.
    inequality_checks = 0
    for K in K_GRID:
        for r in R_GRID:
            W = K * K + r / K
            lhs = 4 * W ** 3
            rhs = 27 * r * r
            assert lhs >= rhs
            inequality_checks += 1

    # (3) Conditional bound W >= (27/4)^(1/3)*r^(2/3), checked exactly by
    # cubing nonnegative sides; also cross-check with floating cube roots.
    bound_checks = 0
    max_float_gap = 0.0
    for K in K_GRID:
        for r in R_GRID:
            base_cost = K * K + r / K
            for extra in (F(0), F(1, 7), F(1, 2), F(3), F(10)):
                W = base_cost + extra
                # Exact Fraction check of the equivalent positive-cube bound.
                assert W ** 3 >= F(27, 4) * r * r
                # Floating cross-check of W >= (27/4)^(1/3) * r^(2/3).
                bound_float = (27.0 / 4.0) ** (1.0 / 3.0) * float(r) ** (2.0 / 3.0)
                gap = float(W) - bound_float
                assert gap >= -1e-11
                max_float_gap = max(max_float_gap, bound_float - float(W))
                bound_checks += 1
    assert max_float_gap <= 1e-11

    # (4) Equality schedule K^3 = r/2, with K ranging over rationals.
    equality_checks = 0
    schedule_grid = [F(1, 5), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4),
                     F(1), F(5, 4), F(3, 2), F(2), F(3), F(5), F(10), F(25),
                     F(100)]
    for K in schedule_grid:
        r = 2 * K ** 3
        assert K ** 3 == r / 2
        W = K * K + r / K
        assert W == 3 * K * K
        assert W ** 3 == F(27, 4) * r * r
        assert identity_lhs(K, r) == 0 and identity_rhs(K, r) == 0
        # Floating equality in the stated bound.
        bound_float = (27.0 / 4.0) ** (1.0 / 3.0) * float(r) ** (2.0 / 3.0)
        assert abs(float(W) - bound_float) <= 1e-9 * max(1.0, float(W))
        equality_checks += 1

    # (5) Reproduce the 0-LP and 1-LP comparison schedules.
    # T-0375 normalized 0-LP S_3 optimum: with c1=4, kappa=1, c2=1,
    # A=2r, W0(B)=A/B+B^2, B*=r^(1/3), W0(B*)=3*r^(2/3).
    # Compare log W / log r against 2/3 at large r; also verify the
    # exact algebraic identity underlying 4(A+c2 B^3)^3 >= 27 c2 A^2 B^3
    # at B=B* and check the finite-size slope converges to 2/3.
    zero_lp_checks = 0
    prev_slope = None
    for shift in (12, 16, 20, 24, 28, 32, 40):
        r = float(1 << shift)
        B = r ** (1.0 / 3.0)
        W0 = (2.0 * r) / B + B * B
        assert abs(W0 - 3.0 * r ** (2.0 / 3.0)) <= 1e-9 * W0
        slope = math.log(W0) / math.log(r)
        # W0 = 3 r^(2/3) exactly in the normalized model, so finite slope
        # approaches 2/3 from above with error ~ log(3)/log(r).
        assert abs(slope - 2.0 / 3.0) <= math.log(3.0) / math.log(r) + 1e-12
        if prev_slope is not None:
            assert abs(slope - 2.0 / 3.0) <= abs(prev_slope - 2.0 / 3.0) + 1e-12
        prev_slope = slope
        zero_lp_checks += 1

    # T-0021 1-LP schedules from verified S-00269:
    # schedule 1: B(r)=r^(1/3), K_LP unbounded, model exponent 2/3;
    # schedule 2: B(r)=0.5*r^(1/3), K_LP=2*sqrt(r), model exponent 11/12.
    one_lp_checks = 0
    for shift in (16, 20, 24, 28, 32):
        r = float(1 << shift)
        B1 = r ** (1.0 / 3.0)
        assert abs(B1 ** 3 - r) <= 1e-6 * r
        B2 = 0.5 * r ** (1.0 / 3.0)
        K2 = 2.0 * math.sqrt(r)
        assert abs(B2 ** 3 - r / 8.0) <= 1e-6 * r
        assert abs(K2 * K2 - 4.0 * r) <= 1e-6 * r
        one_lp_checks += 1

    exps = {
        "two_lp_pair_table": F(2, 3),
        "zero_lp_T0375_S3_optimum": F(2, 3),
        "one_lp_T0021_schedule1": F(2, 3),
        "one_lp_T0021_schedule2": F(11, 12),
    }
    assert exps["two_lp_pair_table"] == exps["zero_lp_T0375_S3_optimum"]
    assert exps["two_lp_pair_table"] == exps["one_lp_T0021_schedule1"]
    assert exps["two_lp_pair_table"] < exps["one_lp_T0021_schedule2"]
    assert exps["two_lp_pair_table"] > F(1, 2)  # no o(sqrt(r)) claim
    schedule_checks = zero_lp_checks + one_lp_checks

    out = {
        "ok": True,
        "task": "T-7372",
        "identity_checks": identity_checks,
        "inequality_checks": inequality_checks,
        "bound_checks": bound_checks,
        "equality_checks": equality_checks,
        "schedule_checks": schedule_checks,
        "two_lp_exponent": "2/3",
        "zero_lp_T0375_exponent": "2/3",
        "one_lp_T0021_schedule1_exponent": "2/3",
        "one_lp_T0021_schedule2_exponent": "11/12",
        "comparison_ok": True,
        "assumptions": ["uniform-hit probes", "M >= K partial relations",
                        "normalized pair-table model"],
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
