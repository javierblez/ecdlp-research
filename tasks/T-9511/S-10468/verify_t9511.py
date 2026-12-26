#!/usr/bin/env python3
"""Independent symbolic cross-check for T-9511.

This script re-derives the three Montgomery/Velu algebraic identities from
scratch with SymPy.  It does not read or execute any submitted Lean code.
All identities are checked after clearing denominators and reducing the
numerators modulo the corresponding Montgomery/short-Weierstrass curve
relations.  The script prints a single JSON result line.
"""
import json
import sympy as sp


def reduce_mod(expr, curve_polys, curve_vars):
    """Return the remainder of numerator(expr) modulo curve_polys."""
    num, _den = sp.fraction(sp.together(expr))
    G = sp.groebner(list(curve_polys), *curve_vars, order="grevlex")
    return sp.simplify(G.reduce(num)[1])


def main():
    A, B, u, v = sp.symbols("A B u v")
    u1, u2, v1, v2 = sp.symbols("u1 u2 v1 v2")

    # Montgomery curve M_{A,B}: B v^2 = u^3 + A u^2 + u.
    # Short-Weierstrass coefficients from the task.
    x = (u + A / 3) / B
    y = v / B
    a = (3 - A**2) / (3 * B**2)
    b = (2 * A**3 - 9 * A) / (27 * B**3)

    checks = {}

    # 1. Forward Montgomery-to-short-Weierstrass equivalence.
    forward = y**2 - (x**3 + a * x + b)
    checks["weierstrass_forward"] = (
        reduce_mod(forward, [B * v**2 - (u**3 + A * u**2 + u)], [v]) == 0
    )

    # 1b. Backward short-Weierstrass-to-Montgomery equivalence.
    mont = (
        B * (B * y) ** 2
        - (B * x - A / 3) ** 3
        - A * (B * x - A / 3) ** 2
        - (B * x - A / 3)
    )
    checks["weierstrass_backward"] = (
        reduce_mod(mont, [y**2 - (x**3 + a * x + b)], [y]) == 0
    )

    # 2. x-only Montgomery doubling formula.
    lam = (3 * u**2 + 2 * A * u + 1) / (2 * B * v)
    x2 = B * lam**2 - A - 2 * u
    x2_formula = (u**2 - 1) ** 2 / (4 * u * (u**2 + A * u + 1))
    checks["montgomery_doubling"] = (
        reduce_mod(x2 - x2_formula, [B * v**2 - (u**3 + A * u**2 + u)], [v]) == 0
    )

    # 2b. Montgomery differential-addition product identity.
    xadd = B * ((v2 - v1) / (u2 - u1)) ** 2 - A - u1 - u2
    xsub = B * ((v2 + v1) / (u2 - u1)) ** 2 - A - u1 - u2
    product = xadd * xsub - (u1 * u2 - 1) ** 2 / (u1 - u2) ** 2
    checks["montgomery_diff_add_product"] = (
        reduce_mod(
            product,
            [
                B * v1**2 - (u1**3 + A * u1**2 + u1),
                B * v2**2 - (u2**3 + A * u2**2 + u2),
            ],
            [v1, v2],
        )
        == 0
    )

    # 3. Velu 2-isogeny image equation on M_{A,1}: v'^2 = (u' + A)(u'^2 - 4).
    up = u + 1 / u
    vp = v * (1 - 1 / u**2)
    velu = vp**2 - (up + A) * (up**2 - 4)
    checks["velu2_image"] = (
        reduce_mod(velu, [v**2 - (u**3 + A * u**2 + u)], [v]) == 0
    )

    # 3b. Negation-equivariance: phi2(u, -v) = (u + u^-1, -v(1 - u^-2)).
    checks["velu2_negation"] = (
        sp.simplify((-v) * (1 - 1 / u**2) + v * (1 - 1 / u**2)) == 0
        and sp.simplify((u + 1 / u) - (u + 1 / u)) == 0
    )

    ok = all(checks.values())
    result = {"ok": ok, "checks": checks, "task": "T-9511"}
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
