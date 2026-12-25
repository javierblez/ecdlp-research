#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9244 (ECDLP.R400.H2):
  - Verifies exact integral Kronecker congruence Phi_2(X, Y) - (X^2 - Y)(X - Y^2) = 2*Q(X, Y)
    over Z (50 deterministic pairs) and mod 2 over F_2 (exhaustive 4 pairs).
  - Verifies exact homogenized Fricke X_0(2) vanishing Phi_2^hom((tau+16)^3*tau, (tau+256)^3, tau^2) = 0
    over Z (50 values).
  - Verifies affine Phi_2(j_1(tau), j_2(tau)) = 0 (mod p) and Fricke involution
    w_2(tau) = 4096/tau swapping (j_1, j_2) across 100 distinct values of tau in F_{1000003}^*.
  - Verifies all 4 CM specializations tau in {-16, -64, 8, 64} producing
    (0, 54000), (1728, 1728), (1728, 287496), and (8000, 8000) both over Q (exact fractions)
    and over F_{1000003}, plus explicit Velu 2-isogeny realization on curves parametrized by tau.
"""

from fractions import Fraction
import json
import random
import sys
import time

SEED = 9244
P = 1000003


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def phi2_int(x: int, y: int) -> int:
    return (
        x ** 3
        + y ** 3
        - (x * y) ** 2
        + 1488 * (x * x * y + x * y * y)
        - 162000 * (x * x + y * y)
        + 40773375 * x * y
        + 8748000000 * (x + y)
        - 157464000000000
    )


def phi2_kronecker_quot_int(x: int, y: int) -> int:
    return (
        744 * (x * x * y + x * y * y)
        - 81000 * (x * x + y * y)
        + 20386688 * x * y
        + 4374000000 * (x + y)
        - 78732000000000
    )


def phi2_hom_int(x: int, y: int, z: int) -> int:
    return (
        (x ** 3 + y ** 3) * z
        - (x * y) ** 2
        + 1488 * (x * x * y + x * y * y) * z
        - 162000 * (x * x + y * y) * (z ** 2)
        + 40773375 * x * y * (z ** 2)
        + 8748000000 * (x + y) * (z ** 3)
        - 157464000000000 * (z ** 4)
    )


def phi2_mod_p(x: int, y: int) -> int:
    x %= P
    y %= P
    x2 = (x * x) % P
    y2 = (y * y) % P
    return (
        x2 * x
        + y2 * y
        - x2 * y2
        + 1488 * (x2 * y + x * y2)
        - 162000 * (x2 + y2)
        + 40773375 * x * y
        + 8748000000 * (x + y)
        - 157464000000000
    ) % P


def j1_mod_p(tau: int) -> int:
    tau %= P
    assert tau != 0
    return (pow(tau + 16, 3, P) * pow(tau, P - 2, P)) % P


def j2_mod_p(tau: int) -> int:
    tau %= P
    assert tau != 0
    return (pow(tau + 256, 3, P) * pow((tau * tau) % P, P - 2, P)) % P


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    assert is_prime(P)

    # 1. Exact Z Kronecker congruence and F_2 exhaustive check
    z_kronecker_checks = 50
    for _ in range(z_kronecker_checks):
        x = rng.randint(-100000, 100000)
        y = rng.randint(-100000, 100000)
        lhs = phi2_int(x, y) - (x * x - y) * (x - y * y)
        rhs = 2 * phi2_kronecker_quot_int(x, y)
        if lhs != rhs:
            violations += 1

    f2_exhaustive_checks = 0
    for x in (0, 1):
        for y in (0, 1):
            if (phi2_int(x, y) - (x * x - y) * (x - y * y)) % 2 != 0:
                violations += 1
            f2_exhaustive_checks += 1

    # 2. Exact Z homogenized X_0(2) vanishing check
    z_x02_checks = 50
    for _ in range(z_x02_checks):
        tau = rng.randint(-5000, 5000)
        X = ((tau + 16) ** 3) * tau
        Y = (tau + 256) ** 3
        Z = tau * tau
        if phi2_hom_int(X, Y, Z) != 0:
            violations += 1

    # 3. CM specializations tau in {-16, -64, 8, 64} over Q and mod P
    cm_specs = [
        (-16, (0, 54000)),
        (-64, (1728, 1728)),
        (8, (1728, 287496)),
        (64, (8000, 8000)),
    ]
    cm_exact_checks = 0
    cm_mod_p_checks = 0
    for tau, (exp_j1, exp_j2) in cm_specs:
        # Exact rational check
        q1 = Fraction((tau + 16) ** 3, tau)
        q2 = Fraction((tau + 256) ** 3, tau * tau)
        if q1 != exp_j1 or q2 != exp_j2:
            violations += 1
        if phi2_int(exp_j1, exp_j2) != 0:
            violations += 1
        cm_exact_checks += 1

        # Mod P check
        m1 = j1_mod_p(tau)
        m2 = j2_mod_p(tau)
        if m1 != exp_j1 % P or m2 != exp_j2 % P:
            violations += 1
        if phi2_mod_p(m1, m2) != 0:
            violations += 1
        cm_mod_p_checks += 1

    # 4. 100 distinct tau in F_{1000003}^* (including the 4 CM tau + 96 random)
    taus = [tau % P for tau, _ in cm_specs]
    seen_tau = set(taus)
    while len(taus) < 100:
        t_cand = rng.randrange(1, P)
        if t_cand not in seen_tau:
            seen_tau.add(t_cand)
            taus.append(t_cand)

    tau_phi2_checks = 0
    fricke_involution_checks = 0
    velu_cross_checks = 0
    for tau in taus:
        j1 = j1_mod_p(tau)
        j2 = j2_mod_p(tau)
        if phi2_mod_p(j1, j2) != 0 or phi2_mod_p(j2, j1) != 0:
            violations += 1
        tau_phi2_checks += 1

        # Fricke involution w_2(tau) = 4096 / tau
        w_tau = (4096 * pow(tau, P - 2, P)) % P
        if j1_mod_p(w_tau) != j2 or j2_mod_p(w_tau) != j1:
            violations += 1
        fricke_involution_checks += 1

        # Direct algebraic 2-isogeny realization:
        # For y^2 = u^3 + c*u^2 + d*u with c^2 / d = (tau + 64) / 16 (wait: let f = tau/16,
        # s = c^2/d = f + 4 = (tau + 64)/16 => j(E) = 256*(s-3)^3/(s-4) = (tau+16)^3/tau = j1(tau),
        # and Velu codomain E': y^2 = U^3 - 2c U^2 + (c^2 - 4d) U has
        # j(E') = 256*(s+12)^3/(s-4)^2 = (tau+256)^3/tau^2 = j2(tau)!)
        # Take c = 1, d = 16 / (tau + 64) whenever tau != -64 mod P:
        denom_s = (tau + 64) % P
        if denom_s != 0:
            c = 1
            d = (16 * pow(denom_s, P - 2, P)) % P
            # Check non-singular: d != 0 and c^2 - 4d != 0 (holds since tau != 0)
            c2_m_4d = (c * c - 4 * d) % P
            assert d != 0 and c2_m_4d != 0
            # j(y^2 = u^3 + c u^2 + d u) = 256 * (c^2 - 3d)^3 / (d^2 * (c^2 - 4d))
            je = (256 * pow((c * c - 3 * d) % P, 3, P) * pow((d * d * c2_m_4d) % P, P - 2, P)) % P
            # Velu 2-isogeny with kernel {(0,0), O} gives E': y^2 = U^3 + c' U^2 + d' U, c'=-2c, d'=c^2-4d
            cp = (-2 * c) % P
            dp = c2_m_4d
            cp2_m_4dp = (cp * cp - 4 * dp) % P
            jep = (256 * pow((cp * cp - 3 * dp) % P, 3, P) * pow((dp * dp * cp2_m_4dp) % P, P - 2, P)) % P
            if je != j1 or jep != j2:
                violations += 1
            velu_cross_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9244 elapsed_s={elapsed:.4f}\n")

    result = {
        "seed": SEED,
        "p": P,
        "z_kronecker_checks": z_kronecker_checks,
        "f2_exhaustive_checks": f2_exhaustive_checks,
        "z_x02_hom_checks": z_x02_checks,
        "cm_exact_checks": cm_exact_checks,
        "cm_mod_p_checks": cm_mod_p_checks,
        "cm_pair_neg16": [j1_mod_p(-16), j2_mod_p(-16)],
        "cm_pair_neg64": [j1_mod_p(-64), j2_mod_p(-64)],
        "cm_pair_8": [j1_mod_p(8), j2_mod_p(8)],
        "cm_pair_64": [j1_mod_p(64), j2_mod_p(64)],
        "tau_phi2_checks": tau_phi2_checks,
        "fricke_involution_checks": fricke_involution_checks,
        "velu_2isogeny_cross_checks": velu_cross_checks,
        "violations": violations,
        "all_checks_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
