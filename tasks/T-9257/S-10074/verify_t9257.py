#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9257 (ECDLP.R401.H2):
Verifies exact integral Kronecker congruence Phi_3(X,Y) - (X^3-Y)(X-Y^3) = 3*Q3(X,Y),
Fricke X_0(3) parametrization Phi_3(j1(tau), j2(tau)) == 0 (mod 1000003) across 100
distinct values of tau in F_1000003*, and CM specializations tau in {-27, -3, 27}
yielding (0, 0), (0, -12288000), and (54000, 54000) both over Q and mod 1000003.
"""

from fractions import Fraction
import json
import random
import sys
import time

SEED = 9257
P = 1000003
NUM_TAU = 100


def phi3_int(X: int, Y: int) -> int:
    return (
        X**4
        + Y**4
        - X**3 * Y**3
        + 2232 * (X**3 * Y**2 + X**2 * Y**3)
        - 1069956 * (X**3 * Y + X * Y**3)
        + 36864000 * (X**3 + Y**3)
        + 2587918086 * X**2 * Y**2
        + 8900222976000 * (X**2 * Y + X * Y**2)
        + 452984832000000 * (X**2 + Y**2)
        - 770845966336000000 * X * Y
        + 1855425871872000000000 * (X + Y)
    )


def q3_int(X: int, Y: int) -> int:
    return (
        744 * (X**3 * Y**2 + X**2 * Y**3)
        - 356652 * (X**3 * Y + X * Y**3)
        + 12288000 * (X**3 + Y**3)
        + 862639362 * X**2 * Y**2
        + 2966740992000 * (X**2 * Y + X * Y**2)
        + 150994944000000 * (X**2 + Y**2)
        - 256948655445333333 * X * Y
        + 618475290624000000000 * (X + Y)
    )


def phi3_mod(X: int, Y: int, p: int = P) -> int:
    X %= p
    Y %= p
    X2 = (X * X) % p
    X3 = (X2 * X) % p
    X4 = (X2 * X2) % p
    Y2 = (Y * Y) % p
    Y3 = (Y2 * Y) % p
    Y4 = (Y2 * Y2) % p
    return (
        X4
        + Y4
        - X3 * Y3
        + 2232 * (X3 * Y2 + X2 * Y3)
        - 1069956 * (X3 * Y + X * Y3)
        + 36864000 * (X3 + Y3)
        + 2587918086 * X2 * Y2
        + 8900222976000 * (X2 * Y + X * Y2)
        + 452984832000000 * (X2 + Y2)
        - 770845966336000000 * X * Y
        + 1855425871872000000000 * (X + Y)
    ) % p


def j1_mod(tau: int, p: int = P) -> int:
    return ((tau + 27) * pow(tau + 3, 3, p) * pow(tau, -1, p)) % p


def j2_mod(tau: int, p: int = P) -> int:
    return ((tau + 27) * pow(tau + 243, 3, p) * pow(tau, -3, p)) % p


def j1_exact(tau: int) -> Fraction:
    t = Fraction(tau)
    return (t + 27) * (t + 3) ** 3 / t


def j2_exact(tau: int) -> Fraction:
    t = Fraction(tau)
    return (t + 27) * (t + 243) ** 3 / (t**3)


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Exact integral Kronecker congruence checks over Z
    kronecker_checked = 0
    kronecker_passed = 0
    for x in range(-4, 5):
        for y in range(-4, 5):
            kronecker_checked += 1
            lhs = phi3_int(x, y) - (x**3 - y) * (x - y**3)
            rhs = 3 * q3_int(x, y)
            if lhs == rhs and lhs % 3 == 0:
                kronecker_passed += 1
            else:
                violations += 1

    # 2. Exact CM specializations at tau in {-27, -3, 27} over Q and mod 1000003
    cm_specs = [
        (-27, 0, 0),
        (-3, 0, -12288000),
        (27, 54000, 54000),
    ]
    cm_exact_passed = 0
    cm_mod_passed = 0
    for tau, exp_j1, exp_j2 in cm_specs:
        q1, q2 = j1_exact(tau), j2_exact(tau)
        if q1 == exp_j1 and q2 == exp_j2 and phi3_int(exp_j1, exp_j2) == 0:
            cm_exact_passed += 1
        else:
            violations += 1
        m1, m2 = j1_mod(tau % P), j2_mod(tau % P)
        if m1 == exp_j1 % P and m2 == exp_j2 % P and phi3_mod(m1, m2) == 0:
            cm_mod_passed += 1
        else:
            violations += 1

    # 3. 100 distinct tau in F_1000003* (including CM taus + 97 seeded random taus)
    taus = [(-27) % P, (-3) % P, 27]
    seen_tau = set(taus)
    while len(taus) < NUM_TAU:
        t = rng.randrange(1, P)
        if t not in seen_tau:
            seen_tau.add(t)
            taus.append(t)

    tau_phi3_passed = 0
    tau_fricke_passed = 0
    for tau in taus:
        j1 = j1_mod(tau)
        j2 = j2_mod(tau)
        if phi3_mod(j1, j2) == 0 and phi3_mod(j2, j1) == 0:
            tau_phi3_passed += 1
        else:
            violations += 1
        w3 = (729 * pow(tau, -1, P)) % P
        if j1_mod(w3) == j2 and j2_mod(w3) == j1:
            tau_fricke_passed += 1
        else:
            violations += 1

    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t9257] p={P} kronecker={kronecker_passed}/{kronecker_checked} "
        f"cm_exact={cm_exact_passed}/3 cm_mod={cm_mod_passed}/3 "
        f"tau_phi3={tau_phi3_passed}/{NUM_TAU} fricke={tau_fricke_passed}/{NUM_TAU} "
        f"elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9257",
        "seed": SEED,
        "p": P,
        "kronecker_int_checked": kronecker_checked,
        "kronecker_int_passed": kronecker_passed,
        "cm_exact_passed": cm_exact_passed,
        "cm_mod_passed": cm_mod_passed,
        "cm_neg27_j1": j1_mod((-27) % P),
        "cm_neg27_j2": j2_mod((-27) % P),
        "cm_neg3_j1": j1_mod((-3) % P),
        "cm_neg3_j2": j2_mod((-3) % P),
        "cm_pos27_j1": j1_mod(27),
        "cm_pos27_j2": j2_mod(27),
        "tau_samples": NUM_TAU,
        "tau_phi3_zero_passed": tau_phi3_passed,
        "tau_fricke_swap_passed": tau_fricke_passed,
        "violations": violations,
        "ok": (
            violations == 0
            and kronecker_passed == kronecker_checked
            and cm_exact_passed == 3
            and cm_mod_passed == 3
            and tau_phi3_passed == NUM_TAU
            and tau_fricke_passed == NUM_TAU
        ),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
