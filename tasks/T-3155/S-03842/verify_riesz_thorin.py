#!/usr/bin/env python3
"""Empirical verifier for RieszThorinHadamard.lean (Hadamard Three-Lines, Riesz-Thorin, Schur, Hausdorff-Young)."""

import cmath
import json
import math
import pathlib
import random
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_PATH = WORK / "RieszThorinHadamard.lean"

REQUIRED_THEOREMS = [
    "hadamard_three_lines",
    "holder_weighted",
    "lpNorm_dual_attainment",
    "riesz_thorin_interpolation",
    "schur_test_lp",
    "dft_plancherel",
    "hausdorff_young_dft",
]


def check_lean_static():
    text = LEAN_PATH.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    no_sorry = re.search(r"\bsorry\b", code) is None
    no_axiom = re.search(r"^\s*axiom\b", code, re.MULTILINE) is None
    missing = [t for t in REQUIRED_THEOREMS if f"theorem {t}" not in code]
    return no_sorry and no_axiom and not missing, len(REQUIRED_THEOREMS) - len(missing)


def lp_norm(u, alpha):
    if alpha == 0.0:
        return max(abs(x) for x in u)
    p = 1.0 / alpha
    return sum(abs(x) ** p for x in u) ** alpha


def verify_hadamard_three_lines():
    """Verify Hadamard three-lines log-convexity on sample entire bounded functions on the strip."""
    # f(z) = 2^(1-z) * 5^z + 0.3 * cos(z) / cosh(1): bound on Re z = 0 and Re z = 1
    def f(z):
        # Bounded entire function on 0 <= Re z <= 1 since |cos(i*z)| <= cosh(1)
        return cmath.exp((1.0 - z) * math.log(2.0) + z * math.log(5.0)) * (1.0 + 0.25 * cmath.cos(1j * z))

    ys = [k * 0.1 for k in range(-100, 101)]
    M0 = max(abs(f(complex(0.0, y))) for y in ys)
    M1 = max(abs(f(complex(1.0, y))) for y in ys)
    for x in (0.1, 0.25, 0.5, 0.75, 0.9):
        for y in (-5.0, -1.0, 0.0, 1.5, 4.0):
            val = abs(f(complex(x, y)))
            bound = (M0 ** (1.0 - x)) * (M1 ** x)
            if val > bound + 1e-9:
                return False
    return True


def verify_schur_and_riesz_thorin():
    """Verify Schur's L^p test and Riesz-Thorin interpolation on random complex matrices."""
    rng = random.Random(1927)
    m, n = 6, 5
    A = [[complex(rng.uniform(-2, 2), rng.uniform(-2, 2)) for _ in range(m)] for _ in range(n)]
    C = max(sum(abs(A[i][j]) for i in range(n)) for j in range(m))
    R = max(sum(abs(A[i][j]) for j in range(m)) for i in range(n))
    for alpha in (0.0, 0.2, 0.5, 0.75, 1.0):
        bound_coeff = (C ** alpha) * (R ** (1.0 - alpha))
        for _ in range(40):
            u = [complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(m)]
            Au = [sum(A[i][j] * u[j] for j in range(m)) for i in range(n)]
            if lp_norm(Au, alpha) > bound_coeff * lp_norm(u, alpha) + 1e-10:
                return False
    return True


def verify_dft_plancherel_and_hausdorff_young():
    """Verify exact Plancherel isometry and Hausdorff-Young inequality for unitary DFT."""
    rng = random.Random(1939)
    max_plancherel_err = 0.0
    for N in (4, 7, 12):
        inv_sqrt = 1.0 / math.sqrt(N)
        for _ in range(25):
            u = [complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(N)]
            Fu = [
                inv_sqrt * sum(cmath.exp(-2j * math.pi * j * k / N) * u[j] for j in range(N))
                for k in range(N)
            ]
            err = abs(lp_norm(Fu, 0.5) - lp_norm(u, 0.5))
            max_plancherel_err = max(max_plancherel_err, err)
            if err > 1e-11:
                return False, max_plancherel_err
            for alpha in (0.5, 0.6, 0.75, 0.9, 1.0):
                lhs = lp_norm(Fu, 1.0 - alpha)
                rhs = (N ** (0.5 - alpha)) * lp_norm(u, alpha)
                if lhs > rhs + 1e-10:
                    return False, max_plancherel_err
    return True, max_plancherel_err


def main():
    static_ok, thm_found = check_lean_static()
    hadamard_ok = verify_hadamard_three_lines()
    schur_ok = verify_schur_and_riesz_thorin()
    hy_ok, max_planch_err = verify_dft_plancherel_and_hausdorff_young()
    all_ok = static_ok and hadamard_ok and schur_ok and hy_ok
    out = {
        "all_checks_pass": all_ok,
        "lean_theorems_found": thm_found,
        "hadamard_three_lines_ok": hadamard_ok,
        "schur_riesz_thorin_ok": schur_ok,
        "hausdorff_young_dft_ok": hy_ok,
        "max_plancherel_err": round(max_planch_err, 15),
    }
    print(json.dumps(out))
    raise SystemExit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
