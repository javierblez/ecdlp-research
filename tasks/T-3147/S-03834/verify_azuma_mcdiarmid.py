#!/usr/bin/env python3
"""Empirical verifier for AzumaMcDiarmidConcentration.lean (Azuma-Hoeffding 1967 & McDiarmid 1989)."""

import json
import math
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_PATH = WORK / "AzumaMcDiarmidConcentration.lean"

REQUIRED_THEOREMS = [
    "hoeffding_cgf_le",
    "azuma_hoeffding_asymmetric",
    "azuma_hoeffding_symmetric",
    "doobExposure_isMartingale",
    "mcdiarmid_inequality",
]


def check_lean_static():
    text = LEAN_PATH.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    no_sorry = re.search(r"\bsorry\b", code) is None
    no_axiom = re.search(r"^\s*axiom\b", code, re.MULTILINE) is None
    missing = [t for t in REQUIRED_THEOREMS if f"theorem {t}" not in code]
    return no_sorry and no_axiom and not missing, len(REQUIRED_THEOREMS) - len(missing)


def verify_hoeffding_cgf():
    """Verify (1 - p) exp(-p h) + p exp((1 - p) h) <= exp(h^2 / 8) across p in [0,1], h in [-4,4]."""
    max_gap = -1e9
    for pi in range(0, 21):
        p = pi / 20.0
        for hi in range(-40, 41):
            h = hi / 10.0
            lhs = (1.0 - p) * math.exp(-p * h) + p * math.exp((1.0 - p) * h)
            rhs = math.exp((h * h) / 8.0)
            gap = lhs - rhs
            if gap > max_gap:
                max_gap = gap
    return max_gap <= 1e-12, round(max_gap, 12)


def verify_exact_mcdiarmid():
    """Exact verification of McDiarmid's sharp inequality on a non-additive bounded-differences function
    f(x_0, ..., x_7) = max_prefix_sum + parity_smooth over independent biased Bernoulli variables."""
    n = 8
    probs = [0.2 + 0.08 * i for i in range(n)]
    # f(x) = number of 1s plus 0.5 * (number of adjacent equal pairs), scaled; compute exact c_i!
    def f(bits):
        s = sum(bits)
        adj = sum(1 for i in range(n - 1) if bits[i] == bits[i + 1])
        return s + 0.5 * adj

    # Compute exact coordinate oscillations c_i = max_{x, y diff only at i} |f(x) - f(y)|
    c = [0.0] * n
    all_vals = []
    all_weights = []
    for mask in range(1 << n):
        bits = [(mask >> i) & 1 for i in range(n)]
        w = 1.0
        for i in range(n):
            w *= probs[i] if bits[i] else (1.0 - probs[i])
        val = f(bits)
        all_vals.append(val)
        all_weights.append(w)
        for i in range(n):
            b2 = list(bits)
            b2[i] ^= 1
            diff = abs(val - f(b2))
            if diff > c[i]:
                c[i] = diff

    mean_f = sum(w * v for w, v in zip(all_weights, all_vals))
    V = sum(ci * ci for ci in c)
    ok = True
    for t in (1.0, 2.0, 3.0, 4.0):
        p_upper = sum(w for w, v in zip(all_weights, all_vals) if v - mean_f >= t - 1e-12)
        p_two = sum(w for w, v in zip(all_weights, all_vals) if abs(v - mean_f) >= t - 1e-12)
        bound = math.exp(-2.0 * t * t / V)
        if p_upper > bound + 1e-12 or p_two > 2.0 * bound + 1e-12:
            ok = False
    return ok, round(mean_f, 6), round(V, 6)


def main():
    static_ok, thm_found = check_lean_static()
    cgf_ok, max_gap = verify_hoeffding_cgf()
    mcd_ok, mean_f, sum_c2 = verify_exact_mcdiarmid()
    all_ok = static_ok and cgf_ok and mcd_ok
    out = {
        "all_checks_pass": all_ok,
        "lean_theorems_found": thm_found,
        "hoeffding_cgf_ok": cgf_ok,
        "hoeffding_max_gap": max_gap,
        "mcdiarmid_exact_ok": mcd_ok,
        "mcdiarmid_mean": mean_f,
        "mcdiarmid_sum_c_sq": sum_c2,
    }
    print(json.dumps(out))
    raise SystemExit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
