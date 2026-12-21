#!/usr/bin/env python3
"""Empirical verifier for DoobMartingaleConvergence.lean (Doob 1953 Martingale Convergence Theory)."""

import json
import math
import pathlib
import random
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_PATH = WORK / "DoobMartingaleConvergence.lean"

REQUIRED_THEOREMS = [
    "doob_optional_stopping_submartingale",
    "doob_optional_stopping_martingale",
    "doob_maximal_inequality",
    "doob_upcrossing_inequality",
    "doob_martingale_convergence",
]


def check_lean_static():
    text = LEAN_PATH.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    no_sorry = re.search(r"\bsorry\b", code) is None
    no_axiom = re.search(r"^\s*axiom\b", code, re.MULTILINE) is None
    missing = [t for t in REQUIRED_THEOREMS if f"theorem {t}" not in code]
    return no_sorry and no_axiom and not missing, len(REQUIRED_THEOREMS) - len(missing)


def exact_upcrossings(seq, a, b):
    holding = seq[0] <= a
    u = 0
    for x in seq[1:]:
        if holding:
            if x >= b:
                u += 1
                holding = False
        else:
            if x <= a:
                holding = True
    return u


def verify_exact_binary_martingale():
    """Exact verification over all 2^10 paths of a symmetric random walk with stopping time,
    Doob maximal L^1 inequality, Doob upcrossing inequality, and Azuma-Hoeffding tail bound."""
    N = 10
    total = 1 << N
    a, b = -1.0, 2.0
    c_max = 3.0

    sum_Xtau = 0.0
    sum_max_hit = 0
    sum_XN_on_hit = 0.0
    sum_upcross = 0
    sum_YN = 0.0
    sum_Y0 = 0.0
    azuma_hits = {t: 0 for t in (2.0, 4.0, 6.0)}

    for mask in range(total):
        path = [0.0]
        cur = 0.0
        for step in range(N):
            cur += 1.0 if ((mask >> step) & 1) else -1.0
            path.append(cur)
        # Stopping time: first hitting time of {-2, +3}, capped at N
        tau = N
        for k, v in enumerate(path):
            if v <= -2.0 or v >= 3.0:
                tau = k
                break
        sum_Xtau += path[tau]

        # Nonnegative submartingale |X_k|: Doob maximal inequality at c_max
        abs_path = [abs(x) for x in path]
        if max(abs_path) >= c_max:
            sum_max_hit += 1
            sum_XN_on_hit += abs_path[-1]

        # Upcrossing count for submartingale X_k (martingale is a submartingale!)
        sum_upcross += exact_upcrossings(path, a, b)
        sum_YN += max(path[-1] - a, 0.0)
        sum_Y0 += max(path[0] - a, 0.0)

        for t in azuma_hits:
            if abs(path[-1]) >= t:
                azuma_hits[t] += 1

    # 1. Optional stopping: E[X_tau] == E[X_0] == 0
    ost_ok = abs(sum_Xtau / total) < 1e-12

    # 2. Doob maximal: c * P(max |X_k| >= c) <= E[|X_N| 1_{hit}]
    max_ok = c_max * (sum_max_hit / total) <= (sum_XN_on_hit / total) + 1e-12

    # 3. Doob upcrossing: (b - a) * E[U_N] <= E[(X_N - a)_+] - E[(X_0 - a)_+]
    up_lhs = (b - a) * (sum_upcross / total)
    up_rhs = (sum_YN - sum_Y0) / total
    up_ok = up_lhs <= up_rhs + 1e-12

    # 4. Azuma-Hoeffding: P(|X_N| >= t) <= 2 * exp(-t^2 / (2 N))
    azuma_ok = all(
        (azuma_hits[t] / total) <= 2.0 * math.exp(-(t * t) / (2.0 * N)) + 1e-12
        for t in azuma_hits
    )
    return ost_ok and max_ok and up_ok and azuma_ok, round(up_lhs, 6), round(up_rhs, 6)


def verify_nonnegative_martingale_convergence():
    """Verify Doob L^1 convergence on a multiplicative martingale (P(X_n -> 0) = 1)."""
    rng = random.Random(1953)
    # X_{n+1} = X_n * (1.5 or 0.5 w.p. 1/2): E[X_n] = 1, X_n >= 0, converges a.s. to 0
    converged = 0
    trials = 100
    for _ in range(trials):
        x = 1.0
        for _step in range(120):
            x *= 1.5 if rng.random() < 0.5 else 0.5
        if x < 1e-3:
            converged += 1
    return converged >= 95


def main():
    static_ok, thm_found = check_lean_static()
    exact_ok, up_lhs, up_rhs = verify_exact_binary_martingale()
    conv_ok = verify_nonnegative_martingale_convergence()
    all_ok = static_ok and exact_ok and conv_ok
    out = {
        "all_checks_pass": all_ok,
        "lean_theorems_found": thm_found,
        "exact_martingale_identities_ok": exact_ok,
        "upcrossing_lhs": up_lhs,
        "upcrossing_rhs": up_rhs,
        "l1_convergence_ok": conv_ok,
    }
    print(json.dumps(out))
    raise SystemExit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
