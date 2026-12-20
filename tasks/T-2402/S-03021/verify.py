#!/usr/bin/env python3
"""Independent stdlib verifier for T-2402 (exact GGM + cofactor EC)."""
import json
from pathlib import Path
from analyze_ec import compute as compute_ec
from compute_exact import compute as compute_exact
from curvegen import is_prime, mul
from exact import replay_policy
from pack_ec import decode, unpack

def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    X, Y = Q
    if x == X:
        if (y + Y) % p == 0:
            return None
        slope = (3 * x * x + a) * pow(2 * y, p - 2, p) % p
    else:
        slope = (Y - y) * pow((X - x) % p, p - 2, p) % p
    z = (slope * slope - x - X) % p
    return z, (slope * (x - z) - y) % p

def ec_mul(n, P, p, a):
    R = None
    while n:
        if n & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        n //= 2
    return R

def em(n, P, cv):
    return ec_mul(n, P, cv["p"], cv["a"])

ROOT = Path(__file__).resolve().parent

def main():
    expected_exact = json.loads(decode((ROOT / "exact.json.lzma.b85").read_text()))
    expected_policies = json.loads(decode((ROOT / "policies.json.lzma.b85").read_text()))
    actual_exact, actual_policies = compute_exact()
    actual_exact = json.loads(json.dumps(actual_exact, sort_keys=True))
    actual_policies = json.loads(json.dumps(actual_policies, sort_keys=True))
    assert actual_exact == expected_exact and actual_policies == expected_policies
    for case in expected_exact["t5"]:
        n, model = case["N"], case["model"]
        key = f"Z{n}_Model{model}"
        policy = {}
        for entry in expected_policies[key]:
            forms = frozenset(tuple(form) for form in entry["forms"])
            choice = entry["choice"]
            policy[forms, entry["remaining"], int(entry["alive"], 16)] = (tuple(choice), ()) if choice is not None else None
        from exact import distributions
        value = replay_policy(n, distributions(n)["uniform"], 5, model == "B", policy)
        assert str(value) == case["adaptive"]

    curves = json.loads((ROOT / "curves.json").read_text())["curves"]
    assert len(curves) == 16
    for cv in curves:
        p, r, N, h = cv["p"], cv["r"], cv["N"], cv["h"]
        R = cv["Rx"], cv["Ry"]
        assert is_prime(p) and is_prime(r) and N == h * r and h in (4, 8)
        assert r.bit_length() == cv["bits"]
        assert (R[1] ** 2 - R[0] ** 3 - cv["a"] * R[0] - cv["b"]) % p == 0
        assert (4 * cv["a"] ** 3 + 27 * cv["b"] ** 2) % p != 0
        assert (N - (p + 1)) ** 2 <= 4 * p
        assert em(N, R, cv) is None and em(N // 2, R, cv) is not None and em(r, R, cv) is not None
        # R has exact order N; 2N is outside the Hasse interval, so #E=N.
        assert 2 * N > p + 1 + 2 * (p ** 0.5)
        P = em(h, R, cv)
        assert P is not None and em(r, P, cv) is None
        RH = em(r, R, cv)
        assert RH is not None and em(h, RH, cv) is None and em(h // 2, RH, cv) is not None

    rows = unpack(decode((ROOT / "ec.bin.lzma.b85").read_text()), curves)
    assert len(rows) == 1600
    scalar_checks = 0
    for row in rows:
        cv = curves[row["curve"]]
        p, r, N, h = cv["p"], cv["r"], cv["N"], cv["h"]
        R = cv["Rx"], cv["Ry"]
        assert row["ok_ph"] == row["ok_full"] == 1
        assert row["k_ph"] == row["k_full"] == row["n"] and 1 <= row["n"] < N
        assert row["k_ph"] % h == row["x_h"] and row["k_ph"] % r == row["x_r"]
        Q = em(row["n"], R, cv)
        assert em(row["k_ph"], R, cv) == Q and em(row["k_full"], R, cv) == Q
        scalar_checks += 2
        P, Qsub = em(h, R, cv), em(h, Q, cv)
        assert em(row["x_r"], P, cv) == Qsub
        RH, QH = em(r, R, cv), em(r, Q, cv)
        assert em(row["x_h"], RH, cv) == QH
        assert row["adds_ph"] >= row["x_h"] + 1 and row["adds_full"] > 0
        assert row["setup_ph"] > 0 and row["setup_full"] > 0
    ec_analysis = compute_ec(curves, rows)
    published_ec = json.loads((ROOT / "ec_analysis.json").read_text())
    assert ec_analysis == published_ec and ec_analysis["all_ratio_targets_in_ci"] and ec_analysis["all_slopes_in_band"]
    summary = expected_exact["summary"]
    output = {
        "ok": True,
        "exact_cells": summary["exact_cells"],
        "shoup_uniform_checks": summary["shoup_uniform_checks"],
        "nonuniform_coset_checks": summary["nonuniform_coset_checks"],
        "full_adaptive_dp_cells": summary["full_adaptive_dp_cells"],
        "model_B_uniform_gain_cells": len(summary["model_B_uniform_gains_even_orders"]),
        "T4_surges_over_12": len(summary["T4_surges_over_12"]),
        "T5_strict_adaptive_gains": {f"{x['N']}:{x['model']}": x["gain"] for x in summary["T5_cases"]},
        "adaptive_policies_replayed": len(expected_policies),
        "curves_certified": len(curves),
        "paired_solves": len(rows),
        "scalar_verifications": scalar_checks,
        "h4_ratio": ec_analysis["4"]["ratio_full_over_ph"],
        "h4_ratio_ci95": ec_analysis["4"]["ratio_ci95"],
        "h8_ratio": ec_analysis["8"]["ratio_full_over_ph"],
        "h8_ratio_ci95": ec_analysis["8"]["ratio_ci95"],
        "ratio_targets_in_ci": True,
        "slopes_in_band": True,
    }
    text = json.dumps(output, sort_keys=True)
    assert len(text) < 6000
    print(text)

if __name__ == "__main__":
    main()
