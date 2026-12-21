#!/usr/bin/env python3
"""Pure-Python stdlib verifier for DescartesRuleOfSigns.lean (1637)."""
import json
import random


def poly_mul(p, q):
    out = [0.0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def sign_changes(coeffs):
    nz = [c for c in coeffs if abs(c) > 1e-12]
    return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)


def verify():
    rng = random.Random(16370608)
    trials = 40
    pos_bound_ok = 0
    pos_parity_ok = 0
    neg_bound_ok = 0
    neg_parity_ok = 0

    for _ in range(trials):
        n_pos = rng.randint(0, 4)
        n_neg = rng.randint(0, 3)
        n_zero = rng.randint(0, 2)
        n_quad = rng.randint(0, 2)  # strictly positive irreducible quadratics (x-a)^2 + b^2
        p = [1.0 if rng.random() < 0.5 else -1.0]
        for _ in range(n_zero):
            p = poly_mul(p, [0.0, 1.0])
        for _ in range(n_pos):
            r = rng.randint(1, 7)
            p = poly_mul(p, [-float(r), 1.0])
        for _ in range(n_neg):
            r = rng.randint(1, 7)
            p = poly_mul(p, [float(r), 1.0])
        for _ in range(n_quad):
            a = rng.randint(-3, 3)
            b = rng.randint(1, 4)
            p = poly_mul(p, [float(a * a + b * b), float(-2 * a), 1.0])

        sc_pos = sign_changes(p)
        p_neg = [c * ((-1) ** k) for k, c in enumerate(p)]
        sc_neg = sign_changes(p_neg)

        if n_pos <= sc_pos:
            pos_bound_ok += 1
        if (sc_pos - n_pos) % 2 == 0:
            pos_parity_ok += 1
        if n_neg <= sc_neg:
            neg_bound_ok += 1
        if (sc_neg - n_neg) % 2 == 0:
            neg_parity_ok += 1

    out = {
        "trials": trials,
        "pos_bound_ok": pos_bound_ok,
        "pos_parity_ok": pos_parity_ok,
        "neg_bound_ok": neg_bound_ok,
        "neg_parity_ok": neg_parity_ok,
        "all_checks_pass": (
            pos_bound_ok == trials
            and pos_parity_ok == trials
            and neg_bound_ok == trials
            and neg_parity_ok == trials
        ),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
