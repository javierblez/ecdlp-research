#!/usr/bin/env python3
"""Pure-Python stdlib verifier for SturmRealRoots.lean (1829)."""
import json
import random


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and abs(p[-1]) < 1e-12:
        p.pop()
    return p


def poly_mul(p, q):
    out = [0.0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return poly_trim(out)


def poly_deriv(p):
    if len(p) <= 1:
        return [0.0]
    return poly_trim([k * p[k] for k in range(1, len(p))])


def poly_rem(a, b):
    a = list(a)
    b = poly_trim(b)
    db = len(b) - 1
    lb = b[-1]
    while len(a) - 1 >= db and (len(a) > 1 or abs(a[0]) > 1e-12):
        shift = len(a) - 1 - db
        coef = a[-1] / lb
        for i in range(db + 1):
            a[shift + i] -= coef * b[i]
        a.pop()
    return poly_trim(a)


def poly_eval(p, x):
    val = 0.0
    for c in reversed(p):
        val = val * x + c
    return val


def sturm_chain(p):
    seq = [poly_trim(p), poly_deriv(p)]
    while len(seq[-1]) > 1:
        r = poly_rem(seq[-2], seq[-1])
        if len(r) == 1 and abs(r[0]) < 1e-11:
            break
        seq.append([-c for c in r])
    return seq


def sturm_var(seq, x):
    vals = [poly_eval(q, x) for q in seq]
    nz = [v for v in vals if abs(v) > 1e-10]
    return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)


def verify():
    rng = random.Random(18290523)
    trials = 35
    exact_matches = 0
    monotone_ok = 0

    for _ in range(trials):
        # Distinct integer roots in [-8, 8] plus optional positive irreducible quadratic
        k = rng.randint(1, 5)
        roots = sorted(rng.sample(range(-8, 9), k))
        p = [1.0 if rng.random() < 0.5 else -1.0]
        for r in roots:
            p = poly_mul(p, [-float(r), 1.0])
        if rng.random() < 0.5:
            a0 = rng.randint(-3, 3)
            b0 = rng.randint(1, 3)
            p = poly_mul(p, [float(a0 * a0 + b0 * b0), float(-2 * a0), 1.0])
        seq = sturm_chain(p)
        # Test random non-root interval (a, b) with half-integer endpoints
        lo = rng.randint(-10, 4) - 0.5
        hi = rng.randint(int(lo + 2), 10) + 0.5
        va = sturm_var(seq, lo)
        vb = sturm_var(seq, hi)
        expected = sum(1 for r in roots if lo < r < hi)
        if vb <= va:
            monotone_ok += 1
        if va - vb == expected:
            exact_matches += 1

    out = {
        "trials": trials,
        "exact_root_count_matches": exact_matches,
        "monotone_ok": monotone_ok,
        "all_checks_pass": exact_matches == trials and monotone_ok == trials,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
