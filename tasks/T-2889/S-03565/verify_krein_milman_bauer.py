#!/usr/bin/env python3
"""Pure-Python stdlib verifier for KreinMilmanBauer.lean (1940/1958)."""
import json
import random


def verify():
    rng = random.Random(19401958)
    # Compact convex polytope K = [-1, 1]^4 in R^4: extreme points are the 16 vertices {+-1}^4
    verts = [[1.0 if (m >> i) & 1 else -1.0 for i in range(4)] for m in range(16)]
    trials = 40
    bauer_ok = 0

    for _ in range(trials):
        # Random continuous convex quadratic + linear + L1 function f(x) = sum a_i x_i^2 + b_i x_i + c_i |x_i|
        a = [rng.uniform(0.0, 2.0) for _ in range(4)]
        b = [rng.uniform(-3.0, 3.0) for _ in range(4)]
        c = [rng.uniform(0.0, 2.0) for _ in range(4)]

        def f(x):
            return sum(a[i] * x[i] * x[i] + b[i] * x[i] + c[i] * abs(x[i]) for i in range(4))

        max_ext = max(f(v) for v in verts)
        # Sample 100 interior/boundary convex combinations of extreme points
        max_sample = max_ext
        for _ in range(100):
            w = [rng.random() for _ in range(16)]
            s = sum(w)
            pt = [sum(w[j] * verts[j][i] for j in range(16)) / s for i in range(4)]
            val = f(pt)
            if val > max_sample:
                max_sample = val
        if max_sample <= max_ext + 1e-12:
            bauer_ok += 1

    out = {
        "polytope_vertices": len(verts),
        "convex_functions_tested": trials,
        "bauer_max_at_extreme_ok": bauer_ok,
        "all_checks_pass": bauer_ok == trials,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
