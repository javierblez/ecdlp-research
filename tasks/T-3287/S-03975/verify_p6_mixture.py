#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for P6MixtureAIC.lean."""
import hashlib
import json
import time
from fractions import Fraction


def mix(p, m1, m2):
    return p * m1 + (1 - p) * m2


def main():
    t0 = time.perf_counter()
    m1, m2 = Fraction(2_600_000), Fraction(5_250_000)
    ps = [Fraction(2889, 10000), Fraction(1077, 10000), Fraction(345, 10000), Fraction(0)]
    vals = [mix(p, m1, m2) for p in ps]
    for p, m in zip(ps, vals):
        assert m == m2 - p * (m2 - m1)
        if 0 < p < 1:
            assert m1 < m < m2
            var_ex = p * (m1 - m) ** 2 + (1 - p) * (m2 - m) ** 2
            assert var_ex == p * (1 - p) * (m2 - m1) ** 2 > 0
    assert vals[0] < vals[1] < vals[2] < vals[3] == m2
    assert vals[2] - vals[0] == (ps[0] - ps[2]) * (m2 - m1)
    sha = hashlib.sha256(open("P6MixtureAIC.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({
        "ok": True,
        "module": "P6MixtureAIC",
        "lean_sha256": sha,
        "pooled_means_frac": [round(float(v), 1) for v in vals],
        "spurious_rise_56_to_72": round(float(vals[2] - vals[0]), 1),
        "verify_s": round(time.perf_counter() - t0, 4),
    }))


if __name__ == "__main__":
    main()
