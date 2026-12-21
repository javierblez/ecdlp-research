#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for Bernstein Polynomial Approximation & Popoviciu's 5/4 Rate."""
import hashlib
import json
import math
import pathlib
import sys


def bernstein_eval(f, n: int, x: float) -> float:
    total = 0.0
    for k in range(n + 1):
        b = math.comb(n, k) * (x ** k) * ((1.0 - x) ** (n - k))
        total += f(k / n) * b
    return total


def main():
    here = pathlib.Path(__file__).resolve().parent
    lean_file = here / "BernsteinPopoviciu.lean"
    lean_sha256 = hashlib.sha256(lean_file.read_text(encoding="utf-8").encode("utf-8")).hexdigest()

    # 1. Verify exact moments & variance x(1-x)/n across n = 1..20 and 21 grid points
    max_moment_err = 0.0
    for n in range(1, 21):
        for i in range(21):
            x = i / 20.0
            m0 = sum(math.comb(n, k) * (x ** k) * ((1 - x) ** (n - k)) for k in range(n + 1))
            m1 = sum((k / n) * math.comb(n, k) * (x ** k) * ((1 - x) ** (n - k)) for k in range(n + 1))
            var = sum(((k / n - x) ** 2) * math.comb(n, k) * (x ** k) * ((1 - x) ** (n - k)) for k in range(n + 1))
            max_moment_err = max(max_moment_err, abs(m0 - 1.0), abs(m1 - x), abs(var - x * (1 - x) / n))
    assert max_moment_err < 1e-12

    # 2. Verify Popoviciu's 5/4 bound on f(x) = |x - 0.5| (1-Lipschitz => omega(delta) = delta = 1/sqrt(n))
    #    and g(x) = sqrt(x) (1/2-Holder => omega(delta) = sqrt(delta) = n^(-1/4))
    popoviciu_checks = 0
    for n in [1, 4, 9, 16, 25, 36, 49, 64]:
        delta = 1.0 / math.sqrt(n)
        for i in range(41):
            x = i / 40.0
            err_abs = abs(bernstein_eval(lambda t: abs(t - 0.5), n, x) - abs(x - 0.5))
            assert err_abs <= 1.25 * delta + 1e-12
            err_sqrt = abs(bernstein_eval(math.sqrt, n, x) - math.sqrt(x))
            assert err_sqrt <= 1.25 * math.sqrt(delta) + 1e-12
            popoviciu_checks += 2

    # 3. Verify uniform convergence of B_n(sin(pi * x)) -> sin(pi * x)
    err_n16 = max(abs(bernstein_eval(lambda t: math.sin(math.pi * t), 16, i / 50.0) - math.sin(math.pi * i / 50.0)) for i in range(51))
    err_n64 = max(abs(bernstein_eval(lambda t: math.sin(math.pi * t), 64, i / 50.0) - math.sin(math.pi * i / 50.0)) for i in range(51))
    assert err_n64 < err_n16 and err_n64 < 0.02

    out = {
        "all_checks_pass": True,
        "lean_file": "BernsteinPopoviciu.lean",
        "lean_sha256": lean_sha256,
        "max_moment_err_lt_1e12": max_moment_err < 1e-12,
        "popoviciu_bound_checks": popoviciu_checks,
        "sin_err_n64_lt_0_02": err_n64 < 0.02,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    sys.exit(main())
