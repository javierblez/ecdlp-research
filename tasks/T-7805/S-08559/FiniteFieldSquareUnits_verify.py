#!/usr/bin/env python3
"""Pure-stdlib verifier for square units and squaring-kernel cardinality in ZMod p."""
import json


def main():
    violations = 0
    primes_checked = 0
    unit_checks = 0
    square_count_checks = 0
    kernel_checks = 0
    fiber_checks = 0
    for p in [3, 5, 7, 11, 13, 17, 19, 23]:
        primes_checked += 1
        nonzero = list(range(1, p))
        squares = sorted({(x * x) % p for x in nonzero})
        expected = (p - 1) // 2
        square_count_checks += 1
        if len(squares) != expected:
            violations += 1
        if len(squares) != len(nonzero) - expected:
            violations += 1
        kernel = [x for x in nonzero if (x * x) % p == 1]
        kernel_checks += 1
        if sorted(kernel) != [1, p - 1] or len(kernel) != 2:
            violations += 1
        for u in nonzero:
            unit_checks += 1
            is_sq = u in squares
            preimages = [x for x in nonzero if (x * x) % p == u]
            if is_sq:
                fiber_checks += 1
                if len(preimages) != 2:
                    violations += 1
                if (p - 1) % 2 != 0:
                    violations += 1
            else:
                if preimages:
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": primes_checked,
        "unit_checks": unit_checks,
        "square_count_checks": square_count_checks,
        "kernel_checks": kernel_checks,
        "square_fiber_checks": fiber_checks,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
