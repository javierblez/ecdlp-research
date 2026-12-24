#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the Legendre symbol of -1 in ZMod p."""
import json


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    primes = [p for p in range(2, 48) if is_prime(p)]
    violations = 0
    element_checks = 0
    square_checks = 0
    symbol_checks = 0
    three_mod_four_checks = 0
    one_mod_four_checks = 0
    for p in primes:
        minus_one = (-1) % p
        is_square = any((y * y) % p == minus_one for y in range(p))
        element_checks += 1
        if is_square != (p % 4 != 3):
            violations += 1
        square_checks += 1
        # legendre symbol computed via Euler criterion (works for p=2 too: (-1)^1=1)
        if p == 2:
            symbol = 1
        else:
            symbol = pow(minus_one, (p - 1) // 2, p)
            symbol = -1 if symbol == p - 1 else (1 if symbol == 1 else 0)
        symbol_checks += 1
        if (symbol == -1) != (p % 4 == 3):
            violations += 1
        if (symbol == 1) != (p % 4 != 3):
            violations += 1
        if p % 4 == 3:
            three_mod_four_checks += 1
            if symbol != -1:
                violations += 1
        elif p % 4 == 1:
            one_mod_four_checks += 1
            if symbol != 1:
                violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "element_checks": element_checks,
        "square_iff_checks": square_checks,
        "legendre_symbol_checks": symbol_checks,
        "three_mod_four_checks": three_mod_four_checks,
        "one_mod_four_checks": one_mod_four_checks,
        "named_curve_parameters_used": False,
    }
    print("Minus-one Legendre/square verifier: synthetic prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
