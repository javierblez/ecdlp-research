#!/usr/bin/env python3
"""Verify ECDLP.R1006.H1 polynomial identities numerically over small prime fields.

Checks:
1. Numerator identity: (9*x^4 - 8*x*(x^3+b))^3 == x^3*(x^3-8b)^3 mod p
2. Denominator identity: (4*(x^3+b))^3 == 64*(x^3+b)^3 mod p
3. phi-invariance: N_b(b, (beta*x)^3) == N_b(b, x^3) when beta^3 == 1 mod p
4. Bézout coprimality: (u+b)-u == b and (u+b)-(u-8b) == 9b mod p
5. Quotient doubling: x([2]P)^3 == N_b(b, x^3) / D_b(b, x^3) mod p
"""

from typing import Tuple


def mod(a: int, p: int) -> int:
    return a % p


def N_b(b: int, u: int, p: int) -> int:
    return mod(u * pow(u - 8 * b, 3, p), p)


def D_b(b: int, u: int, p: int) -> int:
    return mod(64 * pow(u + b, 3, p), p)


def check_identities(p: int, b: int) -> Tuple[bool, str]:
    """Check all polynomial identities over F_p for all x in F_p."""
    violations = 0
    total = 0

    for x in range(p):
        x3 = pow(x, 3, p)

        # Identity 1: (9*x^4 - 8*x*(x^3+b))^3 == x^3*(x^3-8b)^3
        lhs1 = mod(pow(mod(9 * pow(x, 4, p) - 8 * x * (x3 + b), p), 3, p), p)
        rhs1 = mod(x3 * pow(x3 - 8 * b, 3, p), p)
        total += 1
        if lhs1 != rhs1:
            violations += 1

        # Identity 2: (4*(x^3+b))^3 == 64*(x^3+b)^3
        lhs2 = mod(pow(4 * (x3 + b), 3, p), p)
        rhs2 = mod(64 * pow(x3 + b, 3, p), p)
        total += 1
        if lhs2 != rhs2:
            violations += 1

        # Identity 3: (u+b)-u == b
        u = x3
        lhs3 = mod((u + b) - u, p)
        rhs3 = mod(b, p)
        total += 1
        if lhs3 != rhs3:
            violations += 1

        # Identity 4: (u+b)-(u-8b) == 9b
        lhs4 = mod((u + b) - (u - 8 * b), p)
        rhs4 = mod(9 * b, p)
        total += 1
        if lhs4 != rhs4:
            violations += 1

    # phi-invariance: find beta with beta^3 == 1 mod p, beta != 1
    betas = [beta for beta in range(2, p) if pow(beta, 3, p) == 1]
    for beta in betas:
        for x in range(p):
            x3 = pow(x, 3, p)
            beta_x3 = pow(beta * x, 3, p)
            total += 1
            if N_b(b, beta_x3, p) != N_b(b, x3, p):
                violations += 1
            total += 1
            if D_b(b, beta_x3, p) != D_b(b, x3, p):
                violations += 1

    # Quotient doubling: x([2]P)^3 == N_b(b, x^3) / D_b(b, x^3)
    for x in range(p):
        x3 = pow(x, 3, p)
        if x3 + b == 0:
            continue
        denom = mod(4 * (x3 + b), p)
        if denom == 0:
            continue
        x_dbl = mod(x * (x3 - 8 * b) * pow(denom, -1, p), p)
        x_dbl_cubed = pow(x_dbl, 3, p)
        num = N_b(b, x3, p)
        den = D_b(b, x3, p)
        if den == 0:
            continue
        quotient = mod(num * pow(den, -1, p), p)
        total += 1
        if x_dbl_cubed != quotient:
            violations += 1

    ok = violations == 0
    return ok, f"checked {total} identities, {violations} violations"


def main() -> None:
    # Test on small primes p = 1 mod 3 with b != 0
    test_cases = [
        (7, 1), (7, 2), (7, 3),
        (13, 1), (13, 2), (13, 5),
        (19, 1), (19, 3), (19, 7),
        (31, 1), (31, 5), (31, 10),
    ]

    all_ok = True
    for p, b in test_cases:
        ok, msg = check_identities(p, b)
        if not ok:
            all_ok = False
        print(f"p={p}, b={b}: {msg}")

    print(json.dumps({"ok": all_ok}))


if __name__ == "__main__":
    import json
    main()
