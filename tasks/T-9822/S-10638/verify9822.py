#!/usr/bin/env python3
"""Independent verifier for T-9822: dual degree-3 Velu isogeny identities.

Exhaustive finite-field check over p in {5,7,11,13,101} (all != 3):
 1. dual soundness: Y^2 = X^3-27b, X!=0  =>  dual_y^2 = dual_x^3 + b
 2. composition: dual_x(psi_x(x)) = x_[3](x) for x!=0, x^3+4b!=0
 3. division form: x_[3](x) = x - 4(x^3+b)(2x^6+40bx^3-16b^2)/(3x(x^3+4b))^2
Pure stdlib, deterministic.
"""
import json


def main():
    counts = {"dual_soundness": 0, "composition": 0, "division": 0}
    violations = 0
    for p in (5, 7, 11, 13, 101):
        inv = lambda a: pow(a % p, -1, p)
        for b in range(p):
            for X in range(1, p):
                rhs = (X**3 - 27 * b) % p
                dx = (X**3 - 108 * b) * inv(9 * X * X) % p
                for Y in range(p):
                    if Y * Y % p != rhs:
                        continue
                    dy = Y * (X**3 + 216 * b) * inv(27 * X**3) % p
                    counts["dual_soundness"] += 1
                    if dy * dy % p != (dx**3 + b) % p:
                        violations += 1
            for x in range(1, p):
                if (x**3 + 4 * b) % p == 0:
                    continue
                psi = (x**3 + 4 * b) * inv(x * x) % p
                x3 = (x**9 - 96 * b * x**6 + 48 * b * b * x**3 + 64 * b**3) \
                    * inv(9 * x * x * (x**3 + 4 * b) ** 2) % p
                counts["composition"] += 1
                if psi % p == 0:
                    # dual_x undefined at psi=0; cannot happen: psi=0 iff x^3=-4b,
                    # excluded above, so flag it if seen.
                    violations += 1
                else:
                    dual = (psi**3 - 108 * b) * inv(9 * psi * psi) % p
                    if dual != x3:
                        violations += 1
                div = (x - 4 * (x**3 + b) * (2 * x**6 + 40 * b * x**3 - 16 * b * b)
                       * inv((3 * x * (x**3 + 4 * b)) ** 2)) % p
                counts["division"] += 1
                if div != x3:
                    violations += 1
    ok = violations == 0 and all(v > 0 for v in counts.values())
    print(json.dumps({"ok": ok, "violations": violations, "counts": counts,
                      "primes": [5, 7, 11, 13, 101]}))


if __name__ == "__main__":
    main()
