#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed rational unit-circle
parametrization formalization over small odd prime fields."""
import hashlib
import json

PRIMES = (101, 1009, 10007, 1000003)


def det(label, mod):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return int.from_bytes(h, "big") % mod


def main():
    violations = 0
    cases = 0
    poly_ok = 0
    circle_ok = 0
    inverse_ok = 0
    for pidx, p in enumerate(PRIMES):
        for idx in range(20):
            t = det(f"circle:{pidx}:{idx}:t", p)
            if (1 + t * t) % p == 0:
                t = (t + 1) % p
            if (1 + t * t) % p == 0:
                violations += 1
                continue
            cases += 1
            poly_lhs = ((1 - t * t) ** 2 + (2 * t) ** 2) % p
            poly_rhs = (1 + t * t) ** 2 % p
            if poly_lhs == poly_rhs:
                poly_ok += 1
            else:
                violations += 1
            den = pow((1 + t * t) % p, -1, p)
            x = ((1 - t * t) * den) % p
            y = (2 * t * den) % p
            if (x * x + y * y) % p == 1:
                circle_ok += 1
            else:
                violations += 1
            if (1 + x) % p == 0:
                # x = -1 occurs only at infinity; skip inverse check case
                continue
            t_rec = (y * pow((1 + x) % p, -1, p)) % p
            den2 = pow((1 + t_rec * t_rec) % p, -1, p)
            x2 = ((1 - t_rec * t_rec) * den2) % p
            y2 = (2 * t_rec * den2) % p
            if x2 == x and y2 == y:
                inverse_ok += 1
            else:
                violations += 1
    out = {
        "proposal": "unit_circle_param",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "cases_tested": cases,
        "circle_polynomial_identity_ok": poly_ok,
        "parametrized_points_on_circle_ok": circle_ok,
        "inverse_roundtrips_ok": inverse_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and poly_ok == cases
            and circle_ok == cases
            and inverse_ok == cases
        ),
    }
    print("Unit-circle rational parametrization proposal preflight verifier.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
