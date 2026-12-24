#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed cubic factorization/Vieta/
Newton power-sum formalization over small prime fields."""
import hashlib
import json

PRIMES = (101, 1009, 10007, 1000003)


def det(label, mod):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return int.from_bytes(h, "big") % mod


def main():
    violations = 0
    cases = 0
    factor_ok = 0
    powers_ok = 0
    synthetic_ok = 0
    root_factor_ok = 0
    for pidx, p in enumerate(PRIMES):
        for idx in range(20):
            cases += 1
            r1 = det(f"cubic:{pidx}:{idx}:r1", p)
            r2 = det(f"cubic:{pidx}:{idx}:r2", p)
            r3 = det(f"cubic:{pidx}:{idx}:r3", p)
            X = det(f"cubic:{pidx}:{idx}:X", p)
            lhs = ((X - r1) * (X - r2) * (X - r3)) % p
            rhs = (pow(X, 3, p)
                   - (r1 + r2 + r3) * X * X
                   + (r1 * r2 + r1 * r3 + r2 * r3) * X
                   - r1 * r2 * r3) % p
            if lhs == rhs:
                factor_ok += 1
            else:
                violations += 1
            e1 = (r1 + r2 + r3) % p
            e2 = (r1 * r2 + r1 * r3 + r2 * r3) % p
            e3 = (r1 * r2 * r3) % p
            p2 = (r1 * r1 + r2 * r2 + r3 * r3) % p
            p3 = (pow(r1, 3, p) + pow(r2, 3, p) + pow(r3, 3, p)) % p
            if p2 == (e1 * e1 - 2 * e2) % p and p3 == (e1 ** 3 - 3 * e1 * e2 + 3 * e3) % p:
                powers_ok += 1
            else:
                violations += 1
            a = det(f"cubic:{pidx}:{idx}:a", p)
            b = det(f"cubic:{pidx}:{idx}:b", p)
            c = det(f"cubic:{pidx}:{idx}:c", p)
            r = r1
            poly = (pow(X, 3, p) + a * X * X + b * X + c) % p
            q = (X * X + (a + r) * X + (b + a * r + r * r)) % p
            rem = (pow(r, 3, p) + a * r * r + b * r + c) % p
            if poly == ((X - r) * q + rem) % p:
                synthetic_ok += 1
            else:
                violations += 1
            # choose root case by constructing c to make r a root
            c_root = (-(pow(r, 3, p) + a * r * r + b * r)) % p
            if ((pow(X, 3, p) + a * X * X + b * X + c_root)
                    - (X - r) * q) % p == 0:
                root_factor_ok += 1
            else:
                violations += 1
    out = {
        "proposal": "cubic_vieta",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "cases_tested": cases,
        "factor_expansion_vieta_ok": factor_ok,
        "newton_power_sums_ok": powers_ok,
        "synthetic_division_ok": synthetic_ok,
        "cubic_root_factor_ok": root_factor_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and factor_ok == cases
            and powers_ok == cases
            and synthetic_ok == cases
            and root_factor_ok == cases
        ),
    }
    print("Cubic Vieta/Newton proposal preflight verifier over small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
