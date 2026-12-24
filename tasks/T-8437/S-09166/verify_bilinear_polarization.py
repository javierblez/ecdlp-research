#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed bilinear-form
polarization identities over small prime fields."""
import hashlib
import json

PRIMES = (101, 1009, 10007, 1000003)


def det(label, mod):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return int.from_bytes(h, "big") % mod


def bilin(p, q, r, u, v, mod):
    return (p * u[0] * v[0] + q * (u[0] * v[1] + u[1] * v[0]) + r * u[1] * v[1]) % mod


def qform(p, q, r, u, mod):
    return bilin(p, q, r, u, u, mod)


def main():
    violations = 0
    cases = 0
    sum_ok = 0
    add_ok = 0
    diff_ok = 0
    for pidx, p in enumerate(PRIMES):
        for idx in range(20):
            cases += 1
            coef = tuple(det(f"bilin:{pidx}:{idx}:c:{j}", p) for j in range(3))
            u = (det(f"bilin:{pidx}:{idx}:u0", p), det(f"bilin:{pidx}:{idx}:u1", p))
            v = (det(f"bilin:{pidx}:{idx}:v0", p), det(f"bilin:{pidx}:{idx}:v1", p))
            up = ((u[0] + v[0]) % p, (u[1] + v[1]) % p)
            um = ((u[0] - v[0]) % p, (u[1] - v[1]) % p)
            if (qform(*coef, up, p) + qform(*coef, um, p)) % p == \
                    (2 * qform(*coef, u, p) + 2 * qform(*coef, v, p)) % p:
                sum_ok += 1
            else:
                violations += 1
            if qform(*coef, up, p) == (qform(*coef, u, p) + qform(*coef, v, p)
                                       + 2 * bilin(*coef, u, v, p)) % p:
                add_ok += 1
            else:
                violations += 1
            if (qform(*coef, up, p) - qform(*coef, um, p)) % p == \
                    (4 * bilin(*coef, u, v, p)) % p:
                diff_ok += 1
            else:
                violations += 1
    out = {
        "proposal": "bilinear_polarization",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "cases_tested": cases,
        "parallelogram_polarization_ok": sum_ok,
        "qform_add_expansion_ok": add_ok,
        "polarization_difference_ok": diff_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and sum_ok == cases
            and add_ok == cases
            and diff_ok == cases
        ),
    }
    print("Bilinear polarization proposal preflight verifier over small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
