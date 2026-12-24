#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed 3D cross-product
formalization: anticommutativity, Lagrange identity, vector triple product,
and scalar triple product cyclic invariance over small prime fields."""
import hashlib
import json

PRIMES = (101, 1009, 10007, 1000003)


def det(label, mod):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return int.from_bytes(h, "big") % mod


def dot(u, v, p):
    return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % p


def cross(u, v, p):
    return (
        (u[1] * v[2] - u[2] * v[1]) % p,
        (u[2] * v[0] - u[0] * v[2]) % p,
        (u[0] * v[1] - u[1] * v[0]) % p,
    )


def scale(s, u, p):
    return tuple((s * x) % p for x in u)


def sub(u, v, p):
    return tuple((x - y) % p for x, y in zip(u, v))


def main():
    violations = 0
    cases = 0
    anti_ok = 0
    lagrange_ok = 0
    triple_ok = 0
    scalar_cyclic_ok = 0
    for pidx, p in enumerate(PRIMES):
        for idx in range(20):
            cases += 1
            u = tuple(det(f"vec3:{pidx}:{idx}:u:{j}", p) for j in range(3))
            v = tuple(det(f"vec3:{pidx}:{idx}:v:{j}", p) for j in range(3))
            w = tuple(det(f"vec3:{pidx}:{idx}:w:{j}", p) for j in range(3))
            if cross(u, v, p) == scale(p - 1, cross(v, u, p), p):
                anti_ok += 1
            else:
                violations += 1
            lag_lhs = (dot(cross(u, v, p), cross(u, v, p), p) +
                       dot(u, v, p) ** 2) % p
            lag_rhs = (dot(u, u, p) * dot(v, v, p)) % p
            if lag_lhs == lag_rhs:
                lagrange_ok += 1
            else:
                violations += 1
            expect = sub(scale(dot(u, w, p), v, p),
                         scale(dot(u, v, p), w, p), p)
            if cross(u, cross(v, w, p), p) == expect:
                triple_ok += 1
            else:
                violations += 1
            if dot(u, cross(v, w, p), p) == dot(v, cross(w, u, p), p):
                scalar_cyclic_ok += 1
            else:
                violations += 1
    out = {
        "proposal": "vec3_cross",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "cases_tested": cases,
        "anticommutativity_ok": anti_ok,
        "lagrange_identity_ok": lagrange_ok,
        "vector_triple_product_ok": triple_ok,
        "scalar_triple_cyclic_ok": scalar_cyclic_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and anti_ok == cases
            and lagrange_ok == cases
            and triple_ok == cases
            and scalar_cyclic_ok == cases
        ),
    }
    print("3D cross-product proposal preflight verifier over small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
