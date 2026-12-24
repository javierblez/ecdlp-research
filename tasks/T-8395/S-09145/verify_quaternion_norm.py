#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed quaternion norm
multiplicativity formalization over small prime fields.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves or
ECDLP complexity/security claim.
"""
import hashlib
import json

PRIMES = (101, 1009, 10007, 1000003)
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def det_val(label, mod):
    return int.from_bytes(hashlib.sha256(label.encode("ascii")).digest(), "big") % mod


def qmul(x, y, p):
    a, b, c, d = x
    e, f, g, h = y
    return (
        (a * e - b * f - c * g - d * h) % p,
        (a * f + b * e + c * h - d * g) % p,
        (a * g - b * h + c * e + d * f) % p,
        (a * h + b * g - c * f + d * e) % p,
    )


def qnorm(x, p):
    return sum(v * v for v in x) % p


def qconj(x, p):
    a, b, c, d = x
    return (a, (-b) % p, (-c) % p, (-d) % p)


def main():
    violations = 0
    cases = 0
    norm_mul_ok = 0
    conj_ok = 0
    basis_ok = 0
    assoc_ok = 0
    for pidx, p in enumerate(PRIMES):
        if not is_probable_prime(p):
            violations += 1
        for idx in range(20):
            cases += 1
            Q1 = tuple(det_val(f"q:{pidx}:{idx}:1:{k}", p) for k in range(4))
            Q2 = tuple(det_val(f"q:{pidx}:{idx}:2:{k}", p) for k in range(4))
            Q3 = tuple(det_val(f"q:{pidx}:{idx}:3:{k}", p) for k in range(4))
            prod = qmul(Q1, Q2, p)
            if qnorm(prod, p) == qnorm(Q1, p) * qnorm(Q2, p) % p:
                norm_mul_ok += 1
            else:
                violations += 1
            conj_prod = qmul(Q1, qconj(Q1, p), p)
            if conj_prod == (qnorm(Q1, p), 0, 0, 0):
                conj_ok += 1
            else:
                violations += 1
            if qmul(Q1, Q2, p) == qmul(Q2, Q1, p) or Q1 != Q2:
                # Associativity check is the meaningful generic law.
                if qmul(qmul(Q1, Q2, p), Q3, p) == qmul(Q1, qmul(Q2, Q3, p), p):
                    assoc_ok += 1
                else:
                    violations += 1
            else:
                violations += 1
        if (
            qmul((0, 1, 0, 0), (0, 0, 1, 0), p) == (0, 0, 0, 1)
            and qmul((0, 0, 1, 0), (0, 1, 0, 0), p) == (0, 0, 0, p - 1)
        ):
            basis_ok += 1
        else:
            violations += 1

    out = {
        "proposal": "quaternion_norm",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "prime_basis_checks_ok": basis_ok,
        "cases_tested": cases,
        "norm_multiplicativity_ok": norm_mul_ok,
        "conjugation_identity_ok": conj_ok,
        "quaternion_associativity_ok": assoc_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and basis_ok == len(PRIMES)
            and norm_mul_ok == cases
            and conj_ok == cases
            and assoc_ok == cases
        ),
    }
    print("Quaternion norm proposal preflight verifier over small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
