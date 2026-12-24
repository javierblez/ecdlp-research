#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed 2x2 Cayley-Hamilton and
adjugate formalization over small prime fields.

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


def mmul(A, B, p):
    return (
        (A[0] * B[0] + A[1] * B[2]) % p,
        (A[0] * B[1] + A[1] * B[3]) % p,
        (A[2] * B[0] + A[3] * B[2]) % p,
        (A[2] * B[1] + A[3] * B[3]) % p,
    )


def madd(A, B, p):
    return tuple((x + y) % p for x, y in zip(A, B))


def mscale(s, A, p):
    return tuple((s * x) % p for x in A)


def main():
    violations = 0
    cases = 0
    ch_ok = 0
    det_mul_ok = 0
    trace_add_ok = 0
    adj_ok = 0
    for pidx, p in enumerate(PRIMES):
        if not is_probable_prime(p):
            violations += 1
        for idx in range(20):
            cases += 1
            A = tuple(det_val(f"ch:{pidx}:{idx}:A:{k}", p) for k in range(4))
            B = tuple(det_val(f"ch:{pidx}:{idx}:B:{k}", p) for k in range(4))
            trA = (A[0] + A[3]) % p
            detA = (A[0] * A[3] - A[1] * A[2]) % p
            detB = (B[0] * B[3] - B[1] * B[2]) % p
            A2 = mmul(A, A, p)
            trA_A = mscale(trA, A, p)
            I = (1, 0, 0, 1)
            detA_I = mscale(detA, I, p)
            ch_lhs = tuple((A2[k] - trA_A[k] + detA_I[k]) % p for k in range(4))
            if ch_lhs == (0, 0, 0, 0):
                ch_ok += 1
            else:
                violations += 1
            AB = mmul(A, B, p)
            detAB = (AB[0] * AB[3] - AB[1] * AB[2]) % p
            if detAB == detA * detB % p:
                det_mul_ok += 1
            else:
                violations += 1
            trAB = (madd(A, B, p)[0] + madd(A, B, p)[3]) % p
            if trAB == (trA + B[0] + B[3]) % p:
                trace_add_ok += 1
            else:
                violations += 1
            adj = (A[3], (-A[1]) % p, (-A[2]) % p, A[0])
            prod = mmul(A, adj, p)
            if prod == detA_I:
                adj_ok += 1
            else:
                violations += 1

    out = {
        "proposal": "cayley_hamilton_2x2",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "cases_tested": cases,
        "cayley_hamilton_ok": ch_ok,
        "det_multiplicativity_ok": det_mul_ok,
        "trace_additivity_ok": trace_add_ok,
        "adjugate_identity_ok": adj_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and ch_ok == cases
            and det_mul_ok == cases
            and trace_add_ok == cases
            and adj_ok == cases
        ),
    }
    print("2x2 Cayley-Hamilton/adjugate proposal preflight verifier over small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
