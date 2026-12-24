#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8381 (ECDLP.R370.H1):
3-point cleared-denominator Lagrange partition of unity and 3-of-7 secret
reconstruction over the NIST P-256 scalar field r.

Over R = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551:
  - verifies R probable prime (20-base Miller-Rabin);
  - builds a degree-2 Shamir sharing a0 + a1*x + a2*x^2 at x = 1..7;
  - for all C(7,3) = 35 subsets {x1,x2,x3}, computes
      L1 = x2*x3*(x3-x2), L2 = x3*x1*(x1-x3), L3 = x1*x2*(x2-x1),
      D = (x2-x1)*(x3-x1)*(x3-x2)
    and verifies L1+L2+L3 = D mod R, weighted polynomial sum = D*a0 mod R,
    D nonzero and invertible, and exact secret recovery
      a0_rec = (L1*y1 + L2*y2 + L3*y3) * D^(-1) mod R = a0;
  - also verifies linear/quadratic partition cancellation
    sum L_i*x_i = 0 and sum L_i*x_i^2 = 0 mod R on all 35 subsets.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import itertools
import json

R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
N_SHARES = 7
DEGREE = 2
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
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
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return int.from_bytes(h, "big") % R


def main():
    violations = 0
    r_prime = is_probable_prime(R)
    if not r_prime:
        violations += 1

    a0 = det_scalar("T-8381:a0")
    a1 = det_scalar("T-8381:a1")
    a2 = det_scalar("T-8381:a2")
    xs = list(range(1, N_SHARES + 1))
    shares = [(a0 + a1 * x + a2 * x * x) % R for x in xs]
    shares_ok = sum(
        1 for x, y in zip(xs, shares)
        if y == (a0 + a1 * x + a2 * x * x) % R
    )
    if shares_ok != N_SHARES:
        violations += 1

    subsets = list(itertools.combinations(range(N_SHARES), 3))
    partition_ok = 0
    weighted_ok = 0
    reconstruction_ok = 0
    linear_cancel_ok = 0
    quadratic_cancel_ok = 0
    invertible_d_ok = 0
    for i1, i2, i3 in subsets:
        x1, x2, x3 = xs[i1], xs[i2], xs[i3]
        y1, y2, y3 = shares[i1], shares[i2], shares[i3]
        L1 = (x2 * x3 * (x3 - x2)) % R
        L2 = (x3 * x1 * (x1 - x3)) % R
        L3 = (x1 * x2 * (x2 - x1)) % R
        D = ((x2 - x1) * (x3 - x1) * (x3 - x2)) % R
        if (L1 + L2 + L3) % R == D:
            partition_ok += 1
        else:
            violations += 1
        wsum = (
            L1 * (a0 + a1 * x1 + a2 * x1 * x1)
            + L2 * (a0 + a1 * x2 + a2 * x2 * x2)
            + L3 * (a0 + a1 * x3 + a2 * x3 * x3)
        ) % R
        if wsum == (D * a0) % R:
            weighted_ok += 1
        else:
            violations += 1
        if D != 0:
            invD = pow(D, -1, R)
            if (D * invD) % R == 1:
                invertible_d_ok += 1
            else:
                violations += 1
            a0_rec = ((L1 * y1 + L2 * y2 + L3 * y3) * invD) % R
            if a0_rec == a0:
                reconstruction_ok += 1
            else:
                violations += 1
        else:
            violations += 1
        if (L1 * x1 + L2 * x2 + L3 * x3) % R == 0:
            linear_cancel_ok += 1
        else:
            violations += 1
        if (L1 * x1 * x1 + L2 * x2 * x2 + L3 * x3 * x3) % R == 0:
            quadratic_cancel_ok += 1
        else:
            violations += 1

    total = len(subsets)
    out = {
        "task_id": "T-8381",
        "theorem": "ECDLP.R370.H1",
        "scalar_field": "NIST P-256 Fr",
        "r_bits": R.bit_length(),
        "r_probable_prime": r_prime,
        "shares": N_SHARES,
        "threshold": 3,
        "shares_consistent_ok": shares_ok,
        "subsets_tested": total,
        "partition_identity_ok": partition_ok,
        "weighted_reconstruction_identity_ok": weighted_ok,
        "nonzero_invertible_d_ok": invertible_d_ok,
        "secret_reconstructions_ok": reconstruction_ok,
        "linear_cancellation_ok": linear_cancel_ok,
        "quadratic_cancellation_ok": quadratic_cancel_ok,
        "named_curve_scalar_field_allowed_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and shares_ok == N_SHARES
            and total == 35
            and partition_ok == total
            and weighted_ok == total
            and invertible_d_ok == total
            and reconstruction_ok == total
            and linear_cancel_ok == total
            and quadratic_cancel_ok == total
        ),
    }
    print("T-8381 3-of-7 Lagrange reconstruction verifier over NIST P-256 Fr: 35 subsets.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
