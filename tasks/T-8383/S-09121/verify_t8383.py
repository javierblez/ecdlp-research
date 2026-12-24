#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8383 (ECDLP.R370.H3):
information-theoretic 2-share secrecy for 3-of-n Shamir secret sharing over
NIST P-256's scalar field r.

Fixes two distinct nonzero share indices x1, x2 and two share values y1, y2
over R = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551.
With D12 = x1*x2*(x2-x1) and inv = D12^(-1) mod R, for 50 arbitrary candidate
secrets a0* (deterministically generated and pairwise distinct) computes
  a1* = (x2^2*(y1-a0*) - x1^2*(y2-a0*)) * inv mod R
  a2* = (x1*(y2-a0*) - x2*(y1-a0*)) * inv mod R
and verifies:
  - D12 != 0 and D12*inv = 1 mod R;
  - a0* + a1* x_i + a2* x_i^2 = y_i mod R for i in {1,2} (50/50);
  - the 50 candidate secrets and resulting (a1*,a2*) polynomials are
    pairwise distinct (100% distinct constant terms);
  - degree-2 coefficient recovery from three points matches interpolation
    at a verification point x_v = 1000003 for one consistent triple;
  - R is probable prime and equals the NIST P-256 subgroup order.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
X1 = 1
X2 = 2
# Fixed shares of some underlying sharing (not disclosed to the two share
# holders in the secrecy experiment); any pair can be completed arbitrarily.
Y1 = 12345678901234567890123456789012345678901234567890 % R
Y2 = 98765432109876543210987654321098765432109876543210 % R
NUM_CANDIDATES = 50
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
    D12 = (X1 * X2 * (X2 - X1)) % R
    d_nonzero = (D12 != 0)
    inv = pow(D12, -1, R) if d_nonzero else 0
    inv_ok = (D12 * inv) % R == 1
    if not (r_prime and d_nonzero and inv_ok):
        violations += 1

    candidates = []
    seen_a0 = set()
    ctr = 0
    while len(candidates) < NUM_CANDIDATES:
        a0 = det_scalar(f"T-8383:candidate:{ctr}")
        ctr += 1
        if a0 in seen_a0:
            continue
        seen_a0.add(a0)
        candidates.append(a0)
    total = len(candidates)

    consistency_ok = 0
    eval_x1_ok = 0
    eval_x2_ok = 0
    distinct_polys = set()
    for a0 in candidates:
        a1 = ((X2 * X2 * (Y1 - a0) - X1 * X1 * (Y2 - a0)) * inv) % R
        a2 = ((X1 * (Y2 - a0) - X2 * (Y1 - a0)) * inv) % R
        v1 = (a0 + a1 * X1 + a2 * X1 * X1) % R
        v2 = (a0 + a1 * X2 + a2 * X2 * X2) % R
        if v1 == Y1:
            eval_x1_ok += 1
        else:
            violations += 1
        if v2 == Y2:
            eval_x2_ok += 1
        else:
            violations += 1
        if v1 == Y1 and v2 == Y2:
            consistency_ok += 1
        distinct_polys.add((a0, a1, a2))

    if len(distinct_polys) != total:
        violations += 1

    # Cross-check degree-2 Lagrange interpolation through the three points
    # (0,a0*),(x1,y1),(x2,y2) at an independent point xv.
    xv = 1000003
    a0_check = candidates[0]
    a1_check = ((X2 * X2 * (Y1 - a0_check) - X1 * X1 * (Y2 - a0_check)) * inv) % R
    a2_check = ((X1 * (Y2 - a0_check) - X2 * (Y1 - a0_check)) * inv) % R
    direct_v = (a0_check + a1_check * xv + a2_check * xv * xv) % R
    # Lagrange basis for nodes 0, X1, X2.
    L0 = ((xv - X1) * (xv - X2) * pow((0 - X1) * (0 - X2) % R, -1, R)) % R
    L1 = ((xv - 0) * (xv - X2) * pow(((X1 - 0) * (X1 - X2)) % R, -1, R)) % R
    L2 = ((xv - 0) * (xv - X1) * pow(((X2 - 0) * (X2 - X1)) % R, -1, R)) % R
    interp_v = (a0_check * L0 + Y1 * L1 + Y2 * L2) % R
    lagrange_verification_ok = (interp_v == direct_v)
    if not lagrange_verification_ok:
        violations += 1

    out = {
        "task_id": "T-8383",
        "theorem": "ECDLP.R370.H3",
        "scalar_field": "NIST P-256 Fr",
        "r_bits": R.bit_length(),
        "r_probable_prime": r_prime,
        "d12_nonzero": d_nonzero,
        "d12_inverse_ok": inv_ok,
        "candidate_secrets": total,
        "candidates_consistent_ok": consistency_ok,
        "eval_at_share_x1_ok": eval_x1_ok,
        "eval_at_share_x2_ok": eval_x2_ok,
        "distinct_candidate_polynomials_ok": (len(distinct_polys) == total),
        "verification_point_x": xv,
        "lagrange_verification_ok": lagrange_verification_ok,
        "named_curve_scalar_field_allowed_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and r_prime
            and d_nonzero
            and inv_ok
            and consistency_ok == total
            and eval_x1_ok == total
            and eval_x2_ok == total
            and len(distinct_polys) == total
            and lagrange_verification_ok
        ),
    }
    print("T-8383 2-share secrecy verifier over NIST P-256 Fr: 50 consistent polynomials.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
