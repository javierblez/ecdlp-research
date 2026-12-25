#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9115 (ECDLP.R389.H3):
affine Field SSWU identity g(x2)=Z^3*u^6*g(x1), NIST A=-3 closed form,
and RFC 9380 SSWU on NIST P-256 (A=-3, Z=-10) for 200 seeded inputs.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9115
N_INPUTS = 200
P = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
A = (-3) % P
B = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
Z = (-10) % P


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_p256(n):
    n %= P
    if n == 0:
        return 0
    if legendre(n, P) != 1:
        return None
    r = pow(n, (P + 1) // 4, P)  # P = 3 mod 4
    return r if (r * r) % P == n else None


def sgn0(x):
    return (x % P) & 1


def sswu_p256(u):
    u %= P
    t = Z * u * u % P
    D = (t * t + t) % P
    invD = pow(D, -1, P) if D != 0 else 0
    invA = pow(A, -1, P)
    x1 = (-B * invA % P) * (1 + invD) % P
    gx1 = (pow(x1, 3, P) + A * x1 + B) % P
    x2 = t * x1 % P
    gx2 = (pow(x2, 3, P) + A * x2 + B) % P
    y1 = sqrt_mod_p256(gx1)
    if y1 is not None:
        x, y, branch = x1, y1, 1
    else:
        y2 = sqrt_mod_p256(gx2)
        if y2 is None:
            return None, 0, D, t, x1, x2, gx1, gx2
        x, y, branch = x2, y2, 2
    if sgn0(u) != sgn0(y):
        y = (-y) % P
    return (x, y), branch, D, t, x1, x2, gx1, gx2


def main():
    t0 = time.perf_counter()
    violations = 0
    p_is_p256 = (P == (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1)
    p_mod4 = P % 4
    A_ok = (A == P - 3)
    B_nonzero = (B != 0)
    Z_nonsquare = (legendre(Z, P) == -1)
    if not (p_is_p256 and p_mod4 == 3 and A_ok and B_nonzero and Z_nonsquare):
        violations += 1

    rng = random.Random(SEED)
    inputs = [rng.randrange(0, P) for _ in range(N_INPUTS)]
    valid = 0
    branch_x1 = 0
    branch_x2 = 0
    field_identity_checked = 0
    field_identity_ok = 0
    nist_closed_checked = 0
    nist_closed_ok = 0
    distinct_points = set()
    D_zero_count = 0
    for u in inputs:
        Pt, branch, D, t, x1, x2, gx1, gx2 = sswu_p256(u)
        # Closed form on homogeneous G(X1,W) for A=-3.
        X1 = (-B * (D + 1)) % P
        W = (-3 * D) % P
        Gval = (pow(X1, 3, P) + A * X1 * W * W + B * pow(W, 3, P)) % P
        cf = (-B * (B * B * pow(D + 1, 3, P) - 27 * D * D)) % P
        nist_closed_checked += 1
        if Gval == cf:
            nist_closed_ok += 1
        else:
            violations += 1
        if D == 0:
            D_zero_count += 1
        else:
            field_identity_checked += 1
            lhs = gx2
            rhs = pow(Z, 3, P) * pow(u, 6, P) % P * gx1 % P
            if lhs == rhs:
                field_identity_ok += 1
            else:
                violations += 1
        if Pt is None:
            violations += 1
            continue
        x, y = Pt
        if (y * y - (pow(x, 3, P) + A * x + B)) % P == 0 and D != 0:
            # On-curve and field identity was applicable (or branch works).
            valid += 1
            distinct_points.add(Pt)
            if branch == 1:
                branch_x1 += 1
            else:
                branch_x2 += 1
        elif (y * y - (pow(x, 3, P) + A * x + B)) % P == 0:
            valid += 1
            distinct_points.add(Pt)
            if branch == 1:
                branch_x1 += 1
            else:
                branch_x2 += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and valid == N_INPUTS
        and field_identity_ok == field_identity_checked
        and nist_closed_ok == nist_closed_checked
        and p_is_p256 and A_ok and B_nonzero and Z_nonsquare
    )
    out = {
        "task_id": "T-9115",
        "seed": SEED,
        "curve": "NIST P-256",
        "p_is_p256_ok": p_is_p256,
        "p_mod4": p_mod4,
        "A_minus3_ok": A_ok,
        "B_nonzero_ok": B_nonzero,
        "Z_minus10_nonsquare_ok": Z_nonsquare,
        "inputs": N_INPUTS,
        "valid_on_curve": valid,
        "all_200_valid_ok": valid == N_INPUTS,
        "branch_x1": branch_x1,
        "branch_x2": branch_x2,
        "D_zero_count": D_zero_count,
        "field_identity_checked": field_identity_checked,
        "field_identity_ok": field_identity_ok,
        "all_field_identity_ok": field_identity_ok == field_identity_checked,
        "nist_closed_form_checked": nist_closed_checked,
        "nist_closed_form_ok": nist_closed_ok,
        "all_nist_closed_form_ok": nist_closed_ok == nist_closed_checked,
        "distinct_output_points": len(distinct_points),
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9115 in {elapsed:.3f}s; valid={valid}/{N_INPUTS}, "
        f"branch_x1/x2={branch_x1}/{branch_x2}, "
        f"field_identity={field_identity_ok}/{field_identity_checked}, "
        f"closed_form={nist_closed_ok}/{nist_closed_checked}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
