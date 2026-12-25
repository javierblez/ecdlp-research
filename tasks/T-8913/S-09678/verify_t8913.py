#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8913:
Strauss-Shamir joint 2-scalar multiplication k1*P + k2*Q speedup on
secp256k1 using Jacobian dbl-2009-l and madd-2007-bl.

Compares:
  (a) two separate binary double-and-add calls k1*P and k2*Q followed by
      one Jacobian addition;
  (b) Strauss-Shamir simultaneous double-and-add starting from the
      precomputed P + Q and sharing all 255 doublings, with digit adds
      from {P, Q, P+Q}.
Across 200 seeded random 256-bit scalar pairs (k1,k2) in [2^255, n-1]:
  - counts exact doublings and additions for both methods;
  - verifies 100% exact affine coordinate equality of both Jacobian
    methods and an independent affine scalar-multiplication reference
    k1*P + k2*Q;
  - times the two Jacobian methods and reports wall-clock speedup,
    mean operation counts, total-op percentage reduction, and verdict.

The exact-compared ECDLP_RESULT_JSON is flat and timing-free (wall-clock
speedup is printed to stderr and recorded in the report only).
Finite benchmark only; no ECDLP complexity or cryptographic security
claim.
"""
import json
import random
import sys
import time

P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
SEED = 8913
TRIALS = 200
Q_SCALAR = 0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul_unreduced(k, Pt):
    if Pt is None or k == 0:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % P)
        k = -k
    res = None
    cur = Pt
    n = k
    while n > 0:
        if n & 1:
            res = aff_add(res, cur)
        cur = aff_add(cur, cur)
        n >>= 1
    return res


def jac_dbl(X, Y, Z):
    A = X * X % P
    B = Y * Y % P
    C = B * B % P
    D = 2 * ((X + B) * (X + B) - A - C) % P
    E = 3 * A % P
    F = E * E % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = 2 * Y * Z % P
    return (X3, Y3, Z3)


def jac_madd(X1, Y1, Z1, x2, y2):
    Z1Z1 = Z1 * Z1 % P
    U2 = x2 * Z1Z1 % P
    S2 = y2 * Z1 % P * Z1Z1 % P
    H = (U2 - X1) % P
    HH = H * H % P
    I = 4 * HH % P
    J = H * I % P
    r = 2 * (S2 - Y1) % P
    V = X1 * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P
    Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % P
    return (X3, Y3, Z3)


def jac_add_general(A, B):
    X1, Y1, Z1 = A
    X2, Y2, Z2 = B
    if Z1 % P == 0:
        return B
    if Z2 % P == 0:
        return A
    Z1Z1 = Z1 * Z1 % P
    Z2Z2 = Z2 * Z2 % P
    U1 = X1 * Z2Z2 % P
    U2 = X2 * Z1Z1 % P
    S1 = Y1 * Z2 % P * Z2Z2 % P
    S2 = Y2 * Z1 % P * Z1Z1 % P
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    if H == 0:
        if R == 0:
            return jac_dbl(X1, Y1, Z1)
        return (0, 1, 0)
    HH = H * H % P
    HHH = H * HH % P
    V = U1 * HH % P
    X3 = (R * R - HHH - 2 * V) % P
    Y3 = (R * (V - X3) - S1 * HHH) % P
    Z3 = H * Z1 % P * Z2 % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z % P == 0:
        return None
    zi = pow(Z, -1, P)
    z2 = zi * zi % P
    z3 = z2 * zi % P
    return (X * z2 % P, Y * z3 % P)


def binary_mul_jac(k, base):
    """Left-to-right binary double-and-add using dbl-2009-l/madd-2007-bl.
    Assumes k > 0; returns ((X,Y,Z), doublings, additions)."""
    bx, by = base
    X, Y, Z = bx, by, 1
    dbls = 0
    adds = 0
    for i in range(k.bit_length() - 2, -1, -1):
        X, Y, Z = jac_dbl(X, Y, Z)
        dbls += 1
        if (k >> i) & 1:
            X, Y, Z = jac_madd(X, Y, Z, bx, by)
            adds += 1
    return (X, Y, Z), dbls, adds


def independent_joint(k1, k2, P1, Q1):
    J1, d1, a1 = binary_mul_jac(k1, P1)
    J2, d2, a2 = binary_mul_jac(k2, Q1)
    J = jac_add_general(J1, J2)
    return J, d1 + d2, a1 + a2 + 1


def strauss_joint(k1, k2, P1, Q1, PQ1):
    # Both k1,k2 are 256-bit (leading bit 1), start at P+Q to share 255
    # doublings; add P, Q, or P+Q according to the current bit pair.
    X, Y, Z = PQ1[0], PQ1[1], 1
    dbls = 0
    adds = 0
    for i in range(max(k1.bit_length(), k2.bit_length()) - 2, -1, -1):
        X, Y, Z = jac_dbl(X, Y, Z)
        dbls += 1
        b1 = (k1 >> i) & 1
        b2 = (k2 >> i) & 1
        if b1 and b2:
            X, Y, Z = jac_madd(X, Y, Z, PQ1[0], PQ1[1])
            adds += 1
        elif b1:
            X, Y, Z = jac_madd(X, Y, Z, P1[0], P1[1])
            adds += 1
        elif b2:
            X, Y, Z = jac_madd(X, Y, Z, Q1[0], Q1[1])
            adds += 1
    return (X, Y, Z), dbls, adds


def main():
    t0 = time.perf_counter()
    violations = 0
    p_ok = (P == (1 << 256) - (1 << 32) - 977)
    g_ok = (GY * GY - (GX * GX % P * GX + 7)) % P == 0
    Qpt = aff_mul_unreduced(Q_SCALAR, G)
    if not (p_ok and g_ok and Qpt is not None):
        violations += 1

    rng = random.Random(SEED)
    pairs = []
    for _ in range(TRIALS):
        k1 = rng.randrange(1 << 255, N)
        k2 = rng.randrange(1 << 255, N)
        pairs.append((k1, k2))

    # Precompute P + Q once (fixed base points reused across 200 trials).
    PQ = aff_add(G, Qpt)
    if PQ is None:
        violations += 1

    # Warmup.
    independent_joint(pairs[0][0], pairs[0][1], G, Qpt)
    strauss_joint(pairs[0][0], pairs[0][1], G, Qpt, PQ)

    # Timed independent path.
    ind_t0 = time.perf_counter()
    ind_results = []
    ind_dbl = ind_add = 0
    for k1, k2 in pairs:
        J, d, a = independent_joint(k1, k2, G, Qpt)
        ind_results.append(J)
        ind_dbl += d
        ind_add += a
    ind_dt = time.perf_counter() - ind_t0

    # Timed Strauss-Shamir path.
    st_t0 = time.perf_counter()
    st_results = []
    st_dbl = st_add = 0
    for k1, k2 in pairs:
        J, d, a = strauss_joint(k1, k2, G, Qpt, PQ)
        st_results.append(J)
        st_dbl += d
        st_add += a
    st_dt = time.perf_counter() - st_t0

    # Exact affine equality: both methods and independent affine reference.
    exact_ind_st = 0
    exact_vs_ref = 0
    ref_checks = 0
    for idx, (k1, k2) in enumerate(pairs):
        Jind = ind_results[idx]
        Jst = st_results[idx]
        Aind = jac_to_aff(Jind)
        Ast = jac_to_aff(Jst)
        if Aind == Ast and Aind is not None:
            exact_ind_st += 1
        else:
            violations += 1
        # Verify against affine reference on every pair (unreduced).
        ref = aff_add(aff_mul_unreduced(k1, G),
                      aff_mul_unreduced(k2, Qpt))
        ref_checks += 1
        if Aind == ref and Ast == ref:
            exact_vs_ref += 1
        else:
            violations += 1

    mean_ind_dbl = ind_dbl / TRIALS
    mean_ind_add = ind_add / TRIALS
    mean_ind_ops = mean_ind_dbl + mean_ind_add
    mean_st_dbl = st_dbl / TRIALS
    mean_st_add = st_add / TRIALS
    mean_st_ops = mean_st_dbl + mean_st_add + 1  # include 1 precomp add
    op_reduction_pct = (mean_ind_ops - mean_st_ops) / mean_ind_ops * 100.0
    wall_speedup = ind_dt / st_dt if st_dt > 0 else 0.0
    exact_100_ok = (exact_ind_st == TRIALS and exact_vs_ref == TRIALS)
    op_reduction_ok = (op_reduction_pct >= 35.0)
    speedup_ok = (wall_speedup >= 1.50)
    supported = (
        violations == 0 and p_ok and g_ok
        and exact_100_ok and op_reduction_ok and speedup_ok
    )

    print(
        "| method | mean doublings | mean additions | mean total ops | "
        "op reduction vs independent | wall time (s) | wall speedup |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| independent binary | {mean_ind_dbl:.2f} | {mean_ind_add:.2f} | "
        f"{mean_ind_ops:.2f} | - | {ind_dt:.4f} | 1.0000x |",
        file=sys.stderr,
    )
    print(
        f"| Strauss-Shamir | {mean_st_dbl:.2f} | {mean_st_add:.2f} | "
        f"{mean_st_ops:.2f} | {op_reduction_pct:.2f}% | {st_dt:.4f} | "
        f"{wall_speedup:.4f}x |", file=sys.stderr,
    )
    print(
        f"wall time: independent={ind_dt:.4f}s, Strauss-Shamir={st_dt:.4f}s, "
        f"speedup={wall_speedup:.4f}x; exact affine equality "
        f"{exact_ind_st}/{TRIALS} (vs affine ref {exact_vs_ref}/{ref_checks})",
        file=sys.stderr,
    )

    out = {
        "task": "T-8913",
        "seed": SEED,
        "trials": TRIALS,
        "p_formula_ok": p_ok,
        "g_on_curve_ok": g_ok,
        "scalar_bits_min": min(min(k1.bit_length(), k2.bit_length())
                               for k1, k2 in pairs),
        "scalar_bits_max": max(max(k1.bit_length(), k2.bit_length())
                               for k1, k2 in pairs),
        "independent_mean_doublings": round(mean_ind_dbl, 4),
        "independent_mean_additions": round(mean_ind_add, 4),
        "independent_mean_total_ops": round(mean_ind_ops, 4),
        "strauss_mean_doublings": round(mean_st_dbl, 4),
        "strauss_mean_additions": round(mean_st_add, 4),
        "strauss_mean_total_ops": round(mean_st_ops, 4),
        "op_reduction_pct": round(op_reduction_pct, 4),
        "op_reduction_ge_35pct_ok": op_reduction_ok,
        "wall_speedup_ge_1p50_ok": speedup_ok,
        "exact_affine_equality_count": exact_ind_st,
        "exact_affine_vs_reference_count": exact_vs_ref,
        "exact_100pct_ok": exact_100_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8913 verification in {elapsed:.3f}s; "
        f"exact={exact_ind_st}/{TRIALS}, op reduction={op_reduction_pct:.2f}%, "
        f"wall speedup={wall_speedup:.4f}x, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
