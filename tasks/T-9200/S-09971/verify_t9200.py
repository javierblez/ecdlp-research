#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9200 (ECDLP.R396.H2):
projective Hessian Sylvester-Smart addition, curve preservation,
commutativity, associativity, and scalar-multiplication consistency.

Curve H5 over F_1000003: X^3 + Y^3 + Z^3 = 15 X Y Z (d=5).
Uses independent projective chord/tangent Hessian group law (identity
O=(1:-1:0), inverse swap X,Y) and also checks the Sylvester-Smart
formula directly for curve preservation and generic agreement.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9200
P = 1000003
D = 5
N_SYL = 80
N_COMM = 100
N_ASSOC = 80
N_SCALAR_PAIRS = 40
N_SAMPLE_POINTS = 30


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_p3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    r = pow(a, (p + 1) // 4, p)
    return r if (r * r) % p == a else None


def normH(Pt, p):
    if Pt is None:
        return None
    X, Y, Z = (Pt[0] % p, Pt[1] % p, Pt[2] % p)
    if X == 0 and Y == 0 and Z == 0:
        return None
    for c in (X, Y, Z):
        if c != 0:
            iv = pow(c, -1, p)
            return ((X * iv) % p, (Y * iv) % p, (Z * iv) % p)
    return None


def on_H(Pt, p, d=D):
    if Pt is None:
        return False
    X, Y, Z = Pt
    return (pow(X, 3, p) + pow(Y, 3, p) + pow(Z, 3, p) -
            3 * d * X * Y * Z) % p == 0


def sylv(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    return normH((
        (Y1 * Y1 * X2 * Z2 - Y2 * Y2 * X1 * Z1) % p,
        (X1 * X1 * Y2 * Z2 - X2 * X2 * Y1 * Z1) % p,
        (Z1 * Z1 * X2 * Y2 - Z2 * Z2 * X1 * Y1) % p,
    ), p)


def make_hessian_ops(p, d):
    O = (1 % p, (p - 1) % p, 0)

    def negH(Pt):
        Pt = normH(Pt, p)
        if Pt is None:
            return O
        return normH((Pt[1], Pt[0], Pt[2]), p)

    def addH(P, Q):
        P = normH(P, p)
        Q = normH(Q, p)
        if P is None:
            return Q if Q is not None else O
        if Q is None:
            return P
        if P == O:
            return Q
        if Q == O:
            return P
        if P == negH(Q):
            return O
        if P == Q:
            X, Y, Z = P
            a = (X * X - d * Y * Z) % p
            b = (Y * Y - d * X * Z) % p
            c = (Z * Z - d * X * Y) % p
            if a != 0 or b != 0:
                Dir = ((-b) % p, a % p, 0)
            elif a != 0 or c != 0:
                Dir = ((-c) % p, 0, a % p)
            else:
                Dir = (0, (-c) % p, b % p)
            Dir = normH(Dir, p)
            Dx, Dy, Dz = Dir
            FD = (pow(Dx, 3, p) + pow(Dy, 3, p) + pow(Dz, 3, p) -
                  3 * d * Dx * Dy * Dz) % p
            M = (3 * (X * Dx * Dx + Y * Dy * Dy + Z * Dz * Dz -
                      d * (Dx * Dy * Z + Dx * Y * Dz + X * Dy * Dz))) % p
            if FD != 0:
                R = normH(((FD * X - M * Dx) % p,
                           (FD * Y - M * Dy) % p,
                           (FD * Z - M * Dz) % p), p)
            else:
                R = Dir
            return negH(R)
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        C1 = (X1 * X1 * X2 + Y1 * Y1 * Y2 + Z1 * Z1 * Z2 -
              d * (X1 * Y1 * Z2 + X1 * Y2 * Z1 + X2 * Y1 * Z1)) % p
        C2 = (X1 * X2 * X2 + Y1 * Y2 * Y2 + Z1 * Z2 * Z2 -
              d * (X2 * Y2 * Z1 + X2 * Y1 * Z2 + X1 * Y2 * Z2)) % p
        R = normH(((C2 * X1 - C1 * X2) % p,
                   (C2 * Y1 - C1 * Y2) % p,
                   (C2 * Z1 - C1 * Z2) % p), p)
        if R is None:
            return O
        return negH(R)

    def mulH(k, Pt):
        if k < 0:
            Pt = negH(Pt)
            k = -k
        R = O
        Q = Pt
        while k > 0:
            if k & 1:
                R = addH(R, Q)
            Q = addH(Q, Q)
            k >>= 1
        return R

    return O, negH, addH, mulH


def main():
    t0 = time.perf_counter()
    p = P
    d = D
    O, negH, addH, mulH = make_hessian_ops(p, d)
    violations = 0
    prime_ok = is_prime_trial(p)
    smooth_ok = ((pow(d, 3, p) - 1) % p != 0 and p % 3 != 0)
    identity_on_curve = on_H(O, p, d)
    if not (prime_ok and smooth_ok and identity_on_curve):
        violations += 1

    # Short Weierstrass model constants (used only to sample H5 points
    # through the birational inverse, independent of the Hessian group law).
    A = (-27 * d * (d ** 3 + 8)) % p
    B = (54 * (d ** 6 - 20 * d ** 3 - 8)) % p
    inv2 = pow(2, -1, p)
    inv36 = pow(36 * (d ** 3 - 1) % p, -1, p)

    def inverse_map(Xs, Ys):
        den = (Xs + 9 * d * d) % p
        if den == 0:
            return None
        t = 12 * (d ** 3 - 1) % p * pow(den, -1, p) % p
        xmy = Ys * t % p * inv36 % p
        x = ((t - d + xmy) % p) * inv2 % p
        y = ((t - d - xmy) % p) * inv2 % p
        return normH((x, y, 1), p)

    rng = random.Random(SEED)
    sample_pts = []
    seen = set()
    guard = 0
    while len(sample_pts) < N_SAMPLE_POINTS and guard < 5000:
        guard += 1
        x = rng.randrange(0, p)
        rhs = (pow(x, 3, p) + A * x + B) % p
        if rhs == 0:
            y = 0
        else:
            y = sqrt_p3mod4(rhs, p)
            if y is None:
                continue
        if rng.randrange(2) and y != 0:
            y = p - y
        Pt = inverse_map(x, y)
        if Pt is None or Pt in seen:
            continue
        if not on_H(Pt, p, d):
            continue
        seen.add(Pt)
        sample_pts.append(Pt)
    points_sampled_ok = (len(sample_pts) == N_SAMPLE_POINTS)
    if not points_sampled_ok:
        violations += 1

    # Sylvester-Smart curve preservation and generic group-law agreement.
    sylv_checked = 0
    sylv_curve_ok = 0
    sylv_match_ok = 0
    attempts = 0
    while sylv_checked < N_SYL and attempts < 10 * N_SYL:
        attempts += 1
        P1 = sample_pts[rng.randrange(len(sample_pts))]
        P2 = sample_pts[rng.randrange(len(sample_pts))]
        if P1 == P2 or P1 == negH(P2):
            continue
        S = sylv(P1, P2, p)
        if S is None:
            continue
        sylv_checked += 1
        if on_H(S, p, d):
            sylv_curve_ok += 1
        else:
            violations += 1
        if S == addH(P1, P2):
            sylv_match_ok += 1
        else:
            violations += 1

    # Commutativity and on-curve outputs.
    comm_ok = 0
    comm_outputs_on_curve = 0
    for _ in range(N_COMM):
        P1 = sample_pts[rng.randrange(len(sample_pts))]
        P2 = sample_pts[rng.randrange(len(sample_pts))]
        S12 = addH(P1, P2)
        S21 = addH(P2, P1)
        if S12 == S21:
            comm_ok += 1
        else:
            violations += 1
        if on_H(S12, p, d):
            comm_outputs_on_curve += 1
        else:
            violations += 1

    # Associativity.
    assoc_ok = 0
    for _ in range(N_ASSOC):
        P1 = sample_pts[rng.randrange(len(sample_pts))]
        P2 = sample_pts[rng.randrange(len(sample_pts))]
        P3 = sample_pts[rng.randrange(len(sample_pts))]
        L = addH(addH(P1, P2), P3)
        R = addH(P1, addH(P2, P3))
        if L == R:
            assoc_ok += 1
        else:
            violations += 1

    # Scalar-multiplication law consistency on 40 deterministic pairs.
    Pbase = sample_pts[0]
    scalar_ok = 0
    scalar_outputs_on_curve = 0
    for _ in range(N_SCALAR_PAIRS):
        k1 = rng.randrange(1, p)
        k2 = rng.randrange(1, p)
        lhs = mulH(k1 + k2, Pbase)
        rhs = addH(mulH(k1, Pbase), mulH(k2, Pbase))
        if lhs == rhs and on_H(lhs, p, d):
            scalar_ok += 1
            scalar_outputs_on_curve += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and points_sampled_ok
        and sylv_checked == N_SYL
        and sylv_curve_ok == N_SYL
        and sylv_match_ok == N_SYL
        and comm_ok == N_COMM
        and comm_outputs_on_curve == N_COMM
        and assoc_ok == N_ASSOC
        and scalar_ok == N_SCALAR_PAIRS
    )
    out = {
        "task_id": "T-9200",
        "seed": SEED,
        "p": p,
        "d": d,
        "prime_ok": prime_ok,
        "smooth_ok": smooth_ok,
        "identity_on_curve_ok": identity_on_curve,
        "sample_points": len(sample_pts),
        "all_sample_points_on_curve_ok": points_sampled_ok,
        "sylvester_curve_checked": sylv_checked,
        "sylvester_curve_ok": sylv_curve_ok,
        "sylvester_matches_group_checked": sylv_checked,
        "sylvester_matches_group_ok": sylv_match_ok,
        "commutativity_checked": N_COMM,
        "commutativity_ok": comm_ok,
        "commutativity_outputs_on_curve_ok": comm_outputs_on_curve,
        "associativity_checked": N_ASSOC,
        "associativity_ok": assoc_ok,
        "scalar_pairs_checked": N_SCALAR_PAIRS,
        "scalar_consistency_ok": scalar_ok,
        "scalar_outputs_on_curve_ok": scalar_outputs_on_curve,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9200 in {elapsed:.3f}s; p={p}, d={d}, "
        f"points={len(sample_pts)}, sylvester={sylv_curve_ok}/{sylv_checked} "
        f"matches={sylv_match_ok}/{sylv_checked}, comm={comm_ok}/{N_COMM}, "
        f"assoc={assoc_ok}/{N_ASSOC}, scalar={scalar_ok}/{N_SCALAR_PAIRS}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
