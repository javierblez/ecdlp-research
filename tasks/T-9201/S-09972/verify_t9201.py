#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9201 (ECDLP.R396.H3):
Hessian-to-short-Weierstrass birational map, exact discriminant, exact
j-invariant, and group isomorphism on H5 / F_1000003.

H5: X^3+Y^3+Z^3 = 15 XYZ (d=5).
Short model: V^2 T = U^3 + A_d U T^2 + B_d T^3 with
  A_d = -27 d (d^3+8), B_d = 54(d^6-20d^3-8),
  t=x+y+d, U=12(d^3-1)-9d^2 t, V=36(d^3-1)(x-y).
Uses an independent Hessian chord/tangent group law and standard affine
Weierstrass addition to verify psi(P+Q)=psi(P)+psi(Q) across 40 point
pairs, including doubling, identity, and inverse pairs.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9201
P = 1000003
D = 5
N_POINTS = 30
N_PAIRS = 40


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


def on_H(Pt, p, d):
    if Pt is None:
        return False
    X, Y, Z = Pt
    return (pow(X, 3, p) + pow(Y, 3, p) + pow(Z, 3, p) -
            3 * d * X * Y * Z) % p == 0


def on_W(Pt, A, B, p):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + A * x + B)) % p == 0


def addW(P, Q, A, B, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + A) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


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

    return O, negH, addH


def main():
    t0 = time.perf_counter()
    p = P
    d = D
    violations = 0
    prime_ok = is_prime_trial(p)
    smooth_ok = ((pow(d, 3, p) - 1) % p != 0 and p % 3 != 0)

    # Exact integer coefficients/identities at d=5.
    A_int = -27 * d * (d ** 3 + 8)
    B_int = 54 * (d ** 6 - 20 * d ** 3 - 8)
    disc_int = 4 * A_int ** 3 + 27 * B_int ** 2
    disc_rhs_int = 5038848 * (1 - d ** 3) ** 3
    disc_exact_int_ok = (disc_int == disc_rhs_int and disc_int != 0)
    j_lhs_int = 1728 * (4 * A_int ** 3) * (d ** 3 - 1) ** 3
    j_rhs_int = disc_int * (27 * d ** 3 * (d ** 3 + 8) ** 3)
    j_exact_int_ok = (j_lhs_int == j_rhs_int)
    if not (prime_ok and smooth_ok and disc_exact_int_ok and j_exact_int_ok):
        violations += 1

    A = A_int % p
    B = B_int % p
    disc_mod = (4 * pow(A, 3, p) + 27 * B * B) % p
    j_mod = (1728 * 4 * pow(A, 3, p) * pow(disc_mod, -1, p)) % p
    j_alt = (27 * pow(d, 3, p) * pow((pow(d, 3, p) + 8) % p, 3, p) *
             pow((pow(d, 3, p) - 1) % p, -1, p) ** 3) % p
    # Note: j_alt uses 1/(d^3-1)^3; verify both forms agree.
    j_mod_ok = (disc_mod != 0 and j_mod == j_alt)
    if not j_mod_ok:
        violations += 1

    O, negH, addH = make_hessian_ops(p, d)
    identity_on_curve = on_H(O, p, d)

    # Homogeneous birational map psi: H5 -> short model E5.
    def psi(Pt):
        Pt = normH(Pt, p)
        if Pt is None:
            return None
        X, Y, Z = Pt
        T = (X + Y + d * Z) % p
        U = (12 * (d ** 3 - 1) * Z - 9 * d * d * T) % p
        V = (36 * (d ** 3 - 1) * (X - Y)) % p
        if T % p == 0:
            # Identity O maps to Weierstrass infinity; for a valid H5
            # point with T=0 one has U=0.
            return None if U % p == 0 else ("bad", U, V)
        invT = pow(T, -1, p)
        return (U * invT % p, V * invT % p)

    # Inverse affine chart map from sampled short points (for sampling
    # H5 points without using psi's forward formula in group-law tests).
    inv2 = pow(2, -1, p)
    inv36 = pow(36 * (d ** 3 - 1) % p, -1, p)

    def inv_map(Xs, Ys):
        den = (Xs + 9 * d * d) % p
        if den == 0:
            return None
        t = 12 * (d ** 3 - 1) % p * pow(den, -1, p) % p
        xmy = Ys * t % p * inv36 % p
        x = ((t - d + xmy) % p) * inv2 % p
        y = ((t - d - xmy) % p) * inv2 % p
        return normH((x, y, 1), p)

    rng = random.Random(SEED)
    pts = []
    seen = set()
    inverse_roundtrip_ok = 0
    psi_on_short_ok = 0
    guard = 0
    while len(pts) < N_POINTS and guard < 5000:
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
        if (y * y - (pow(x, 3, p) + A * x + B)) % p != 0:
            continue
        Pt = inv_map(x, y)
        if Pt is None or Pt in seen or not on_H(Pt, p, d):
            continue
        seen.add(Pt)
        if psi(Pt) == (x, y):
            inverse_roundtrip_ok += 1
        else:
            violations += 1
        if on_W(psi(Pt), A, B, p):
            psi_on_short_ok += 1
        else:
            violations += 1
        pts.append(Pt)
    points_ok = (len(pts) == N_POINTS)
    if not points_ok:
        violations += 1

    hom_checked = 0
    hom_ok = 0
    psi_images_on_curve = 0
    # Special pairs plus deterministic random pairs.
    pairs = []
    P0 = pts[0]
    pairs.append((P0, negH(P0)))   # inverse -> identity
    pairs.append((P0, P0))          # doubling
    pairs.append((O, pts[1]))       # identity pair
    while len(pairs) < N_PAIRS:
        pairs.append((pts[rng.randrange(len(pts))],
                      pts[rng.randrange(len(pts))]))
    for P1, P2 in pairs[:N_PAIRS]:
        S = addH(P1, P2)
        lhs = psi(S)
        p1 = psi(P1)
        p2 = psi(P2)
        rhs = addW(p1, p2, A, B, p)
        hom_checked += 1
        if lhs == rhs:
            hom_ok += 1
        else:
            violations += 1
        if isinstance(lhs, tuple) and len(lhs) == 2 and on_W(lhs, A, B, p):
            psi_images_on_curve += 1
        elif lhs is None:
            psi_images_on_curve += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and prime_ok and smooth_ok and identity_on_curve
        and disc_exact_int_ok and j_exact_int_ok and j_mod_ok
        and points_ok
        and inverse_roundtrip_ok == N_POINTS
        and psi_on_short_ok == N_POINTS
        and hom_checked == N_PAIRS and hom_ok == N_PAIRS
        and psi_images_on_curve == N_PAIRS
    )
    out = {
        "task_id": "T-9201",
        "seed": SEED,
        "p": p,
        "d": d,
        "prime_ok": prime_ok,
        "smooth_ok": smooth_ok,
        "identity_on_curve_ok": identity_on_curve,
        "A5_mod_p": A,
        "B5_mod_p": B,
        "discriminant_mod_p": disc_mod,
        "j_mod_p": j_mod,
        "discriminant_exact_integer_ok": disc_exact_int_ok,
        "j_identity_exact_integer_ok": j_exact_int_ok,
        "j_mod_p_identity_ok": j_mod_ok,
        "sample_points": len(pts),
        "inverse_roundtrip_ok": inverse_roundtrip_ok,
        "psi_sample_images_on_curve_ok": psi_on_short_ok,
        "pairs_checked": hom_checked,
        "psi_homomorphism_ok": hom_ok,
        "psi_sum_images_on_curve_ok": psi_images_on_curve,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9201 in {elapsed:.3f}s; p={p}, d={d}, "
        f"disc_int={disc_exact_int_ok}, j_int={j_exact_int_ok}, "
        f"j_mod_ok={j_mod_ok}, points={len(pts)}, "
        f"psi_hom={hom_ok}/{hom_checked}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
