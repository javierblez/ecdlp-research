#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9212 (ECDLP.R397.H2):
Huff-to-Weierstrass birational map, exact discriminant, and group
homomorphism on H_{3,5} / F_1000003.

Huff curve: a x (y^2 - 1) = b y (x^2 - 1), a=3, b=5.
Target Weierstrass: v^2 = u(u+a^2)(u+b^2) = u(u+9)(u+25).
The raw rational map U=-abx/y, V=abx(ay-bx)/y maps the Huff
identity (0,0) to the 2-torsion point T=(-b^2,0) on the target; the
identity-preserving group isomorphism used for psi is psi(P)=raw(P)+T
(with psi(0,0)=infinity).

Verifies the cleared birational identity, exact integer/modular
discriminant, short reduction scaling, and psi(P+Q)=psi(P)+psi(Q)
across 40 deterministic point pairs using the unified Huff addition
law and standard affine Weierstrass addition.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9212
P = 1000003
A = 3
B = 5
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


def on_H(Pt, p, a=A, b=B):
    x, y = Pt
    return (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0


def huff_add(Pt1, Pt2, p, a=A, b=B):
    """Unified Huff addition; returns None if a denominator vanishes."""
    x1, y1 = Pt1
    x2, y2 = Pt2
    Nx = (x1 + x2) * (1 + y1 * y2) % p
    Dx = (1 + x1 * x2) * (1 - y1 * y2) % p
    Ny = (y1 + y2) * (1 + x1 * x2) % p
    Dy = (1 - x1 * x2) * (1 + y1 * y2) % p
    if Dx == 0 or Dy == 0:
        return None
    return (Nx * pow(Dx, -1, p) % p, Ny * pow(Dy, -1, p) % p)


def neg_H(Pt, p):
    return ((-Pt[0]) % p, (-Pt[1]) % p)


def sample_huff_points(rng, p, count):
    pts = []
    seen = {(0, 0)}
    guard = 0
    while len(pts) < count and guard < 5000:
        guard += 1
        x = rng.randrange(1, p)
        c2 = A * x % p
        c1 = -B * ((x * x - 1) % p) % p
        c0 = -A * x % p
        disc = (c1 * c1 - 4 * c2 * c0) % p
        s = sqrt_p3mod4(disc, p)
        if s is None:
            continue
        inv2a = pow((2 * c2) % p, -1, p)
        y = ((-c1 + s) % p) * inv2a % p
        if (x, y) in seen or not on_H((x, y), p):
            continue
        seen.add((x, y))
        pts.append((x, y))
    return pts


def main():
    t0 = time.perf_counter()
    p = P
    a = A
    b = B
    violations = 0
    prime_ok = is_prime_trial(p)
    curve_smooth_ok = (p > 3 and a != 0 and b != 0)
    if not (prime_ok and curve_smooth_ok):
        violations += 1

    # Exact integer coefficients and discriminant at a=3,b=5.
    Aw_int = -3 * (a ** 4 - a ** 2 * b ** 2 + b ** 4)
    Bw_int = (a ** 2 + b ** 2) * (2 * a ** 4 - 5 * a ** 2 * b ** 2 + 2 * b ** 4)
    disc_int = 4 * Aw_int ** 3 + 27 * Bw_int ** 2
    disc_rhs_int = -729 * a ** 4 * b ** 4 * (a ** 2 - b ** 2) ** 2
    disc_exact_int_ok = (disc_int == disc_rhs_int and disc_int != 0)
    Aw = Aw_int % p
    Bw = Bw_int % p
    disc_mod = (4 * pow(Aw, 3, p) + 27 * Bw * Bw) % p
    disc_mod_rhs = (-729 * pow(a, 4, p) * pow(b, 4, p) *
                    pow((a * a - b * b) % p, 2, p)) % p
    disc_mod_ok = (disc_mod == disc_mod_rhs and disc_mod != 0)
    if not (disc_exact_int_ok and disc_mod_ok):
        violations += 1

    # Target Weierstrass addition on v^2 = u(u+a^2)(u+b^2).
    c_w = (a * a + b * b) % p
    d_w = (a * a * b * b) % p
    T_pt = ((-b * b) % p, 0)

    def on_W(Pt):
        if Pt is None:
            return True
        u, v = Pt
        return (v * v - u * (u + a * a) * (u + b * b)) % p == 0

    def add_W(Pt, Qt):
        if Pt is None:
            return Qt
        if Qt is None:
            return Pt
        u1, v1 = Pt
        u2, v2 = Qt
        if u1 == u2:
            if (v1 + v2) % p == 0:
                return None
            m = ((3 * u1 * u1 + 2 * c_w * u1 + d_w) % p *
                 pow((2 * v1) % p, -1, p)) % p
        else:
            m = (v2 - v1) % p * pow((u2 - u1) % p, -1, p) % p
        u3 = (m * m - c_w - u1 - u2) % p
        v3 = (m * (u1 - u3) - v1) % p
        return (u3, v3)

    def raw_psi(Pt):
        x, y = Pt
        if y % p == 0:
            # Only (0,0) on this affine Huff curve; raw limit is T_pt.
            return T_pt if x % p == 0 else None
        U = (-a * b * x % p) * pow(y, -1, p) % p
        V = (a * b * x % p) * ((a * y - b * x) % p) % p * pow(y, -1, p) % p
        return (U, V)

    def psi(Pt):
        if Pt is None:
            return None
        if Pt[0] % p == 0 and Pt[1] % p == 0:
            return None  # identity maps to Weierstrass infinity
        raw = raw_psi(Pt)
        return add_W(raw, T_pt)

    def check_cleared(Pt):
        x, y = Pt
        lhs = (a * b * x % p) * ((a * y - b * x) % p) % p
        lhs = lhs * lhs % p * y % p
        rhs = (-a * b * x) % p
        rhs = rhs * ((-a * b * x + a * a * y) % p) % p
        rhs = rhs * ((-a * b * x + b * b * y) % p) % p
        return lhs == rhs

    rng = random.Random(SEED)
    pts = sample_huff_points(rng, p, N_POINTS)
    points_ok = (len(pts) == N_POINTS)
    if not points_ok:
        violations += 1

    cleared_ok = 0
    psi_on_curve_ok = 0
    short_scaling_ok = 0
    for Pt in pts:
        if check_cleared(Pt):
            cleared_ok += 1
        else:
            violations += 1
        Wp = psi(Pt)
        if Wp is not None and on_W(Wp):
            psi_on_curve_ok += 1
            u, v = Wp
            X = (3 * u + c_w) % p
            if (27 * v * v - (pow(X, 3, p) + Aw * X + Bw)) % p == 0:
                short_scaling_ok += 1
            else:
                violations += 1
        else:
            violations += 1

    # Build 40 valid pairs: identity pair, inverse pair, doubling, plus
    # random pairs, avoiding exceptional Huff denominators.
    P0 = pts[0]
    negP0 = neg_H(P0, p)
    O = (0, 0)
    special_candidates = [(O, pts[1]), (P0, negP0), (P0, P0)]
    pair_list = []
    for cand in special_candidates:
        R = huff_add(cand[0], cand[1], p)
        if R is not None:
            pair_list.append((cand[0], cand[1], R))
    guard = 0
    while len(pair_list) < N_PAIRS and guard < 10000:
        guard += 1
        P1 = pts[rng.randrange(len(pts))]
        P2 = pts[rng.randrange(len(pts))]
        R = huff_add(P1, P2, p)
        if R is None:
            continue
        if not on_H(R, p):
            violations += 1
            continue
        pair_list.append((P1, P2, R))

    hom_ok = 0
    psi_pair_images_ok = 0
    for P1, P2, R in pair_list[:N_PAIRS]:
        lhs = psi(R)
        rhs = add_W(psi(P1), psi(P2))
        if lhs == rhs:
            hom_ok += 1
        else:
            violations += 1
        if lhs is None or on_W(lhs):
            psi_pair_images_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and points_ok
        and cleared_ok == N_POINTS
        and psi_on_curve_ok == N_POINTS
        and short_scaling_ok == N_POINTS
        and len(pair_list) >= N_PAIRS
        and hom_ok == N_PAIRS
        and psi_pair_images_ok == N_PAIRS
    )
    out = {
        "task_id": "T-9212",
        "seed": SEED,
        "p": p,
        "a": a,
        "b": b,
        "prime_ok": prime_ok,
        "curve_smooth_ok": curve_smooth_ok,
        "Aw_mod_p": Aw,
        "Bw_mod_p": Bw,
        "discriminant_mod_p": disc_mod,
        "discriminant_exact_integer_ok": disc_exact_int_ok,
        "discriminant_mod_p_ok": disc_mod_ok,
        "sample_points": len(pts),
        "cleared_birational_ok": cleared_ok,
        "psi_sample_on_curve_ok": psi_on_curve_ok,
        "short_scaling_27v2_ok": short_scaling_ok,
        "pairs_checked": len(pair_list[:N_PAIRS]),
        "psi_homomorphism_ok": hom_ok,
        "psi_pair_images_ok": psi_pair_images_ok,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9212 in {elapsed:.3f}s; p={p}, a={a}, b={b}, "
        f"disc={disc_exact_int_ok}/{disc_mod_ok}, points={len(pts)}, "
        f"cleared={cleared_ok}/{N_POINTS}, hom={hom_ok}/{N_PAIRS}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
