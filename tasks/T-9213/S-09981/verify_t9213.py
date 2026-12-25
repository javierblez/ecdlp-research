#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9213 (ECDLP.R397.H3):
unified Huff identity, negation, inverse cancellation, denominator-zero
2-torsion classification, and scalar multiplication on H_{3,5} / F_1000003.

Huff curve: a x(y^2-1) = b y(x^2-1), a=3, b=5.
Unified law:
  N_x=(x1+x2)(1+y1 y2), D_x=(1+x1 x2)(1-y1 y2),
  N_y=(y1+y2)(1+x1 x2), D_y=(1-x1 x2)(1+y1 y2).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9213
P = 1000003
A = 3
B = 5
N_SAMPLE = 20
N_SCALAR_PAIRS = 30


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


def huff_N_D(Pt1, Pt2, p):
    x1, y1 = Pt1
    x2, y2 = Pt2
    Nx = (x1 + x2) * (1 + y1 * y2) % p
    Dx = (1 + x1 * x2) * (1 - y1 * y2) % p
    Ny = (y1 + y2) * (1 + x1 * x2) % p
    Dy = (1 - x1 * x2) * (1 + y1 * y2) % p
    return Nx, Dx, Ny, Dy


def huff_add(Pt1, Pt2, p):
    Nx, Dx, Ny, Dy = huff_N_D(Pt1, Pt2, p)
    if Dx == 0 or Dy == 0:
        raise ZeroDivisionError("Huff addition denominator zero")
    return (Nx * pow(Dx, -1, p) % p, Ny * pow(Dy, -1, p) % p)


def neg_H(Pt, p):
    return ((-Pt[0]) % p, (-Pt[1]) % p)


def negate_pair_coords(x1, y1, x2, y2, p):
    return (-x1 % p, -y1 % p, -x2 % p, -y2 % p)


def sample_generic_points(rng, p, count):
    pts = []
    seen = set()
    guard = 0
    while len(pts) < count and guard < 5000:
        guard += 1
        x = rng.randrange(2, p - 1)
        c2 = A * x % p
        c1 = -B * ((x * x - 1) % p) % p
        c0 = -A * x % p
        disc = (c1 * c1 - 4 * c2 * c0) % p
        s = sqrt_p3mod4(disc, p)
        if s is None:
            continue
        inv2a = pow((2 * c2) % p, -1, p)
        y = ((-c1 + s) % p) * inv2a % p
        if y == 0 or (x * x) % p == 1 or (y * y) % p == 1:
            continue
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

    rng = random.Random(SEED)
    pts = sample_generic_points(rng, p, N_SAMPLE)
    points_ok = (len(pts) == N_SAMPLE)
    if not points_ok:
        violations += 1
    O = (0, 0)

    # Identity (0,0) on both sides, and simultaneous negation N/D laws.
    identity_checked = 0
    identity_ok = 0
    neg_law_checked = 0
    neg_law_ok = 0
    inverse_cancel_checked = 0
    inverse_cancel_ok = 0
    negH_pair_checked = 0
    negH_pair_ok = 0

    for Pt in pts:
        for P1, P2 in ((O, Pt), (Pt, O)):
            R = huff_add(P1, P2, p)
            identity_checked += 1
            if R == Pt and on_H(R, p):
                identity_ok += 1
            else:
                violations += 1
        # Simultaneous negation of both points: N_x,N_y negate, D_x,D_y fixed.
        P2 = pts[(pts.index(Pt) + 1) % len(pts)]
        x1, y1 = Pt
        x2, y2 = P2
        Nx, Dx, Ny, Dy = huff_N_D(Pt, P2, p)
        nx1, ny1, nx2, ny2 = negate_pair_coords(x1, y1, x2, y2, p)
        Nx2, Dx2, Ny2, Dy2 = huff_N_D((nx1, ny1), (nx2, ny2), p)
        neg_law_checked += 1
        if (Nx2 == (-Nx) % p and Ny2 == (-Ny) % p and
                Dx2 == Dx and Dy2 == Dy):
            neg_law_ok += 1
        else:
            violations += 1
        # P + (-P): N_x=N_y=0 and result is identity (0,0).
        Nx_inv, Dx_inv, Ny_inv, Dy_inv = huff_N_D(Pt, neg_H(Pt, p), p)
        inverse_cancel_checked += 1
        if (Nx_inv == 0 and Ny_inv == 0 and Dx_inv != 0 and Dy_inv != 0 and
                huff_add(Pt, neg_H(Pt, p), p) == O):
            inverse_cancel_ok += 1
        else:
            violations += 1
        # Coord negation maps P to its inverse.
        negH_pair_checked += 1
        if neg_H(Pt, p) == ((-x1) % p, (-y1) % p):
            negH_pair_ok += 1
        else:
            violations += 1

    # Affine doubling-denominator-zero classification (task's 2-torsion condition):
    # D_x(P,P)=(1+x^2)(1-y^2), D_y(P,P)=(1-x^2)(1+y^2).  Since p=3 mod 4,
    # -1 is nonsquare, so 1+x^2 and 1+y^2 never vanish; both vanish iff
    # x^2=y^2=1, i.e. x,y in {1,-1}, giving exactly four points.
    minus1_nonsquare_ok = (legendre(p - 1, p) == -1)
    zero_pts = []
    for sx in (1, p - 1):
        for sy in (1, p - 1):
            Pt = (sx, sy)
            Nx, Dx, Ny, Dy = huff_N_D(Pt, Pt, p)
            if Dx == 0 and Dy == 0 and on_H(Pt, p):
                zero_pts.append(Pt)
    zero_pts.sort()
    expected_zero = sorted([(1, 1), (1, p - 1), (p - 1, 1), (p - 1, p - 1)])
    zero_count_ok = (len(zero_pts) == 4)
    zero_exact_ok = (zero_pts == expected_zero and minus1_nonsquare_ok)
    contains_1_1_ok = ((1, 1) in zero_pts)
    zero_all_on_curve_ok = all(on_H(Pt, p) for Pt in zero_pts)
    if not (zero_count_ok and zero_exact_ok and contains_1_1_ok and
            zero_all_on_curve_ok):
        violations += 1

    def mul_signed(k, Pt):
        if k < 0:
            return mul_signed(-k, neg_H(Pt, p))
        R = O
        Q = Pt
        while k > 0:
            if k & 1:
                R = huff_add(R, Q, p)
            Q = huff_add(Q, Q, p)
            k >>= 1
        return R

    # 30 deterministic scalar pairs on a fixed generic base point.
    Pbase = pts[0]
    scalar_checked = 0
    scalar_ok = 0
    neg_scalar_checked = 0
    neg_scalar_ok = 0
    for _ in range(N_SCALAR_PAIRS):
        k1 = rng.randrange(1, 5000)
        k2 = rng.randrange(1, 5000)
        lhs = mul_signed(k1 + k2, Pbase)
        rhs = huff_add(mul_signed(k1, Pbase), mul_signed(k2, Pbase), p)
        scalar_checked += 1
        if lhs == rhs and on_H(lhs, p):
            scalar_ok += 1
        else:
            violations += 1
        k = rng.randrange(1, 5000)
        neg_lhs = mul_signed(-k, Pbase)
        neg_rhs = neg_H(mul_signed(k, Pbase), p)
        neg_scalar_checked += 1
        if neg_lhs == neg_rhs and on_H(neg_lhs, p):
            neg_scalar_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and points_ok
        and identity_ok == identity_checked
        and neg_law_ok == neg_law_checked
        and inverse_cancel_ok == inverse_cancel_checked
        and negH_pair_ok == negH_pair_checked
        and zero_count_ok and zero_exact_ok and contains_1_1_ok
        and zero_all_on_curve_ok
        and scalar_ok == scalar_checked == N_SCALAR_PAIRS
        and neg_scalar_ok == neg_scalar_checked == N_SCALAR_PAIRS
    )
    out = {
        "task_id": "T-9213",
        "seed": SEED,
        "p": p,
        "a": a,
        "b": b,
        "prime_ok": prime_ok,
        "curve_smooth_ok": curve_smooth_ok,
        "sample_points": len(pts),
        "identity_checked": identity_checked,
        "identity_ok": identity_ok,
        "neg_law_checked": neg_law_checked,
        "neg_law_ok": neg_law_ok,
        "inverse_cancel_checked": inverse_cancel_checked,
        "inverse_cancel_ok": inverse_cancel_ok,
        "minus_one_nonsquare_ok": minus1_nonsquare_ok,
        "denom_zero_points_count": len(zero_pts),
        "denom_zero_points": ";".join(f"{x},{y}" for x, y in zero_pts),
        "denom_zero_exact_set_ok": zero_exact_ok,
        "denom_zero_includes_1_1_ok": contains_1_1_ok,
        "denom_zero_all_on_curve_ok": zero_all_on_curve_ok,
        "scalar_pairs_checked": scalar_checked,
        "scalar_consistency_ok": scalar_ok,
        "neg_scalar_checked": neg_scalar_checked,
        "neg_scalar_identity_ok": neg_scalar_ok,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9213 in {elapsed:.3f}s; p={p}, a={a}, b={b}, "
        f"identity={identity_ok}/{identity_checked}, "
        f"neg_law={neg_law_ok}/{neg_law_checked}, "
        f"inv_cancel={inverse_cancel_ok}/{inverse_cancel_checked}, "
        f"zero_pts={len(zero_pts)}, scalar={scalar_ok}/{scalar_checked}, "
        f"neg_scalar={neg_scalar_ok}/{neg_scalar_checked}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
