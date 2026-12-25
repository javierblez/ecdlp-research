#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9211 (ECDLP.R397.H1):
Unified parameter-independent Huff addition curve preservation, exact doubling
identity, commutativity, associativity, and group-law checks on H_{3,5} / F_{1000003}.

Huff curve: H_{a,b} : a * x * (y^2 - 1) = b * y * (x^2 - 1), with a = 3, b = 5, p = 1000003.
Unified addition formulas:
  N_x = (x1 + x2) * (1 + y1 * y2),  D_x = (1 + x1 * x2) * (1 - y1 * y2),
  N_y = (y1 + y2) * (1 + x1 * x2),  D_y = (1 - x1 * x2) * (1 + y1 * y2),
  (x3, y3) = (N_x / D_x, N_y / D_y).
"""

import json
import random
import sys
import time


SEED = 9211
P = 1000003
A = 3
B = 5
N_POINTS = 40
N_ADD_PAIRS = 60
N_COMM_PAIRS = 60
N_ASSOC_TRIPLES = 60
N_SCALAR_PAIRS = 25
N_Z_SYZYGY = 50


def is_prime_trial(n: int) -> bool:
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


def sqrt_mod_p3mod4(val: int, p: int):
    val %= p
    if val == 0:
        return 0
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    r = pow(val, (p + 1) // 4, p)
    return r if (r * r) % p == val else None


def on_huff(Pt, a: int, b: int, p: int) -> bool:
    x, y = Pt
    return (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0


def huff_components(P1, P2, p: int):
    x1, y1 = P1
    x2, y2 = P2
    nx = ((x1 + x2) * (1 + y1 * y2)) % p
    dx = ((1 + x1 * x2) * (1 - y1 * y2)) % p
    ny = ((y1 + y2) * (1 + x1 * x2)) % p
    dy = ((1 - x1 * x2) * (1 + y1 * y2)) % p
    return nx, dx, ny, dy


def huff_add_affine(P1, P2, p: int):
    nx, dx, ny, dy = huff_components(P1, P2, p)
    if dx == 0 or dy == 0:
        return None
    return ((nx * pow(dx, -1, p)) % p, (ny * pow(dy, -1, p)) % p)


def huff_neg(Pt, p: int):
    return ((-Pt[0]) % p, (-Pt[1]) % p)


def huff_mul_unreduced(k: int, Pt, p: int):
    """Exact unreduced double-and-add scalar multiplication on affine Huff points."""
    if k < 0:
        return huff_mul_unreduced(-k, huff_neg(Pt, p), p)
    R = (0, 0)
    Q = Pt
    n = k
    while n > 0:
        if n & 1:
            R = huff_add_affine(R, Q, p)
            if R is None:
                return None
        Q = huff_add_affine(Q, Q, p)
        if Q is None and (n >> 1) > 0:
            return None
        n >>= 1
    return R


def check_z_syzygy_and_doubling(rng: random.Random, trials: int):
    syz_ok = 0
    dbl_ok = 0
    for _ in range(trials):
        a = rng.randint(-12, 12)
        b = rng.randint(-12, 12)
        x1, y1 = rng.randint(-9, 9), rng.randint(-9, 9)
        x2, y2 = rng.randint(-9, 9), rng.randint(-9, 9)
        nx = (x1 + x2) * (1 + y1 * y2)
        dx = (1 + x1 * x2) * (1 - y1 * y2)
        ny = (y1 + y2) * (1 + x1 * x2)
        dy = (1 - x1 * x2) * (1 + y1 * y2)
        h1 = a * x1 * (y1 * y1 - 1) - b * y1 * (x1 * x1 - 1)
        h2 = a * x2 * (y2 * y2 - 1) - b * y2 * (x2 * x2 - 1)
        c1 = (1 + x1 * x2) * (1 + y1 * y2) * (
            (1 - x2 * x2) * (1 - y2 * y2) * (1 - x1 * x2) * (1 - y1 * y2)
            - 4 * x2 * y2 * (x1 + x2) * (y1 + y2)
        )
        c2 = (1 + x1 * x2) * (1 + y1 * y2) * (
            (1 - x1 * x1) * (1 - y1 * y1) * (1 - x1 * x2) * (1 - y1 * y2)
            - 4 * x1 * y1 * (x1 + x2) * (y1 + y2)
        )
        lhs = a * nx * dx * (ny * ny - dy * dy) - b * ny * dy * (nx * nx - dx * dx)
        if lhs == c1 * h1 + c2 * h2:
            syz_ok += 1

        nx_d = (x1 + x1) * (1 + y1 * y1)
        dx_d = (1 + x1 * x1) * (1 - y1 * y1)
        ny_d = (y1 + y1) * (1 + x1 * x1)
        dy_d = (1 - x1 * x1) * (1 + y1 * y1)
        if ny_d * ny_d - dy_d * dy_d == nx_d * nx_d - dx_d * dx_d:
            dbl_ok += 1
    return syz_ok, dbl_ok


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    prime_ok = is_prime_trial(P) and (P % 4 == 3)
    smooth_ok = (A * B * (A * A - B * B)) % P != 0
    identity_pt = (0, 0)
    identity_on_curve = on_huff(identity_pt, A, B, P)
    if not (prime_ok and smooth_ok and identity_on_curve):
        violations += 1

    # 1. Exact integer checks of the CommRing syzygy and doubling identity
    z_syz_ok, z_dbl_ok = check_z_syzygy_and_doubling(rng, N_Z_SYZYGY)
    if z_syz_ok != N_Z_SYZYGY or z_dbl_ok != N_Z_SYZYGY:
        violations += 1

    # 2. Sample 40 distinct non-trivial affine points directly on H_{3,5} / F_{1000003}
    # Solving a*x*y^2 - b*(x^2 - 1)*y - a*x = 0 for y given x != 0.
    pts = []
    seen = {identity_pt}
    guard = 0
    while len(pts) < N_POINTS and guard < 10000:
        guard += 1
        x = rng.randrange(2, P - 1)
        if (x * x - 1) % P == 0:
            continue
        b_term = (B * (x * x - 1)) % P
        disc = (b_term * b_term + 4 * A * A * x * x) % P
        sq = sqrt_mod_p3mod4(disc, P)
        if sq is None:
            continue
        if rng.randrange(2):
            sq = (-sq) % P
        y = ((b_term + sq) * pow((2 * A * x) % P, -1, P)) % P
        if y == 0 or (y * y - 1) % P == 0:
            continue
        pt = (x, y)
        if pt in seen:
            continue
        if not on_huff(pt, A, B, P):
            violations += 1
            continue
        seen.add(pt)
        pts.append(pt)

    sample_ok = len(pts) == N_POINTS
    if not sample_ok:
        violations += 1

    # 3. Unified addition curve preservation (cleared-denominator + affine) across 60 pairs
    add_checked = 0
    add_cleared_ok = 0
    add_affine_ok = 0
    attempts = 0
    while add_checked < N_ADD_PAIRS and attempts < 10 * N_ADD_PAIRS:
        attempts += 1
        P1 = pts[rng.randrange(N_POINTS)]
        P2 = pts[rng.randrange(N_POINTS)]
        if P1 == P2:
            continue
        nx, dx, ny, dy = huff_components(P1, P2, P)
        cleared = (A * nx * dx * (ny * ny - dy * dy) - B * ny * dy * (nx * nx - dx * dx)) % P == 0
        S = huff_add_affine(P1, P2, P)
        if S is None:
            continue
        add_checked += 1
        if cleared:
            add_cleared_ok += 1
        else:
            violations += 1
        if on_huff(S, A, B, P):
            add_affine_ok += 1
        else:
            violations += 1

    # 4. Unified doubling curve preservation + exact doubling diff-of-squares on 40 points
    dbl_diff_sq_ok = 0
    dbl_curve_ok = 0
    id_neg_ok = 0
    for Pt in pts:
        nx, dx, ny, dy = huff_components(Pt, Pt, P)
        if (ny * ny - dy * dy - (nx * nx - dx * dx)) % P == 0:
            dbl_diff_sq_ok += 1
        else:
            violations += 1
        D = huff_add_affine(Pt, Pt, P)
        if D is not None and on_huff(D, A, B, P):
            dbl_curve_ok += 1
        else:
            violations += 1
        negP = huff_neg(Pt, P)
        if (
            on_huff(negP, A, B, P)
            and huff_add_affine(Pt, identity_pt, P) == Pt
            and huff_add_affine(Pt, negP, P) == identity_pt
        ):
            id_neg_ok += 1
        else:
            violations += 1

    # 5. Commutativity across 60 pairs (including doubling & distinct pairs)
    comm_checked = 0
    comm_ok = 0
    attempts = 0
    while comm_checked < N_COMM_PAIRS and attempts < 10 * N_COMM_PAIRS:
        attempts += 1
        P1 = pts[rng.randrange(N_POINTS)]
        P2 = pts[rng.randrange(N_POINTS)]
        S12 = huff_add_affine(P1, P2, P)
        S21 = huff_add_affine(P2, P1, P)
        if S12 is None or S21 is None:
            continue
        comm_checked += 1
        if S12 == S21 and on_huff(S12, A, B, P):
            comm_ok += 1
        else:
            violations += 1

    # 6. Associativity across 60 triples
    assoc_checked = 0
    assoc_ok = 0
    attempts = 0
    while assoc_checked < N_ASSOC_TRIPLES and attempts < 10 * N_ASSOC_TRIPLES:
        attempts += 1
        P1 = pts[rng.randrange(N_POINTS)]
        P2 = pts[rng.randrange(N_POINTS)]
        P3 = pts[rng.randrange(N_POINTS)]
        S12 = huff_add_affine(P1, P2, P)
        S23 = huff_add_affine(P2, P3, P)
        if S12 is None or S23 is None:
            continue
        L = huff_add_affine(S12, P3, P)
        R = huff_add_affine(P1, S23, P)
        if L is None or R is None:
            continue
        assoc_checked += 1
        if L == R and on_huff(L, A, B, P):
            assoc_ok += 1
        else:
            violations += 1

    # 7. Unreduced scalar-multiplication homomorphism [k1+k2]P = [k1]P + [k2]P on 25 pairs
    Pbase = pts[0]
    scalar_checked = 0
    scalar_ok = 0
    attempts = 0
    while scalar_checked < N_SCALAR_PAIRS and attempts < 10 * N_SCALAR_PAIRS:
        attempts += 1
        k1 = rng.randrange(1, 5000)
        k2 = rng.randrange(1, 5000)
        lhs = huff_mul_unreduced(k1 + k2, Pbase, P)
        p1 = huff_mul_unreduced(k1, Pbase, P)
        p2 = huff_mul_unreduced(k2, Pbase, P)
        if lhs is None or p1 is None or p2 is None:
            continue
        rhs = huff_add_affine(p1, p2, P)
        if rhs is None:
            continue
        scalar_checked += 1
        if lhs == rhs and on_huff(lhs, A, B, P):
            scalar_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and prime_ok
        and smooth_ok
        and identity_on_curve
        and sample_ok
        and z_syz_ok == N_Z_SYZYGY
        and z_dbl_ok == N_Z_SYZYGY
        and add_checked == N_ADD_PAIRS
        and add_cleared_ok == N_ADD_PAIRS
        and add_affine_ok == N_ADD_PAIRS
        and dbl_diff_sq_ok == N_POINTS
        and dbl_curve_ok == N_POINTS
        and id_neg_ok == N_POINTS
        and comm_checked == N_COMM_PAIRS
        and comm_ok == N_COMM_PAIRS
        and assoc_checked == N_ASSOC_TRIPLES
        and assoc_ok == N_ASSOC_TRIPLES
        and scalar_checked == N_SCALAR_PAIRS
        and scalar_ok == N_SCALAR_PAIRS
    )
    assert all_ok

    out = {
        "task_id": "T-9211",
        "seed": SEED,
        "p": P,
        "a": A,
        "b": B,
        "prime_ok": prime_ok,
        "smooth_ok": smooth_ok,
        "identity_on_curve_ok": identity_on_curve,
        "z_syzygy_checked": N_Z_SYZYGY,
        "z_syzygy_ok": z_syz_ok,
        "z_doubling_diff_sq_ok": z_dbl_ok,
        "sample_points": len(pts),
        "add_pairs_checked": add_checked,
        "add_cleared_curve_ok": add_cleared_ok,
        "add_affine_curve_ok": add_affine_ok,
        "doubling_diff_sq_ok": dbl_diff_sq_ok,
        "doubling_curve_ok": dbl_curve_ok,
        "identity_and_negation_ok": id_neg_ok,
        "commutativity_checked": comm_checked,
        "commutativity_ok": comm_ok,
        "associativity_checked": assoc_checked,
        "associativity_ok": assoc_ok,
        "scalar_pairs_checked": scalar_checked,
        "scalar_homomorphism_ok": scalar_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9211.py] H_{{{A},{B}}}/F_{P}: Z_syz={z_syz_ok}/{N_Z_SYZYGY}, "
        f"add={add_affine_ok}/{add_checked}, dbl={dbl_curve_ok}/{N_POINTS}, "
        f"comm={comm_ok}/{comm_checked}, assoc={assoc_ok}/{assoc_checked}, "
        f"scalar={scalar_ok}/{scalar_checked}, violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
