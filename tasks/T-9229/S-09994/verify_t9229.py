#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9229 (ECDLP.R399.H1):
Unified Jacobi intersection addition preserving both quadrics on J_5 / F_{1000003}.

Jacobi intersection curve J_a : s^2 + c^2 = 1, a*s^2 + d^2 = 1 (a = 5, p = 1000003).
Unified addition law:
  S = s1*c2*d2 + s2*c1*d1,
  C = c1*c2 - s1*d1*s2*d2,
  E = d1*d2 - a*s1*c1*s2*c2,
  D = 1 - a*s1^2*s2^2,
  (s3, c3, d3) = (S/D, C/D, E/D).

Verifies on J_5 / F_{1000003}:
  1. Primality of p = 1000003, smoothness a*(a - 1) != 0 (mod p), identity (0, 1, 1) on J_5.
  2. Cleared-denominator quadric preservation (S^2+C^2=D^2, a*S^2+E^2=D^2) and affine
     on-curve preservation across 60 deterministic pairs + 40 doublings.
  3. Two-sided identity (0, 1, 1) and exact inverse cancellation P + (-P) = (0, 1, 1) on 40 points.
  4. Commutativity P + Q == Q + P across 60 pairs and associativity (P + Q) + R == P + (Q + R)
     across 60 triples.
  5. Unreduced scalar-multiplication homomorphism [k1 + k2]P == [k1]P + [k2]P and
     [-k]P == -([k]P) across 40 deterministic scalar pairs.
"""

import json
import random
import sys
import time


SEED = 9229
P = 1000003
A = 5
N_POINTS = 40
N_ADD_PAIRS = 60
N_COMM_PAIRS = 60
N_ASSOC_TRIPLES = 60
N_SCALAR_PAIRS = 40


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


def sqrt_p3mod4(val: int, p: int):
    val %= p
    if val == 0:
        return 0
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    r = pow(val, (p + 1) // 4, p)
    return r if (r * r) % p == val else None


def on_jacobi(Pt, a: int, p: int) -> bool:
    s, c, d = Pt
    return (s * s + c * c - 1) % p == 0 and (a * s * s + d * d - 1) % p == 0


def jac_components(P1, P2, a: int, p: int):
    s1, c1, d1 = P1
    s2, c2, d2 = P2
    S = (s1 * c2 * d2 + s2 * c1 * d1) % p
    C = (c1 * c2 - s1 * d1 * s2 * d2) % p
    E = (d1 * d2 - a * s1 * c1 * s2 * c2) % p
    D = (1 - a * s1 * s1 * s2 * s2) % p
    return S, C, E, D


def jac_add(P1, P2, a: int, p: int):
    S, C, E, D = jac_components(P1, P2, a, p)
    if D == 0:
        return None
    invD = pow(D, -1, p)
    return ((S * invD) % p, (C * invD) % p, (E * invD) % p)


def jac_neg(Pt, p: int):
    return ((-Pt[0]) % p, Pt[1] % p, Pt[2] % p)


def jac_mul_unreduced(k: int, Pt, a: int, p: int):
    """Exact unreduced double-and-add scalar multiplication on J_a (no k %= r)."""
    if k < 0:
        return jac_mul_unreduced(-k, jac_neg(Pt, p), a, p)
    R = (0, 1, 1)
    Q = Pt
    n = k
    while n > 0:
        if n & 1:
            R = jac_add(R, Q, a, p)
            if R is None:
                return None
        Q = jac_add(Q, Q, a, p)
        if Q is None and (n >> 1) > 0:
            return None
        n >>= 1
    return R


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    prime_ok = is_prime_trial(P) and (P % 4 == 3)
    smooth_ok = (A * (A - 1)) % P != 0
    O = (0, 1, 1)
    identity_on_curve = on_jacobi(O, A, P)
    if not (prime_ok and smooth_ok and identity_on_curve):
        violations += 1

    # 1. Sample 40 distinct nontrivial points on J_5 / F_{1000003}
    pts = []
    seen = {O}
    guard = 0
    while len(pts) < N_POINTS and guard < 10000:
        guard += 1
        s = rng.randrange(1, P)
        c = sqrt_p3mod4((1 - s * s) % P, P)
        if c is None:
            continue
        d = sqrt_p3mod4((1 - A * s * s) % P, P)
        if d is None:
            continue
        if rng.randrange(2) and c != 0:
            c = (P - c) % P
        if rng.randrange(2) and d != 0:
            d = (P - d) % P
        pt = (s, c, d)
        if pt in seen:
            continue
        if not on_jacobi(pt, A, P):
            violations += 1
            continue
        seen.add(pt)
        pts.append(pt)

    sample_ok = len(pts) == N_POINTS
    if not sample_ok:
        violations += 1

    # 2. Quadric preservation (cleared-denominator + affine) on 60 pairs
    add_checked = 0
    quad1_ok = 0
    quad2_ok = 0
    add_affine_ok = 0
    attempts = 0
    while add_checked < N_ADD_PAIRS and attempts < 10 * N_ADD_PAIRS:
        attempts += 1
        P1 = pts[rng.randrange(N_POINTS)]
        P2 = pts[rng.randrange(N_POINTS)]
        S, C, E, D = jac_components(P1, P2, A, P)
        R = jac_add(P1, P2, A, P)
        if R is None:
            continue
        add_checked += 1
        if (S * S + C * C - D * D) % P == 0:
            quad1_ok += 1
        else:
            violations += 1
        if (A * S * S + E * E - D * D) % P == 0:
            quad2_ok += 1
        else:
            violations += 1
        if on_jacobi(R, A, P):
            add_affine_ok += 1
        else:
            violations += 1

    # 3. Doubling, two-sided identity, and inverse cancellation on 40 points
    dbl_ok = 0
    identity_ok = 0
    inverse_ok = 0
    for Pt in pts:
        Dpt = jac_add(Pt, Pt, A, P)
        if Dpt is not None and on_jacobi(Dpt, A, P):
            dbl_ok += 1
        else:
            violations += 1
        if jac_add(Pt, O, A, P) == Pt and jac_add(O, Pt, A, P) == Pt:
            identity_ok += 1
        else:
            violations += 1
        negP = jac_neg(Pt, P)
        S0, C0, E0, D0 = jac_components(Pt, negP, A, P)
        if (
            on_jacobi(negP, A, P)
            and S0 == 0
            and C0 == D0
            and E0 == D0
            and D0 != 0
            and jac_add(Pt, negP, A, P) == O
        ):
            inverse_ok += 1
        else:
            violations += 1

    # 4. Commutativity across 60 pairs
    comm_checked = 0
    comm_ok = 0
    attempts = 0
    while comm_checked < N_COMM_PAIRS and attempts < 10 * N_COMM_PAIRS:
        attempts += 1
        P1 = pts[rng.randrange(N_POINTS)]
        P2 = pts[rng.randrange(N_POINTS)]
        R12 = jac_add(P1, P2, A, P)
        R21 = jac_add(P2, P1, A, P)
        if R12 is None or R21 is None:
            continue
        comm_checked += 1
        if R12 == R21 and on_jacobi(R12, A, P):
            comm_ok += 1
        else:
            violations += 1

    # 5. Associativity across 60 triples
    assoc_checked = 0
    assoc_ok = 0
    attempts = 0
    while assoc_checked < N_ASSOC_TRIPLES and attempts < 10 * N_ASSOC_TRIPLES:
        attempts += 1
        P1 = pts[rng.randrange(N_POINTS)]
        P2 = pts[rng.randrange(N_POINTS)]
        P3 = pts[rng.randrange(N_POINTS)]
        R12 = jac_add(P1, P2, A, P)
        R23 = jac_add(P2, P3, A, P)
        if R12 is None or R23 is None:
            continue
        L = jac_add(R12, P3, A, P)
        R = jac_add(P1, R23, A, P)
        if L is None or R is None:
            continue
        assoc_checked += 1
        if L == R and on_jacobi(L, A, P):
            assoc_ok += 1
        else:
            violations += 1

    # 6. Unreduced scalar-multiplication consistency [k1+k2]P = [k1]P + [k2]P across 40 pairs
    Pbase = pts[0]
    scalar_checked = 0
    scalar_ok = 0
    neg_scalar_ok = 0
    attempts = 0
    while scalar_checked < N_SCALAR_PAIRS and attempts < 10 * N_SCALAR_PAIRS:
        attempts += 1
        k1 = rng.randrange(1, 50000)
        k2 = rng.randrange(1, 50000)
        lhs = jac_mul_unreduced(k1 + k2, Pbase, A, P)
        p1 = jac_mul_unreduced(k1, Pbase, A, P)
        p2 = jac_mul_unreduced(k2, Pbase, A, P)
        if lhs is None or p1 is None or p2 is None:
            continue
        rhs = jac_add(p1, p2, A, P)
        if rhs is None:
            continue
        neg_lhs = jac_mul_unreduced(-k1, Pbase, A, P)
        if neg_lhs is None:
            continue
        scalar_checked += 1
        if lhs == rhs and on_jacobi(lhs, A, P):
            scalar_ok += 1
        else:
            violations += 1
        if neg_lhs == jac_neg(p1, P) and on_jacobi(neg_lhs, A, P):
            neg_scalar_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and prime_ok
        and smooth_ok
        and identity_on_curve
        and sample_ok
        and add_checked == N_ADD_PAIRS
        and quad1_ok == N_ADD_PAIRS
        and quad2_ok == N_ADD_PAIRS
        and add_affine_ok == N_ADD_PAIRS
        and dbl_ok == N_POINTS
        and identity_ok == N_POINTS
        and inverse_ok == N_POINTS
        and comm_checked == N_COMM_PAIRS
        and comm_ok == N_COMM_PAIRS
        and assoc_checked == N_ASSOC_TRIPLES
        and assoc_ok == N_ASSOC_TRIPLES
        and scalar_checked == N_SCALAR_PAIRS
        and scalar_ok == N_SCALAR_PAIRS
        and neg_scalar_ok == N_SCALAR_PAIRS
    )
    assert all_ok

    out = {
        "task_id": "T-9229",
        "seed": SEED,
        "p": P,
        "a": A,
        "prime_ok": prime_ok,
        "smooth_ok": smooth_ok,
        "identity_on_curve_ok": identity_on_curve,
        "sample_points": len(pts),
        "add_pairs_checked": add_checked,
        "quadric1_preserved_ok": quad1_ok,
        "quadric2_preserved_ok": quad2_ok,
        "add_affine_on_curve_ok": add_affine_ok,
        "doubling_on_curve_ok": dbl_ok,
        "two_sided_identity_ok": identity_ok,
        "inverse_cancellation_ok": inverse_ok,
        "commutativity_checked": comm_checked,
        "commutativity_ok": comm_ok,
        "associativity_checked": assoc_checked,
        "associativity_ok": assoc_ok,
        "scalar_pairs_checked": scalar_checked,
        "scalar_homomorphism_ok": scalar_ok,
        "neg_scalar_identity_ok": neg_scalar_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9229.py] J_{A}/F_{P}: quad=({quad1_ok},{quad2_ok})/{add_checked}, "
        f"dbl={dbl_ok}/{N_POINTS}, id={identity_ok}/{N_POINTS}, inv={inverse_ok}/{N_POINTS}, "
        f"comm={comm_ok}/{comm_checked}, assoc={assoc_ok}/{assoc_checked}, "
        f"scalar={scalar_ok}/{scalar_checked}, violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
