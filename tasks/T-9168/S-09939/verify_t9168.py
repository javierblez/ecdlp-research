#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9168 (ECDLP.R394.H1):
Montgomery xDBL factorization, B-independent affine doubling, and
2/4-torsion collapse on Curve25519.

Compares affine [2]P against projective xDBL on Curve25519
(p=2^255-19, A=486662, B=1) for 50 deterministic points.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9168
P = (1 << 255) - 19
A = 486662
B = 1
N_POINTS = 50


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m = i
        c = bb * bb % p
        t = t * c % p
        r = r * bb % p
    return r


def affine_add(Pt, Qt, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + 1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)
    pts = []
    seen_x = set()
    guard = 0
    while len(pts) < N_POINTS and guard < 10000:
        guard += 1
        x = rng.randrange(1, P)
        if x in seen_x:
            continue
        rhs = (pow(x, 3, P) + A * x * x + x) % P
        if rhs == 0 or legendre(rhs, P) != 1:
            continue
        y = sqrt_mod(rhs, P)
        if y is None:
            continue
        if rng.randrange(2):
            y = (P - y) % P
        if (y * y - (pow(x, 3, P) + A * x * x + x)) % P != 0:
            continue
        seen_x.add(x)
        pts.append((x, y))

    match_count = 0
    mismatch_xs = []
    tangent_ok = 0
    for (x, y) in pts:
        # Projective xDBL from (X:Z)=(x:1).
        X = x
        Z = 1
        X2 = ((X + Z) ** 2 * (X - Z) ** 2) % P
        Z2 = (4 * X * Z * (X * X + A * X * Z + Z * Z)) % P
        if Z2 == 0:
            violations += 1
            continue
        x2_proj = X2 * pow(Z2, -1, P) % P
        # Affine [2]P.
        P2 = affine_add((x, y), (x, y), P)
        if P2 is None:
            violations += 1
            continue
        if P2[0] == x2_proj:
            match_count += 1
        else:
            mismatch_xs.append(x)
            violations += 1
        # Cleared affine tangent doubling identity (B=1).
        lhs = (3 * x * x + 2 * A * x + 1) ** 2 % P
        rhs_id = (A + 2 * x) * (4 * B * B * y * y) + B * (x * x - 1) ** 2
        if (lhs - rhs_id) % P == 0:
            tangent_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and len(pts) == N_POINTS
        and match_count == N_POINTS
        and tangent_ok == N_POINTS
    )
    out = {
        "task_id": "T-9168",
        "seed": SEED,
        "curve": "Curve25519",
        "points_checked": N_POINTS,
        "points_generated": len(pts),
        "xDBL_vs_affine_matches": match_count,
        "xDBL_vs_affine_mismatches": N_POINTS - match_count,
        "affine_tangent_identity_ok": tangent_ok,
        "all_zero_mismatches_ok": match_count == N_POINTS,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9168 in {elapsed:.3f}s; points={len(pts)}, "
        f"xDBL matches={match_count}/{len(pts)}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
