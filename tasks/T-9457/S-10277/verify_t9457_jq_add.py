#!/usr/bin/env python3
"""
T-9457 (ECDLP.R1073.H2): Billet-Joye Jacobi Quartic Unified Addition Soundness Verifier.

Independently checks across 5 prime-field Jacobi quartics Q_a : v^2 = u^4 + 2*a*u^2 + 1:
1. Exact affine Billet-Joye unified addition soundness (H2) on 2,500 random valid pairs.
2. Exact v-free unified doubling formula & soundness across all affine points with u^4 != 1.
3. Exact division-free weighted projective (U : V : Z) closure on 2,500 random weighted triples
   (including affine pole-locus pairs u1^2 * u2^2 = 1).
4. Exact associativity (P + Q) + R == P + (Q + R) on 500 random valid triples.
5. Exact pole-locus involution (u, v) -> (1/u, v/u^2) on all nonzero-u points.

Pure-stdlib, deterministic (SEED=9457), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9457
CURVES = [
    (101, 3),
    (257, 7),
    (509, 11),
    (1009, 17),
    (2003, 23),
]


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def on_jq(u: int, v: int, a: int, p: int) -> bool:
    return (v * v - (pow(u, 4, p) + 2 * a * u * u + 1)) % p == 0


def jq_add(P, Q, a: int, p: int):
    u1, v1 = P
    u2, v2 = Q
    den = (1 - (u1 * u1 * u2 * u2)) % p
    if den == 0:
        return None
    inv_d = pow(den, -1, p)
    inv_d2 = (inv_d * inv_d) % p
    u3 = ((u1 * v2 + u2 * v1) * inv_d) % p
    v3 = (((1 + u1 * u1 * u2 * u2) * (v1 * v2 + 2 * a * u1 * u2) + 2 * u1 * u2 * (u1 * u1 + u2 * u2)) * inv_d2) % p
    return (u3, v3)


def jq_proj_add(P1, P2, a: int, p: int):
    U1, V1, Z1 = P1
    U2, V2, Z2 = P2
    Z12 = (Z1 * Z1) % p
    Z22 = (Z2 * Z2) % p
    U12 = (U1 * U1) % p
    U22 = (U2 * U2) % p
    U3 = (U1 * Z1 * V2 + U2 * Z2 * V1) % p
    Z3 = (Z12 * Z22 - U12 * U22) % p
    V3 = (
        (Z12 * Z22 + U12 * U22) * (V1 * V2 + 2 * a * U1 * U2 * Z1 * Z2)
        + 2 * U1 * U2 * Z1 * Z2 * (U12 * Z22 + U22 * Z12)
    ) % p
    return (U3, V3, Z3)


def on_jq_proj(P, a: int, p: int) -> bool:
    U, V, Z = P
    return (V * V - (pow(U, 4, p) + 2 * a * U * U * Z * Z + pow(Z, 4, p))) % p == 0


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    affine_pair_checks = 0
    proj_pair_checks = 0
    dbl_vfree_checks = 0
    assoc_checks = 0
    inv_checks = 0
    total_points = 0

    for p, a in CURVES:
        assert (a * a - 1) % p != 0
        pts = []
        for u in range(p):
            rhs = (pow(u, 4, p) + 2 * a * u * u + 1) % p
            v = mod_sqrt(rhs, p)
            if v is not None:
                pts.append((u, v))
                if v != 0:
                    pts.append((u, p - v))
        total_points += len(pts)

        # 1. v-free doubling & pole-locus involution
        for u, v in pts:
            if (1 - pow(u, 4, p)) % p != 0:
                res = jq_add((u, v), (u, v), a, p)
                inv_d = pow((1 - pow(u, 4, p)) % p, -1, p)
                u_d = (2 * u * v * inv_d) % p
                v_d = ((pow(u, 8, p) + 4 * a * pow(u, 6, p) + 6 * pow(u, 4, p) + 4 * a * u * u + 1) * inv_d * inv_d) % p
                if res != (u_d, v_d) or not on_jq(u_d, v_d, a, p):
                    violations += 1
                dbl_vfree_checks += 1
            if u != 0:
                inv_u = pow(u, -1, p)
                inv_pt = (inv_u, (v * inv_u * inv_u) % p)
                if not on_jq(inv_pt[0], inv_pt[1], a, p) or (1 - u * u * inv_u * inv_u) % p != 0:
                    violations += 1
                inv_checks += 1

        # 2. 500 random affine + projective pairs (incl. pole locus)
        for _ in range(500):
            P = rng.choice(pts)
            Q = rng.choice(pts)
            res = jq_add(P, Q, a, p)
            if res is not None:
                if not on_jq(res[0], res[1], a, p):
                    violations += 1
                # Also check commutativity & negation equivariance
                if jq_add(Q, P, a, p) != res:
                    violations += 1
                neg_res = jq_add(((-P[0]) % p, P[1]), ((-Q[0]) % p, Q[1]), a, p)
                if neg_res != ((-res[0]) % p, res[1]):
                    violations += 1
                affine_pair_checks += 1

            z1 = rng.randrange(1, p)
            z2 = rng.randrange(1, p)
            P1 = ((P[0] * z1) % p, (P[1] * z1 * z1) % p, z1)
            P2 = ((Q[0] * z2) % p, (Q[1] * z2 * z2) % p, z2)
            P3 = jq_proj_add(P1, P2, a, p)
            if not on_jq_proj(P3, a, p):
                violations += 1
            if res is not None and P3[2] != 0:
                inv_z3 = pow(P3[2], -1, p)
                if ((P3[0] * inv_z3) % p, (P3[1] * inv_z3 * inv_z3) % p) != res:
                    violations += 1
            proj_pair_checks += 1

        # 3. 100 associativity checks per curve
        checked = 0
        while checked < 100:
            P, Q, R = rng.choice(pts), rng.choice(pts), rng.choice(pts)
            PQ = jq_add(P, Q, a, p)
            QR = jq_add(Q, R, a, p)
            if PQ is None or QR is None:
                continue
            lhs = jq_add(PQ, R, a, p)
            rhs = jq_add(P, QR, a, p)
            if lhs is None or rhs is None:
                continue
            if lhs != rhs:
                violations += 1
            checked += 1
            assoc_checks += 1

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)
    print(f"T-9457 verifier: curves={len(CURVES)}, points={total_points}, affine={affine_pair_checks}, proj={proj_pair_checks}, dbl={dbl_vfree_checks}, assoc={assoc_checks}, inv={inv_checks}, violations={violations}")
    result = {
        "task": "T-9457",
        "seed": SEED,
        "curves_checked": len(CURVES),
        "total_affine_points": total_points,
        "affine_pair_checks": affine_pair_checks,
        "proj_pair_checks": proj_pair_checks,
        "dbl_vfree_checks": dbl_vfree_checks,
        "assoc_checks": assoc_checks,
        "inv_checks": inv_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
