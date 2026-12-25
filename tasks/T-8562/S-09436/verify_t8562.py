#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8562 (ECDLP.R1029.H3):
Huff-Weierstrass doubling compatibility, discriminant identity,
prime-subgroup homomorphism, and lossless BSGS ECDLP transfer on
(p,a,b,r) in {(1009,1,23,131),(2029,1,6,257),(4099,1,18,509)}.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time

CURVES = (
    (1009, 1, 23, 131),
    (2029, 1, 6, 257),
    (4099, 1, 18, 509),
)


def sqrt_table(p):
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, y)
    return sq


def enumerate_huff(p, a, b, sq):
    pts = {(0, 0)}
    for x in range(1, p):
        disc = (b * b * (x * x - 1) * (x * x - 1) + 4 * a * a * x * x) % p
        if disc not in sq:
            continue
        s = sq[disc]
        invden = pow((2 * a * x) % p, -1, p)
        for sign in (1, -1):
            y = (b * (x * x - 1) + sign * s) * invden % p
            if (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0:
                pts.add((x, y))
    return sorted(pts)


def huff_add(P, Q, p, a, b):
    if P == (0, 0):
        return Q
    if Q == (0, 0):
        return P
    x1, y1 = P
    x2, y2 = Q
    Nx = ((x1 + x2) * (1 + y1 * y2)) % p
    Dx = ((1 + x1 * x2) * (1 - y1 * y2)) % p
    Ny = ((y1 + y2) * (1 + x1 * x2)) % p
    Dy = ((1 - x1 * x2) * (1 + y1 * y2)) % p
    if Dx == 0 or Dy == 0:
        return None
    return (Nx * pow(Dx, -1, p) % p, Ny * pow(Dy, -1, p) % p)


def huff_neg(P, p):
    if P == (0, 0):
        return (0, 0)
    return ((-P[0]) % p, (-P[1]) % p)


def huff_mul_unreduced(k, P, p, a, b):
    R = (0, 0)
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = huff_add(R, Q, p, a, b)
            if R is None:
                return None
        Q = huff_add(Q, Q, p, a, b)
        if Q is None:
            return None
        n >>= 1
    return R


def huff_double(P, p):
    x, y = P
    Dx = ((1 + x * x) * (1 - y * y)) % p
    Dy = ((1 - x * x) * (1 + y * y)) % p
    if Dx == 0 or Dy == 0:
        return None
    x2 = (2 * x * (1 + y * y)) % p * pow(Dx, -1, p) % p
    y2 = (2 * y * (1 + x * x)) % p * pow(Dy, -1, p) % p
    return (x2, y2)


def psi_H_to_E(P, p, a, b):
    x, y = P
    D = (a * x - b * y) % p
    if D == 0:
        return None
    invD = pow(D, -1, p)
    u = (a * b % p) * ((a * y - b * x) % p) % p * invD % p
    v = (a * b % p) * ((a * a - b * b) % p) % p * invD % p
    return (u, v)


def psi_E_to_H(Q, p, a, b):
    u, v = Q
    invv = pow(v, -1, p)
    x = (b * ((u + a * a) % p)) % p * invv % p
    y = (a * ((u + b * b) % p)) % p * invv % p
    return (x, y)


def weier_add(P, Q, p, A, B):
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + 2 * A * u1 + B) % p) * pow((2 * v1) % p, -1, p) % p
    else:
        lam = ((v2 - v1) % p) * pow((u2 - u1) % p, -1, p) % p
    u3 = (lam * lam - A - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def weier_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def weier_mul_unreduced(k, P, p, A, B):
    if k < 0:
        P = weier_neg(P, p)
        k = -k
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = weier_add(R, Q, p, A, B)
        Q = weier_add(Q, Q, p, A, B)
        n >>= 1
    return R


def bsgs_weier(target, base, order, p, A, B):
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = weier_add(cur, base, p, A, B)
    step = weier_mul_unreduced(m, base, p, A, B)
    negstep = weier_neg(step, p)
    gamma = target
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % order
        gamma = weier_add(gamma, negstep, p, A, B)
    return None


def bsgs_huff(target, base, order, p, a, b):
    m = math.isqrt(order) + 1
    table = {}
    cur = (0, 0)
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = huff_add(cur, base, p, a, b)
    step = huff_mul_unreduced(m, base, p, a, b)
    if step is None:
        return None
    negstep = huff_neg(step, p)
    gamma = target
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % order
        gamma = huff_add(gamma, negstep, p, a, b)
        if gamma is None:
            return None
    return None


def analyze_curve(p, a, b, r, sq):
    out = {}
    violations = 0
    A = (a * a + b * b) % p
    B = (a * a % p) * (b * b % p) % p
    # Discriminant identity (also checked in Lean)
    if (16 * B * B % p) * ((A * A - 4 * B) % p) % p != (
            16 * pow(a, 4, p) * pow(b, 4, p) * pow((a * a - b * b) % p, 2, p)) % p:
        violations += 1

    H_pts = enumerate_huff(p, a, b, sq)
    dbl_checked = 0
    dbl_ok = 0
    for P in H_pts:
        x, y = P
        Dx = ((1 + x * x) * (1 - y * y)) % p
        Dy = ((1 - x * x) * (1 + y * y)) % p
        D = (a * x - b * y) % p
        if Dx == 0 or Dy == 0 or D == 0:
            continue
        P2 = huff_double(P, p)
        if P2 is None:
            continue
        x2, y2 = P2
        D2 = (a * x2 - b * y2) % p
        if D2 == 0:
            continue
        dbl_checked += 1
        psiP = psi_H_to_E(P, p, a, b)
        psiP2 = psi_H_to_E(P2, p, a, b)
        if psiP is None or psiP2 is None:
            violations += 1
            continue
        W2 = weier_add(psiP, psiP, p, A, B)
        if (psiP2 == W2
                and (a * x2 * (y2 * y2 - 1) - b * y2 * (x2 * x2 - 1)) % p == 0):
            dbl_ok += 1
        else:
            violations += 1

    # Find deterministic generator GE of E(F_p)[r] via cofactor 8
    rng = random.Random(856200 + p)
    GE = None
    for _ in range(500):
        u = rng.randrange(0, p)
        rhs = (u * ((u + a * a) % p) % p * ((u + b * b) % p)) % p
        if rhs not in sq:
            continue
        v = sq[rhs]
        if v != 0 and rng.getrandbits(1):
            v = p - v
        cand = weier_mul_unreduced(8, (u, v), p, A, B)
        if cand is not None and weier_mul_unreduced(r, cand, p, A, B) is None:
            GE = cand
            break
    if GE is None:
        violations += 1
        return out, violations
    order_GE_ok = (
        weier_mul_unreduced(r, GE, p, A, B) is None
        and weier_mul_unreduced(r - 1, GE, p, A, B) == weier_neg(GE, p)
    )
    GH = psi_E_to_H(GE, p, a, b)
    order_GH_ok = (
        huff_mul_unreduced(r, GH, p, a, b) == (0, 0)
        and huff_mul_unreduced(r - 1, GH, p, a, b) == huff_neg(GH, p)
    )
    if not (order_GE_ok and order_GH_ok):
        violations += 1
    if psi_H_to_E(GH, p, a, b) != GE:
        violations += 1

    # Enumerate H[r] (nonzero multiples of GH)
    H_sub = []
    curE = None
    for k in range(1, r):
        curE = weier_add(curE, GE, p, A, B)
        Hk = psi_E_to_H(curE, p, a, b)
        if (a * Hk[0] * (Hk[1] * Hk[1] - 1) - b * Hk[1] * (Hk[0] * Hk[0] - 1)) % p != 0:
            violations += 1
        H_sub.append(Hk)
    if len(set(H_sub)) != r - 1:
        violations += 1

    hom_ok = 0
    hom_checked = 0
    prng = random.Random(856210 + p)
    attempts = 0
    while hom_checked < 300 and attempts < 20000:
        attempts += 1
        P = H_sub[prng.randrange(len(H_sub))]
        Q = H_sub[prng.randrange(len(H_sub))]
        R_H = huff_add(P, Q, p, a, b)
        if R_H is None:
            continue
        psiP = psi_H_to_E(P, p, a, b)
        psiQ = psi_H_to_E(Q, p, a, b)
        R_E = weier_add(psiP, psiQ, p, A, B)
        if R_E is None:
            continue
        psiR = psi_H_to_E(R_H, p, a, b)
        if psiR is None:
            continue
        hom_checked += 1
        if psiR == R_E:
            hom_ok += 1
        else:
            violations += 1
    if hom_checked != 300 or hom_ok != 300:
        violations += 1

    transfers_ok = 0
    krng = random.Random(856220 + p)
    for _ in range(30):
        k_true = krng.randrange(1, r)
        QE = weier_mul_unreduced(k_true, GE, p, A, B)
        QH = huff_mul_unreduced(k_true, GH, p, a, b)
        kE = bsgs_weier(QE, GE, r, p, A, B)
        kH = bsgs_huff(QH, GH, r, p, a, b)
        if (kE == k_true and kH == k_true
                and psi_H_to_E(QH, p, a, b) == QE
                and weier_mul_unreduced(kE, GE, p, A, B) == QE
                and huff_mul_unreduced(kH, GH, p, a, b) == QH):
            transfers_ok += 1
        else:
            violations += 1

    prefix = f"p{p}"
    out[f"{prefix}_H_affine_points"] = len(H_pts)
    out[f"{prefix}_doublings_checked"] = dbl_checked
    out[f"{prefix}_doublings_compat_ok"] = dbl_ok
    out[f"{prefix}_order_GE_ok"] = 1 if order_GE_ok else 0
    out[f"{prefix}_order_GH_ok"] = 1 if order_GH_ok else 0
    out[f"{prefix}_hom_pairs_checked"] = hom_checked
    out[f"{prefix}_hom_pairs_ok"] = hom_ok
    out[f"{prefix}_bsgs_transfers_checked"] = 30
    out[f"{prefix}_bsgs_transfers_ok"] = transfers_ok
    out[f"{prefix}_GE_u"] = GE[0]
    out[f"{prefix}_GE_v"] = GE[1]
    out[f"{prefix}_GH_x"] = GH[0]
    out[f"{prefix}_GH_y"] = GH[1]
    return out, violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8562",
        "theorem": "ECDLP.R1029.H3",
        "no_security_claim": True,
    }
    violations = 0
    total_dbl = 0
    total_dbl_ok = 0
    total_hom = 0
    total_hom_ok = 0
    total_transfers = 0
    total_transfers_ok = 0
    all_orders_ok = True
    for p, a, b, r in CURVES:
        sq = sqrt_table(p)
        sub, v = analyze_curve(p, a, b, r, sq)
        out.update(sub)
        violations += v
        total_dbl += sub.get(f"p{p}_doublings_checked", 0)
        total_dbl_ok += sub.get(f"p{p}_doublings_compat_ok", 0)
        total_hom += sub.get(f"p{p}_hom_pairs_checked", 0)
        total_hom_ok += sub.get(f"p{p}_hom_pairs_ok", 0)
        total_transfers += sub.get(f"p{p}_bsgs_transfers_checked", 0)
        total_transfers_ok += sub.get(f"p{p}_bsgs_transfers_ok", 0)
        all_orders_ok = all_orders_ok and bool(sub.get(f"p{p}_order_GE_ok", 0)) and bool(sub.get(f"p{p}_order_GH_ok", 0))
    out["total_doublings_checked"] = total_dbl
    out["total_doublings_compat_ok"] = total_dbl_ok
    out["total_hom_pairs_checked"] = total_hom
    out["total_hom_pairs_ok"] = total_hom_ok
    out["total_bsgs_transfers_checked"] = total_transfers
    out["total_bsgs_transfers_ok"] = total_transfers_ok
    out["all_curves_unreduced_order_ok"] = all_orders_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_dbl == 7152
        and total_dbl_ok == 7152
        and total_hom == 900
        and total_hom_ok == 900
        and total_transfers == 90
        and total_transfers_ok == 90
        and all_orders_ok
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8562 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
