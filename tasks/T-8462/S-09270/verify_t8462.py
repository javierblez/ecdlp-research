#!/usr/bin/env python3
"""
T-8462 Verifier: Vieta Biquadratic `xADD` Identities (ECDLP.R373.H2) &
RFC 7748 Projective Differential Addition over p in {1009, 2029, 2^255 - 19}.

Checks:
  1. Curve25519 (p = 2^255 - 19, A = 486662, B = 1) basepoint certification
     via unreduced binary ladder: [L]G == O and [L - 1]G == -G.
  2. Across 100 deterministic distinct-x point pairs per prime (300 total >= 200),
     using nontrivial projective coordinates (Z_P, Z_Q, Z_-) != 1:
       (a) H2 sum identity: s_+ + s_- == 2*(xP + xQ)*(xP*xQ + 1) + 4*A*xP*xQ (mod p);
       (b) H2 product identity: s_+ * s_- == (xP*xQ - 1)^2 * (xP - xQ)^2 (mod p);
       (c) Projective xADD(P, Q, P - Q) matches affine x(P + Q) identically;
       (d) Symmetry xADD(P, Q, P - Q) == xADD(Q, P, P - Q) and tri-projective homogeneity.
  3. 10 iterated 32-step differential-addition chains (computing [2]P, [3]P, ..., [33]P
     purely via xDBL + xADD) on Curve25519 matching affine scalar multiplication.
"""

import hashlib
import json

P25519 = (1 << 255) - 19
A_C25519 = 486662
A24_C25519 = 121666
B_C25519 = 1
L_C25519 = (1 << 252) + 27742317777372353535851937790883648493
GX_C25519 = 9

PAIRS_PER_PRIME = 100
CHAIN_COUNT = 10
CHAIN_STEPS = 32
SEED_TAG = b"T-8462-montgomery-xadd-v1"


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    if p % 8 == 5:
        r = pow(a, (p + 3) // 8, p)
        if (r * r) % p == a:
            return r
        sqrt_m1 = pow(2, (p - 1) // 4, p)
        r = (r * sqrt_m1) % p
        return r if (r * r) % p == a else None
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def on_montgomery(pt, A, B, p):
    if pt is None:
        return True
    x, y = pt
    return (B * y * y - (x * x * x + A * x * x + x)) % p == 0


def mont_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def mont_add_affine(p1, p2, A, B, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + 1) * pow((2 * B * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mont_mul_unreduced(k, pt, A, B, p):
    if k == 0 or pt is None:
        return None
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = mont_add_affine(res, cur, A, B, p)
        cur = mont_add_affine(cur, cur, A, B, p)
        k >>= 1
    return res


def mont_xdbl(X, Z, a24, p):
    u = (X + Z) % p
    v = (X - Z) % p
    U = (u * u) % p
    V = (v * v) % p
    E = (U - V) % p
    return (U * V) % p, (E * (V + a24 * E)) % p


def mont_xadd(XP, ZP, XQ, ZQ, Xm, Zm, p):
    """RFC 7748 projective differential addition xADD."""
    DA = ((XQ - ZQ) * (XP + ZP)) % p
    CB = ((XQ + ZQ) * (XP - ZP)) % p
    Xplus = (Zm * pow((DA + CB) % p, 2, p)) % p
    Zplus = (Xm * pow((DA - CB) % p, 2, p)) % p
    return Xplus, Zplus


def sample_point_pairs(count, A, B, p, tag):
    """Sample `count` pairs (P, Q) with xP != xQ and x(P-Q) != 0 so xADD is non-degenerate."""
    pairs = []
    ctr = 0
    inv_B = pow(B, -1, p)

    def next_pt():
        nonlocal ctr
        while True:
            h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
            ctr += 1
            x = int.from_bytes(h, "big") % p
            if x == 0:
                continue
            rhs = ((pow(x, 3, p) + A * x * x + x) * inv_B) % p
            y = sqrt_mod(rhs, p)
            if y is not None and y != 0:
                if (h[0] & 1) == 1:
                    y = (-y) % p
                return (x, y)

    while len(pairs) < count:
        P = next_pt()
        Q = next_pt()
        if P[0] == Q[0]:
            continue
        diff = mont_add_affine(P, mont_neg(Q, p), A, B, p)
        if diff is None or diff[0] == 0:
            continue
        pairs.append((P, Q, diff))
    return pairs


def det_nonzero_scalars(count, p, tag):
    out = []
    ctr = 0
    while len(out) < count:
        h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        v = int.from_bytes(h, "big") % p
        if v != 0:
            out.append(v)
    return out


def main():
    violations = 0

    # Certify Curve25519 basepoint u = 9 and subgroup order L_C25519
    gy = sqrt_mod((pow(GX_C25519, 3, P25519) + A_C25519 * GX_C25519 * GX_C25519 + GX_C25519) % P25519, P25519)
    if gy is not None and (gy & 1):
        gy = P25519 - gy
    G_c25519 = (GX_C25519, gy)
    c25519_g_on_curve = on_montgomery(G_c25519, A_C25519, B_C25519, P25519)
    c25519_order_LG_O = (mont_mul_unreduced(L_C25519, G_c25519, A_C25519, B_C25519, P25519) is None)
    c25519_order_Lm1G_negG = (
        mont_mul_unreduced(L_C25519 - 1, G_c25519, A_C25519, B_C25519, P25519)
        == mont_neg(G_c25519, P25519)
    )
    for ok in (c25519_g_on_curve, c25519_order_LG_O, c25519_order_Lm1G_negG):
        if not ok:
            violations += 1

    out = {
        "task": "T-8462",
        "theorem": "ECDLP.R373.H2",
        "A": A_C25519,
        "B": B_C25519,
        "c25519_g_on_curve": c25519_g_on_curve,
        "c25519_order_LG_O": c25519_order_LG_O,
        "c25519_order_Lm1G_negG": c25519_order_Lm1G_negG,
    }

    total_pairs = 0
    total_h2_sum_ok = 0
    total_h2_prod_ok = 0
    total_xadd_match_ok = 0
    total_sym_homog_ok = 0

    for p, label in ((1009, "p1009"), (2029, "p2029"), (P25519, "c25519")):
        A = A_C25519 % p
        B = B_C25519 % p
        pairs = sample_point_pairs(PAIRS_PER_PRIME, A, B, p, SEED_TAG + label.encode())
        zps = det_nonzero_scalars(PAIRS_PER_PRIME, p, SEED_TAG + f"-zp-{label}".encode())
        zqs = det_nonzero_scalars(PAIRS_PER_PRIME, p, SEED_TAG + f"-zq-{label}".encode())
        zms = det_nonzero_scalars(PAIRS_PER_PRIME, p, SEED_TAG + f"-zm-{label}".encode())
        ts = det_nonzero_scalars(3 * PAIRS_PER_PRIME, p, SEED_TAG + f"-t-{label}".encode())

        sum_ok = 0
        prod_ok = 0
        match_ok = 0
        sym_hom_ok = 0

        for idx, ((P, Q, diff), ZP, ZQ, Zm) in enumerate(zip(pairs, zps, zqs, zms)):
            total_pairs += 1
            xP, yP = P
            xQ, yQ = Q
            dx = (xP - xQ) % p
            dx2 = (dx * dx) % p

            sPlus = (B * pow((yP - yQ) % p, 2, p) - (A + xP + xQ) * dx2) % p
            sMinus = (B * pow((yP + yQ) % p, 2, p) - (A + xP + xQ) * dx2) % p

            # (a) H2 sum identity
            rhs_sum = (2 * (xP + xQ) * (xP * xQ + 1) + 4 * A * xP * xQ) % p
            if (sPlus + sMinus) % p == rhs_sum:
                sum_ok += 1
                total_h2_sum_ok += 1
            else:
                violations += 1

            # (b) H2 product identity
            rhs_prod = (pow((xP * xQ - 1) % p, 2, p) * dx2) % p
            if (sPlus * sMinus) % p == rhs_prod:
                prod_ok += 1
                total_h2_prod_ok += 1
            else:
                violations += 1

            # (c) Projective xADD vs affine P + Q
            XP = (xP * ZP) % p
            XQ = (xQ * ZQ) % p
            Xm = (diff[0] * Zm) % p
            Xplus, Zplus = mont_xadd(XP, ZP, XQ, ZQ, Xm, Zm, p)
            aff_sum = mont_add_affine(P, Q, A, B, p)
            x_from_xadd = (Xplus * pow(Zplus, -1, p)) % p if Zplus != 0 else None
            if aff_sum is not None and x_from_xadd == aff_sum[0] and on_montgomery(aff_sum, A, B, p):
                match_ok += 1
                total_xadd_match_ok += 1
            else:
                violations += 1

            # (d) Exact symmetry & tri-projective scaling homogeneity
            Xs, Zs = mont_xadd(XQ, ZQ, XP, ZP, Xm, Zm, p)
            t1, t2, t3 = ts[3 * idx], ts[3 * idx + 1], ts[3 * idx + 2]
            Xh, Zh = mont_xadd(
                (t1 * XP) % p, (t1 * ZP) % p,
                (t2 * XQ) % p, (t2 * ZQ) % p,
                (t3 * Xm) % p, (t3 * Zm) % p,
                p,
            )
            scale = (t1 * t1 % p) * (t2 * t2 % p) % p * t3 % p
            if (Xs, Zs) == (Xplus, Zplus) and Xh == (scale * Xplus) % p and Zh == (scale * Zplus) % p:
                sym_hom_ok += 1
                total_sym_homog_ok += 1
            else:
                violations += 1

        out[f"{label}_pairs"] = len(pairs)
        out[f"{label}_h2_sum_ok"] = sum_ok
        out[f"{label}_h2_prod_ok"] = prod_ok
        out[f"{label}_xadd_match_ok"] = match_ok
        out[f"{label}_sym_homog_ok"] = sym_hom_ok

    # 3. 10 iterated 32-step differential-addition chains on Curve25519
    chain_pairs = sample_point_pairs(CHAIN_COUNT, A_C25519, B_C25519, P25519, SEED_TAG + b"-chains")
    chains_ok = 0
    for P, _, _ in chain_pairs:
        X1, Z1 = P[0], 1
        X2, Z2 = mont_xdbl(X1, Z1, A24_C25519, P25519)
        prev_X, prev_Z = X1, Z1
        cur_X, cur_Z = X2, Z2
        aff_cur = mont_add_affine(P, P, A_C25519, B_C25519, P25519)
        ok_chain = True
        for _ in range(CHAIN_STEPS):
            # Step from ([m]P, [m-1]P) to ([m+1]P, [m]P) via xADD with diff P
            nxt_X, nxt_Z = mont_xadd(cur_X, cur_Z, X1, Z1, prev_X, prev_Z, P25519)
            aff_cur = mont_add_affine(aff_cur, P, A_C25519, B_C25519, P25519)
            if aff_cur is None or nxt_Z == 0 or (nxt_X * pow(nxt_Z, -1, P25519)) % P25519 != aff_cur[0]:
                ok_chain = False
                break
            prev_X, prev_Z = cur_X, cur_Z
            cur_X, cur_Z = nxt_X, nxt_Z
        if ok_chain:
            chains_ok += 1
        else:
            violations += 1

    out["c25519_chains_total"] = CHAIN_COUNT
    out["c25519_chains_ok"] = chains_ok
    out["c25519_chain_steps"] = CHAIN_STEPS
    out["total_pairs"] = total_pairs
    out["total_h2_sum_ok"] = total_h2_sum_ok
    out["total_h2_prod_ok"] = total_h2_prod_ok
    out["total_xadd_match_ok"] = total_xadd_match_ok
    out["total_sym_homog_ok"] = total_sym_homog_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_h2_sum_ok == total_pairs
        and total_h2_prod_ok == total_pairs
        and total_xadd_match_ok == total_pairs
        and total_sym_homog_ok == total_pairs
        and chains_ok == CHAIN_COUNT
    )

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
