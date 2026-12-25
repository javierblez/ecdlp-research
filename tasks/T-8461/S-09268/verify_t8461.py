#!/usr/bin/env python3
"""
T-8461 Verifier: RFC 7748 Montgomery `xDBL` Projective Identity (ECDLP.R373.H1)
over p in {1009, 2029, 2^255 - 19} with A = 486662, a24 = 121666, B = 1.

Checks:
  1. Exact constant identity 4 * a24 - 2 == A over Z and mod p for all 3 primes.
  2. Curve25519 (p = 2^255 - 19, A = 486662, B = 1) basepoint certification:
     u = 9 on curve, unreduced binary ladder [L]G == O and [L - 1]G == -G.
  3. Across 100 deterministic non-2-torsion points per prime (300 total >= 200),
     using nontrivial projective scaling Z != 1:
       (a) affine tangent doubling numerator == (x^2 - 1)^2 (mod p);
       (b) projective U*V == (X^2 - Z^2)^2 and E*(V + a24*E) == 4*X*Z*(X^2 + A*X*Z + Z^2);
       (c) projective xDBL(X, Z) matches affine Montgomery doubling x([2]P) identically;
       (d) scaling homogeneity xDBL(t*X, t*Z) == (t^4 * X2, t^4 * Z2).
  4. 10 iterated 8-step [2^8]P doubling chains on Curve25519 matching affine doubling.
"""

import hashlib
import json

P25519 = (1 << 255) - 19
A_C25519 = 486662
A24_C25519 = 121666
B_C25519 = 1
L_C25519 = (1 << 252) + 27742317777372353535851937790883648493
GX_C25519 = 9

PRIMES = (1009, 2029, P25519)
SAMPLES_PER_PRIME = 100
CHAIN_COUNT = 10
CHAIN_STEPS = 8
SEED_TAG = b"T-8461-montgomery-xdbl-v1"


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    if p % 8 == 5:
        # Atkin fast square root for p = 5 mod 8 (e.g. p = 2^255 - 19)
        r = pow(a, (p + 3) // 8, p)
        if (r * r) % p == a:
            return r
        sqrt_m1 = pow(2, (p - 1) // 4, p)
        r = (r * sqrt_m1) % p
        return r if (r * r) % p == a else None
    # General Tonelli-Shanks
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
    """Exact affine group law on Montgomery curve B*y^2 = x^3 + A*x^2 + x."""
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
    """Unreduced binary double-and-add on B*y^2 = x^3 + A*x^2 + x."""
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
    """RFC 7748 projective Montgomery xDBL for A = 4 * a24 - 2."""
    u = (X + Z) % p
    v = (X - Z) % p
    U = (u * u) % p
    V = (v * v) % p
    E = (U - V) % p
    X2 = (U * V) % p
    Z2 = (E * (V + a24 * E)) % p
    return X2, Z2, U, V, E


def sample_non_2torsion_points(count, A, B, p, tag):
    """Deterministically sample `count` distinct affine points with y != 0 (non-2-torsion)."""
    pts = []
    seen_x = set()
    ctr = 0
    inv_B = pow(B, -1, p)
    while len(pts) < count:
        h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        x = int.from_bytes(h, "big") % p
        if x == 0 or x in seen_x:
            continue
        rhs = ((pow(x, 3, p) + A * x * x + x) * inv_B) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            seen_x.add(x)
            pts.append((x, y))
    return pts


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

    const_a24_Z_ok = (4 * A24_C25519 - 2 == A_C25519)
    if not const_a24_Z_ok:
        violations += 1

    # Certify Curve25519 basepoint u = 9 and subgroup order L_C25519 via unreduced ladder
    gy_c25519 = sqrt_mod((pow(GX_C25519, 3, P25519) + A_C25519 * GX_C25519 * GX_C25519 + GX_C25519) % P25519, P25519)
    if gy_c25519 is not None and (gy_c25519 & 1):
        gy_c25519 = P25519 - gy_c25519
    G_c25519 = (GX_C25519, gy_c25519)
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
        "task": "T-8461",
        "theorem": "ECDLP.R373.H1",
        "A": A_C25519,
        "a24": A24_C25519,
        "const_a24_Z_ok": const_a24_Z_ok,
        "c25519_g_on_curve": c25519_g_on_curve,
        "c25519_order_LG_O": c25519_order_LG_O,
        "c25519_order_Lm1G_negG": c25519_order_Lm1G_negG,
    }

    total_pts = 0
    total_aff_num_ok = 0
    total_proj_id_ok = 0
    total_xdbl_match_ok = 0
    total_homog_ok = 0

    for p, label in ((1009, "p1009"), (2029, "p2029"), (P25519, "c25519")):
        A = A_C25519 % p
        a24 = A24_C25519 % p
        B = B_C25519 % p
        a24_mod_ok = ((4 * a24 - 2) % p == A)
        if not a24_mod_ok:
            violations += 1

        pts = sample_non_2torsion_points(SAMPLES_PER_PRIME, A, B, p, SEED_TAG + label.encode())
        zs = det_nonzero_scalars(SAMPLES_PER_PRIME, p, SEED_TAG + f"-z-{label}".encode())
        ts = det_nonzero_scalars(SAMPLES_PER_PRIME, p, SEED_TAG + f"-t-{label}".encode())

        aff_num_ok = 0
        proj_id_ok = 0
        xdbl_match_ok = 0
        homog_ok = 0

        for (x, y), Z, t in zip(pts, zs, ts):
            total_pts += 1
            if not on_montgomery((x, y), A, B, p):
                violations += 1
                continue

            # (a) Affine tangent doubling numerator == (x^2 - 1)^2
            lhs_aff = (pow(3 * x * x + 2 * A * x + 1, 2, p) - 4 * B * y * y * (A + 2 * x)) % p
            rhs_aff = pow((x * x - 1) % p, 2, p)
            if lhs_aff == rhs_aff:
                aff_num_ok += 1
                total_aff_num_ok += 1
            else:
                violations += 1

            # (b) Projective (X : Z) = (x * Z : Z) identities
            X = (x * Z) % p
            X2, Z2, U, V, E = mont_xdbl(X, Z, a24, p)
            uv_ok = (X2 == pow((X * X - Z * Z) % p, 2, p))
            ev_ok = (Z2 == (4 * X * Z * (X * X + A * X * Z + Z * Z)) % p)
            if uv_ok and ev_ok and Z2 != 0:
                proj_id_ok += 1
                total_proj_id_ok += 1
            else:
                violations += 1

            # (c) Agreement with affine Montgomery doubling [2]P
            p2_aff = mont_add_affine((x, y), (x, y), A, B, p)
            x2_from_xdbl = (X2 * pow(Z2, -1, p)) % p if Z2 != 0 else None
            if p2_aff is not None and x2_from_xdbl == p2_aff[0] and on_montgomery(p2_aff, A, B, p):
                xdbl_match_ok += 1
                total_xdbl_match_ok += 1
            else:
                violations += 1

            # (d) Degree-4 scaling homogeneity xDBL(t*X, t*Z) == (t^4*X2, t^4*Z2)
            Xt2, Zt2, _, _, _ = mont_xdbl((t * X) % p, (t * Z) % p, a24, p)
            t4 = pow(t, 4, p)
            if Xt2 == (t4 * X2) % p and Zt2 == (t4 * Z2) % p:
                homog_ok += 1
                total_homog_ok += 1
            else:
                violations += 1

        out[f"{label}_a24_mod_ok"] = a24_mod_ok
        out[f"{label}_samples"] = len(pts)
        out[f"{label}_aff_num_ok"] = aff_num_ok
        out[f"{label}_proj_id_ok"] = proj_id_ok
        out[f"{label}_xdbl_match_ok"] = xdbl_match_ok
        out[f"{label}_homog_ok"] = homog_ok

    # 4. 10 iterated 8-step [2^8]P doubling chains on Curve25519
    chain_pts = sample_non_2torsion_points(CHAIN_COUNT, A_C25519, B_C25519, P25519, SEED_TAG + b"-chains")
    chains_ok = 0
    for pt in chain_pts:
        X, Z = pt[0], 1
        cur_aff = pt
        ok_chain = True
        for _ in range(CHAIN_STEPS):
            X, Z, _, _, _ = mont_xdbl(X, Z, A24_C25519, P25519)
            cur_aff = mont_add_affine(cur_aff, cur_aff, A_C25519, B_C25519, P25519)
            if cur_aff is None or Z == 0 or (X * pow(Z, -1, P25519)) % P25519 != cur_aff[0]:
                ok_chain = False
                break
        if ok_chain:
            chains_ok += 1
        else:
            violations += 1

    out["c25519_chains_total"] = CHAIN_COUNT
    out["c25519_chains_ok"] = chains_ok
    out["c25519_chain_steps"] = CHAIN_STEPS
    out["total_points"] = total_pts
    out["total_aff_num_ok"] = total_aff_num_ok
    out["total_proj_id_ok"] = total_proj_id_ok
    out["total_xdbl_match_ok"] = total_xdbl_match_ok
    out["total_homog_ok"] = total_homog_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_aff_num_ok == total_pts
        and total_proj_id_ok == total_pts
        and total_xdbl_match_ok == total_pts
        and total_homog_ok == total_pts
        and chains_ok == CHAIN_COUNT
    )

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
