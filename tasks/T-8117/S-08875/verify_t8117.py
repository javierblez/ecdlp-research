#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8117 (ECDLP.R384J0.H1):
D-type (BN254, b=3, xi=9+u) and M-type (BLS12-381, b=4, xi=1+u) sextic twist embeddings.

Implements exact F_{p^2} = F_p[u]/(u^2 + 1) and F_{p^12} = F_{p^2}[w]/(w^6 - xi)
tower arithmetic from scratch (zero external dependencies) and verifies:
  1. Irreducibility of u^2 + 1 over F_p (p = 3 mod 4) and w^6 - xi over F_{p^2}
     (xi is neither a square nor a cube in F_{p^2}).
  2. Dynamic cofactor-cleared prime-order G2 generator Q on E'_D(F_{p^2}) for BN254
     and E'_M(F_{p^2}) for BLS12-381, certified via unreduced [r]Q = O and [r-1]Q = -Q.
  3. 15/15 D-type embeddings psi_D(x', y') = (x'*w^2, y'*w^3) on BN254 and
     15/15 M-type embeddings psi_M(x', y') = (x'*u_t^2, y'*u_t^3) (u_t = w^{-1})
     on BLS12-381:
       - exact H1 polynomial identity modulo w^6 - xi / u_t^6*xi - 1,
       - exact curve membership in E(F_{p^12}) : y^2 = x^3 + b,
       - group homomorphism psi(P + Q) == psi(P) + psi(Q) and psi([2]P) == [2]psi(P),
       - exact inverse round-trip psi^{-1}(psi(P)) == P,
       - unreduced [r]psi(Q) = O in E(F_{p^12}).
"""
import json


# ---- F_{p^2} = F_p[u] / (u^2 + 1) ----
def fp2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_neg(a, p):
    return ((-a[0]) % p, (-a[1]) % p)


def fp2_mul(a, b, p):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_inv(a, p):
    norm = (a[0] * a[0] + a[1] * a[1]) % p
    inv_n = pow(norm, -1, p)
    return ((a[0] * inv_n) % p, (-a[1] * inv_n) % p)


def fp2_pow(a, e, p):
    res = (1, 0)
    cur = a
    while e > 0:
        if e & 1:
            res = fp2_mul(res, cur, p)
        cur = fp2_mul(cur, cur, p)
        e >>= 1
    return res


def fp2_sqrt(a, p):
    """Square root in F_{p^2} for p = 3 (mod 4), returning None if non-square."""
    if a == (0, 0):
        return (0, 0)
    # Check Euler criterion in F_{p^2}: a^((p^2-1)/2) == 1
    # Using norm N(a) = a0^2 + a1^2: a is square in F_{p^2} iff N(a) is square in F_p
    a0, a1 = a
    norm = (a0 * a0 + a1 * a1) % p
    delta = pow(norm, (p + 1) // 4, p)
    if (delta * delta) % p != norm:
        return None
    inv2 = (p + 1) // 2
    for sign in (1, -1):
        cand_x2 = ((a0 + sign * delta) * inv2) % p
        x = pow(cand_x2, (p + 1) // 4, p)
        if (x * x) % p == cand_x2:
            if x == 0:
                cand_y2 = (-a0) % p
                y = pow(cand_y2, (p + 1) // 4, p)
                if (y * y) % p == cand_y2 and fp2_mul((0, y), (0, y), p) == a:
                    return (0, y)
            else:
                y = (a1 * pow((2 * x) % p, -1, p)) % p
                if fp2_mul((x, y), (x, y), p) == a:
                    return (x, y)
    return None


# ---- F_{p^12} = F_{p^2}[w] / (w^6 - xi) ----
# Represented as 6-tuple of F_{p^2} elements (c0, c1, c2, c3, c4, c5)
FP12_ZERO = ((0, 0),) * 6
FP12_ONE = ((1, 0),) + ((0, 0),) * 5


def fp12_from_fp2(c):
    return (c, (0, 0), (0, 0), (0, 0), (0, 0), (0, 0))


def fp12_add(a, b, p):
    return tuple(fp2_add(a[i], b[i], p) for i in range(6))


def fp12_sub(a, b, p):
    return tuple(fp2_sub(a[i], b[i], p) for i in range(6))


def fp12_neg(a, p):
    return tuple(fp2_neg(a[i], p) for i in range(6))


def fp12_mul(a, b, p, xi):
    c = [(0, 0)] * 11
    for i in range(6):
        ai = a[i]
        if ai == (0, 0):
            continue
        for j in range(6):
            bj = b[j]
            if bj == (0, 0):
                continue
            c[i + j] = fp2_add(c[i + j], fp2_mul(ai, bj, p), p)
    res = list(c[:6])
    for k in range(5):
        if c[6 + k] != (0, 0):
            res[k] = fp2_add(res[k], fp2_mul(xi, c[6 + k], p), p)
    return tuple(res)


def fp12_inv(a, p, xi):
    """Exact inverse in F_{p^2}[w]/(w^6 - xi) via 6x6 Gaussian elimination over F_{p^2}."""
    basis = [tuple((1, 0) if i == j else (0, 0) for i in range(6)) for j in range(6)]
    cols = [fp12_mul(a, ej, p, xi) for ej in basis]
    mat = [[cols[j][i] for j in range(6)] + [(1, 0) if i == 0 else (0, 0)] for i in range(6)]
    for col in range(6):
        piv = None
        for r in range(col, 6):
            if mat[r][col] != (0, 0):
                piv = r
                break
        if piv is None:
            raise ZeroDivisionError("Non-invertible F_{p^12} element")
        mat[col], mat[piv] = mat[piv], mat[col]
        invp = fp2_inv(mat[col][col], p)
        mat[col] = [fp2_mul(x, invp, p) for x in mat[col]]
        for r in range(6):
            if r != col and mat[r][col] != (0, 0):
                fac = mat[r][col]
                mat[r] = [fp2_sub(mat[r][k], fp2_mul(fac, mat[col][k], p), p) for k in range(7)]
    return tuple(mat[i][6] for i in range(6))


# ---- Elliptic Curve ops on E'(F_{p^2}) and E(F_{p^12}) ----
def ec_fp2_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_mul((3, 0), fp2_mul(x1, x1, p), p)
        den = fp2_mul((2, 0), y1, p)
        lam = fp2_mul(num, fp2_inv(den, p), p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p), p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p), y1, p)
    return (x3, y3)


def ec_fp2_mul_unreduced(k, P, p):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_fp2_add(res, cur, p)
        cur = ec_fp2_add(cur, cur, p)
        k >>= 1
    return res


def ec_fp12_add(P, Q, p, xi):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp12_add(y1, y2, p) == FP12_ZERO:
            return None
        three = fp12_from_fp2((3, 0))
        two = fp12_from_fp2((2, 0))
        num = fp12_mul(three, fp12_mul(x1, x1, p, xi), p, xi)
        den = fp12_mul(two, y1, p, xi)
        lam = fp12_mul(num, fp12_inv(den, p, xi), p, xi)
    else:
        lam = fp12_mul(fp12_sub(y2, y1, p), fp12_inv(fp12_sub(x2, x1, p), p, xi), p, xi)
    x3 = fp12_sub(fp12_sub(fp12_mul(lam, lam, p, xi), x1, p), x2, p)
    y3 = fp12_sub(fp12_mul(lam, fp12_sub(x1, x3, p), p, xi), y1, p)
    return (x3, y3)


def ec_fp12_mul_unreduced(k, P, p, xi):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_fp12_add(res, cur, p, xi)
        cur = ec_fp12_add(cur, cur, p, xi)
        k >>= 1
    return res


def find_g2_generator(p, r, b_twist, h2):
    """Deterministically find a prime-order-r point on y'^2 = x'^3 + b_twist over F_{p^2}."""
    for idx in range(1, 500):
        x = (idx, 1)
        rhs = fp2_add(fp2_mul(fp2_mul(x, x, p), x, p), b_twist, p)
        y = fp2_sqrt(rhs, p)
        if y is None:
            continue
        Q = ec_fp2_mul_unreduced(h2, (x, y), p)
        if Q is not None and ec_fp2_mul_unreduced(r, Q, p) is None:
            return Q
    raise RuntimeError("No G2 generator found")


def verify_twist_curve(name, twist_type, p, r, b, xi, h2):
    violations = 0
    b_fp2 = (b % p, 0)
    b_fp12 = fp12_from_fp2(b_fp2)

    # Check tower irreducibility: p = 3 mod 4, xi non-square and non-cube in F_{p^2}
    q2 = p * p - 1
    tower_irred_ok = (
        p % 4 == 3
        and fp2_pow(xi, q2 // 2, p) != (1, 0)
        and fp2_pow(xi, q2 // 3, p) != (1, 0)
    )
    if not tower_irred_ok:
        violations += 1

    # w = (0, 1, 0, 0, 0, 0) satisfies w^6 = xi
    w = ((0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0))
    w2 = ((0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0))
    w3 = ((0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0))
    # u_t = w^{-1} = w^5 / xi satisfies u_t^6 * xi = 1
    xi_inv = fp2_inv(xi, p)
    u_t = ((0, 0), (0, 0), (0, 0), (0, 0), (0, 0), xi_inv)
    u_t2 = fp12_mul(u_t, u_t, p, xi)
    u_t3 = fp12_mul(u_t2, u_t, p, xi)

    w6 = fp12_mul(w3, w3, p, xi)
    u6_xi = fp12_mul(fp12_mul(u_t3, u_t3, p, xi), fp12_from_fp2(xi), p, xi)
    wu_one = (fp12_mul(w, u_t, p, xi) == FP12_ONE)
    rel_ok = (w6 == fp12_from_fp2(xi) and u6_xi == FP12_ONE and wu_one)
    if not rel_ok:
        violations += 1

    if twist_type == "D":
        b_twist = fp2_mul(b_fp2, xi_inv, p)  # b / xi
        t2, t3 = w2, w3
        inv_t2, inv_t3 = u_t2, u_t3
    else:
        b_twist = fp2_mul(b_fp2, xi, p)  # b * xi
        t2, t3 = u_t2, u_t3
        inv_t2, inv_t3 = w2, w3

    def embed(P):
        if P is None:
            return None
        return (
            fp12_mul(fp12_from_fp2(P[0]), t2, p, xi),
            fp12_mul(fp12_from_fp2(P[1]), t3, p, xi),
        )

    def unembed(P12):
        if P12 is None:
            return None
        x_back = fp12_mul(P12[0], inv_t2, p, xi)
        y_back = fp12_mul(P12[1], inv_t3, p, xi)
        if any(x_back[i] != (0, 0) or y_back[i] != (0, 0) for i in range(1, 6)):
            return None
        return (x_back[0], y_back[0])

    # Derive G2 generator Q and certify exact order r (unreduced)
    Q = find_g2_generator(p, r, b_twist, h2)
    rQ_O = (ec_fp2_mul_unreduced(r, Q, p) is None)
    rm1Q_negQ = (ec_fp2_mul_unreduced(r - 1, Q, p) == (Q[0], fp2_neg(Q[1], p)))
    if not (rQ_O and rm1Q_negQ):
        violations += 1

    # Generate 15 points on E'(F_{p^2}) and test embedding, H1 identity, homomorphism, inverse
    pts = []
    cur = Q
    for _ in range(15):
        pts.append(cur)
        cur = ec_fp2_add(cur, Q, p)

    embed_on_E_ok = 0
    h1_id_ok = 0
    hom_add_ok = 0
    hom_dbl_ok = 0
    roundtrip_ok = 0

    for i, P in enumerate(pts):
        xp, yp = P
        # Check twist equation
        yp2 = fp2_mul(yp, yp, p)
        xp3 = fp2_mul(fp2_mul(xp, xp, p), xp, p)
        if twist_type == "D":
            # xi * y'^2 == xi * x'^3 + b
            twist_eq_ok = (fp2_mul(xi, yp2, p) == fp2_add(fp2_mul(xi, xp3, p), b_fp2, p))
        else:
            # y'^2 == x'^3 + b * xi
            twist_eq_ok = (yp2 == fp2_add(xp3, fp2_mul(b_fp2, xi, p), p))

        E_pt = embed(P)
        ex, ey = E_pt
        ey2 = fp12_mul(ey, ey, p, xi)
        ex3_b = fp12_add(fp12_mul(fp12_mul(ex, ex, p, xi), ex, p, xi), b_fp12, p)
        on_E = (ey2 == ex3_b)
        if on_E:
            embed_on_E_ok += 1
        else:
            violations += 1

        # Verify H1 identity RHS == LHS in F_{p^12}
        lhs = fp12_sub(ey2, ex3_b, p)
        if twist_type == "D":
            term1 = fp12_mul(
                fp12_from_fp2(fp2_sub(yp2, xp3, p)),
                fp12_sub(w6, fp12_from_fp2(xi), p),
                p,
                xi,
            )
            term2 = fp12_from_fp2(
                fp2_sub(fp2_mul(xi, yp2, p), fp2_add(fp2_mul(xi, xp3, p), b_fp2, p), p)
            )
            rhs = fp12_add(term1, term2, p)
        else:
            u6 = fp12_mul(u_t3, u_t3, p, xi)
            term1 = fp12_mul(
                u6,
                fp12_from_fp2(fp2_sub(yp2, fp2_add(xp3, fp2_mul(b_fp2, xi, p), p), p)),
                p,
                xi,
            )
            term2 = fp12_mul(b_fp12, fp12_sub(u6_xi, FP12_ONE, p), p, xi)
            rhs = fp12_add(term1, term2, p)
        if twist_eq_ok and lhs == rhs == FP12_ZERO:
            h1_id_ok += 1
        else:
            violations += 1

        # Homomorphism checks: psi(P + Q_other) == psi(P) + psi(Q_other), psi(2P) == 2*psi(P)
        P2 = pts[(i + 3) % len(pts)]
        if embed(ec_fp2_add(P, P2, p)) == ec_fp12_add(E_pt, embed(P2), p, xi):
            hom_add_ok += 1
        else:
            violations += 1

        if embed(ec_fp2_add(P, P, p)) == ec_fp12_add(E_pt, E_pt, p, xi):
            hom_dbl_ok += 1
        else:
            violations += 1

        # Inverse round-trip
        if unembed(E_pt) == P:
            roundtrip_ok += 1
        else:
            violations += 1

    # Also verify unreduced [r]psi(Q) == O directly in E(F_{p^12})
    psi_Q = embed(Q)
    r_psiQ_O = (ec_fp12_mul_unreduced(r, psi_Q, p, xi) is None)
    if not r_psiQ_O:
        violations += 1

    return {
        f"{name}_tower_irred_ok": tower_irred_ok,
        f"{name}_tower_rel_ok": rel_ok,
        f"{name}_g2_unreduced_rQ_O": rQ_O,
        f"{name}_g2_rm1Q_negQ": rm1Q_negQ,
        f"{name}_points_tested": len(pts),
        f"{name}_embed_on_E_ok": embed_on_E_ok,
        f"{name}_h1_id_ok": h1_id_ok,
        f"{name}_hom_add_ok": hom_add_ok,
        f"{name}_hom_dbl_ok": hom_dbl_ok,
        f"{name}_roundtrip_ok": roundtrip_ok,
        f"{name}_fp12_unreduced_r_psiQ_O": r_psiQ_O,
    }, violations


def main():
    # BN254 (D-type): b = 3, xi = 9 + u
    z_bn = 4965661367192848881
    p_bn = 36 * z_bn**4 + 36 * z_bn**3 + 24 * z_bn**2 + 6 * z_bn + 1
    r_bn = 36 * z_bn**4 + 36 * z_bn**3 + 18 * z_bn**2 + 6 * z_bn + 1
    h2_bn = 2 * p_bn - r_bn
    bn_res, bn_v = verify_twist_curve("bn254", "D", p_bn, r_bn, 3, (9, 1), h2_bn)

    # BLS12-381 (M-type): b = 4, xi = 1 + u
    z_bls = -0xD201000000010000
    p_bls = ((z_bls - 1) ** 2 * (z_bls**4 - z_bls**2 + 1)) // 3 + z_bls
    r_bls = z_bls**4 - z_bls**2 + 1
    h2_bls = (
        z_bls**8
        - 4 * z_bls**7
        + 5 * z_bls**6
        - 4 * z_bls**4
        + 6 * z_bls**3
        - 4 * z_bls**2
        - 4 * z_bls
        + 13
    ) // 9
    bls_res, bls_v = verify_twist_curve("bls12_381", "M", p_bls, r_bls, 4, (1, 1), h2_bls)

    violations = bn_v + bls_v
    out = {"task": "T-8117"}
    out.update(bn_res)
    out.update(bls_res)
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and bn_res["bn254_embed_on_E_ok"] == 15
        and bls_res["bls12_381_embed_on_E_ok"] == 15
    )

    print("T-8117 sextic twist embedding verifier: BN254 (D-type) & BLS12-381 (M-type).")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
