#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8293 (ECDLP.R397J0.H3):
T_2 identity (1 : 0), negation-inversion, squaring norm preservation, and
projective T_2 double-and-add exponentiation vs G_{Phi_6}(F_{p^12}).

Over prime p = 1000003 (F_{p^2} = F_p[u]/(u^2 + 1), F_{p^6} = F_{p^2}[t]/(t^3 - xi)
with xi = 1 + u non-square/non-cube, F_{p^12} = F_{p^6}[w]/(w^2 - t)):
  1. Certifies H3 algebraic identities (left identity (1:0), negation-inversion
     (N:D) * (-N:D) = (-(N^2 - t*D^2) : 0) ~ (1:0), and squaring norm
     preservation) on 30 deterministic projective T_2 elements;
  2. Certifies unreduced group exponent [Phi_6(p^2)] c ~ (1:0) and
     g^(Phi_6(p^2)) = 1 in G_{Phi_6}(F_{p^12}) (NO scalar reduction modulo order);
  3. Tests 30 deterministic random scalars k in [1, Phi_6(p^2) - 1] (plus
     boundary scalars 0, 1, 2, Phi_6(p^2) - 1, Phi_6(p^2)) comparing projective
     T_2 double-and-add exponentiation [k] c (decompressed) against full
     G_{Phi_6}(F_{p^12}) exponentiation g^k (30/30 + 5/5 boundary).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json

P = 1000003
NUM_SCALARS = 30


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# ---- F_{p^2} = F_p[u] / (u^2 + 1) ----
FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)


def fp2_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def fp2_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def fp2_neg(x):
    return ((-x[0]) % P, (-x[1]) % P)


def fp2_mul(x, y):
    a0, a1 = x
    b0, b1 = y
    return ((a0 * b0 - a1 * b1) % P, (a0 * b1 + a1 * b0) % P)


def fp2_sq(x):
    return fp2_mul(x, x)


def fp2_inv(x):
    a0, a1 = x
    norm = (a0 * a0 + a1 * a1) % P
    inv_n = pow(norm, -1, P)
    return ((a0 * inv_n) % P, (-a1 * inv_n) % P)


def fp2_pow(x, e: int):
    res = FP2_ONE
    base = x
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_sq(base)
        e >>= 1
    return res


def fp2_scale(k: int, x):
    return ((k * x[0]) % P, (k * x[1]) % P)


# ---- F_{p^6} = F_{p^2}[t] / (t^3 - xi) ----
FP6_ZERO = (FP2_ZERO, FP2_ZERO, FP2_ZERO)
FP6_ONE = (FP2_ONE, FP2_ZERO, FP2_ZERO)


def fp6_add(x, y):
    return (fp2_add(x[0], y[0]), fp2_add(x[1], y[1]), fp2_add(x[2], y[2]))


def fp6_sub(x, y):
    return (fp2_sub(x[0], y[0]), fp2_sub(x[1], y[1]), fp2_sub(x[2], y[2]))


def fp6_neg(x):
    return (fp2_neg(x[0]), fp2_neg(x[1]), fp2_neg(x[2]))


def fp6_scale(k: int, x):
    return (fp2_scale(k, x[0]), fp2_scale(k, x[1]), fp2_scale(k, x[2]))


def fp6_mul(x, y, xi):
    a0, a1, a2 = x
    b0, b1, b2 = y
    c0 = fp2_add(
        fp2_mul(a0, b0),
        fp2_mul(xi, fp2_add(fp2_mul(a1, b2), fp2_mul(a2, b1))),
    )
    c1 = fp2_add(
        fp2_add(fp2_mul(a0, b1), fp2_mul(a1, b0)),
        fp2_mul(xi, fp2_mul(a2, b2)),
    )
    c2 = fp2_add(
        fp2_add(fp2_mul(a0, b2), fp2_mul(a1, b1)),
        fp2_mul(a2, b0),
    )
    return (c0, c1, c2)


def fp6_sq(x, xi):
    return fp6_mul(x, x, xi)


def fp6_inv(x, xi):
    a0, a1, a2 = x
    t0 = fp2_sub(fp2_sq(a0), fp2_mul(xi, fp2_mul(a1, a2)))
    t1 = fp2_sub(fp2_mul(xi, fp2_sq(a2)), fp2_mul(a0, a1))
    t2 = fp2_sub(fp2_sq(a1), fp2_mul(a0, a2))
    det = fp2_add(
        fp2_mul(a0, t0),
        fp2_mul(xi, fp2_add(fp2_mul(a2, t1), fp2_mul(a1, t2))),
    )
    inv_d = fp2_inv(det)
    return (fp2_mul(t0, inv_d), fp2_mul(t1, inv_d), fp2_mul(t2, inv_d))


def fp6_mul_t(x, xi):
    return (fp2_mul(xi, x[2]), x[0], x[1])


# ---- F_{p^12} = F_{p^6}[w] / (w^2 - t) ----
def fp12_mul(x, y, xi):
    a0, a1 = x
    b0, b1 = y
    c0 = fp6_add(fp6_mul(a0, b0, xi), fp6_mul_t(fp6_mul(a1, b1, xi), xi))
    c1 = fp6_add(fp6_mul(a0, b1, xi), fp6_mul(a1, b0, xi))
    return (c0, c1)


def fp12_pow_unreduced(x, e: int, xi):
    """Unreduced binary square-and-multiply in F_{p^12}."""
    res = (FP6_ONE, FP6_ZERO)
    base = x
    while e > 0:
        if e & 1:
            res = fp12_mul(res, base, xi)
        base = fp12_mul(base, base, xi)
        e >>= 1
    return res


def fp12_norm(x, xi):
    a, b = x
    return fp6_sub(fp6_sq(a, xi), fp6_mul_t(fp6_sq(b, xi), xi))


# ---- Projective T_2 operations ----
def t2_mul(p1, p2, xi):
    N1, D1 = p1
    N2, D2 = p2
    N3 = fp6_add(fp6_mul(N1, N2, xi), fp6_mul_t(fp6_mul(D1, D2, xi), xi))
    D3 = fp6_add(fp6_mul(N1, D2, xi), fp6_mul(D1, N2, xi))
    return (N3, D3)


def t2_sq(pt, xi):
    N, D = pt
    N2 = fp6_sq(N, xi)
    tD2 = fp6_mul_t(fp6_sq(D, xi), xi)
    return (fp6_add(N2, tD2), fp6_scale(2, fp6_mul(N, D, xi)))


def t2_norm(pt, xi):
    N, D = pt
    return fp6_sub(fp6_sq(N, xi), fp6_mul_t(fp6_sq(D, xi), xi))


def t2_exp_unreduced(pt, k: int, xi):
    """Unreduced projective T_2 double-and-add exponentiation (NO k %= order)."""
    acc = (FP6_ONE, FP6_ZERO)
    cur = pt
    while k > 0:
        if k & 1:
            acc = t2_mul(acc, cur, xi)
        cur = t2_sq(cur, xi)
        k >>= 1
    return acc


def t2_decompress_proj(pt, xi):
    N, D = pt
    N2 = fp6_sq(N, xi)
    tD2 = fp6_mul_t(fp6_sq(D, xi), xi)
    inv_den = fp6_inv(fp6_sub(N2, tD2), xi)
    a = fp6_mul(fp6_add(N2, tD2), inv_den, xi)
    b = fp6_mul(fp6_scale(2, fp6_mul(N, D, xi)), inv_den, xi)
    return (a, b)


def t2_compress(g, xi):
    a, b = g
    return fp6_mul(fp6_add(a, FP6_ONE), fp6_inv(b, xi), xi)


def det_fp2(label: str):
    h = hashlib.sha256(label.encode("ascii")).digest()
    x0 = int.from_bytes(h[:16], "big") % P
    x1 = int.from_bytes(h[16:], "big") % P
    if x0 == 0 and x1 == 0:
        x0 = 1
    return (x0, x1)


def det_fp6(label: str):
    return (det_fp2(label + ":0"), det_fp2(label + ":1"), det_fp2(label + ":2"))


def det_scalar(label: str, mod_val: int) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (mod_val - 1))


def main():
    violations = 0
    p_prime = is_prime(P)
    xi = (1, 1)
    xi_valid = (
        fp2_pow(xi, (P * P - 1) // 2) != FP2_ONE
        and fp2_pow(xi, (P * P - 1) // 3) != FP2_ONE
    )
    if not (p_prime and xi_valid):
        violations += 1

    cofactor_p2p1 = P * P + 1
    phi6_order = P**4 - P**2 + 1

    # Base element g in G_{Phi_6}(F_{p^12})
    c0 = det_fp6("T-8293:base:c0")
    g0 = t2_decompress_proj((c0, FP6_ONE), xi)
    g = fp12_pow_unreduced(g0, cofactor_p2p1, xi)
    g_unitary = (fp12_norm(g, xi) == FP6_ONE)
    g_nontrivial = (g[1] != FP6_ZERO)
    c_base = t2_compress(g, xi)
    lam_base = det_fp6("T-8293:base:lam")
    p_base = (fp6_mul(lam_base, c_base, xi), lam_base)

    # Certify unreduced [Phi_6(p^2)] in both G_{Phi_6} and T_2
    g_exp_phi6_is_1 = (fp12_pow_unreduced(g, phi6_order, xi) == (FP6_ONE, FP6_ZERO))
    t2_exp_phi6 = t2_exp_unreduced(p_base, phi6_order, xi)
    t2_exp_phi6_is_id = (
        t2_exp_phi6[1] == FP6_ZERO
        and t2_exp_phi6[0] != FP6_ZERO
        and t2_decompress_proj(t2_exp_phi6, xi) == (FP6_ONE, FP6_ZERO)
    )
    if not (g_unitary and g_nontrivial and g_exp_phi6_is_1 and t2_exp_phi6_is_id):
        violations += 1

    # 1. Verify H3 identities + 30/30 scalar exponentiations
    h3_identity_ok = 0
    h3_neginv_ok = 0
    h3_sqnorm_ok = 0
    exp_match_ok = 0
    id_pt = (FP6_ONE, FP6_ZERO)

    for idx in range(NUM_SCALARS):
        # Fresh projective point for H3 check
        c_i = det_fp6(f"T-8293:pt:{idx}")
        lam_i = det_fp6(f"T-8293:lam:{idx}")
        pt_i = (fp6_mul(lam_i, c_i, xi), lam_i)
        N_i, D_i = pt_i
        norm_i = t2_norm(pt_i, xi)

        if t2_mul(id_pt, pt_i, xi) == pt_i:
            h3_identity_ok += 1
        else:
            violations += 1

        neg_pt_i = (fp6_neg(N_i), D_i)
        inv_prod = t2_mul(pt_i, neg_pt_i, xi)
        if (
            inv_prod == (fp6_neg(norm_i), FP6_ZERO)
            and norm_i != FP6_ZERO
            and t2_decompress_proj(inv_prod, xi) == (FP6_ONE, FP6_ZERO)
        ):
            h3_neginv_ok += 1
        else:
            violations += 1

        sq_pt_i = t2_sq(pt_i, xi)
        if sq_pt_i == t2_mul(pt_i, pt_i, xi) and t2_norm(sq_pt_i, xi) == fp6_sq(norm_i, xi):
            h3_sqnorm_ok += 1
        else:
            violations += 1

        # Random scalar exponentiation comparison: [k] c vs g^k
        k = det_scalar(f"T-8293:scalar:{idx}", phi6_order)
        t2_k = t2_exp_unreduced(p_base, k, xi)
        g_k_t2 = t2_decompress_proj(t2_k, xi)
        g_k_ref = fp12_pow_unreduced(g, k, xi)
        if g_k_t2 == g_k_ref and t2_norm(t2_k, xi) != FP6_ZERO:
            exp_match_ok += 1
        else:
            violations += 1

    # 2. Boundary scalars: 0, 1, 2, phi6_order - 1 (must equal g^-1 = (-N : D)), phi6_order
    boundary_scalars = (0, 1, 2, phi6_order - 1, phi6_order)
    boundary_ok = 0
    for k in boundary_scalars:
        t2_k = t2_exp_unreduced(p_base, k, xi)
        g_k_t2 = t2_decompress_proj(t2_k, xi)
        g_k_ref = fp12_pow_unreduced(g, k, xi)
        ok_b = (g_k_t2 == g_k_ref)
        if k == phi6_order - 1:
            ok_b = ok_b and (g_k_t2 == t2_decompress_proj((fp6_neg(p_base[0]), p_base[1]), xi))
        if ok_b:
            boundary_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8293",
        "theorem": "ECDLP.R397J0.H3",
        "p": P,
        "p_prime": p_prime,
        "xi_non_sq_and_cube": xi_valid,
        "phi6_order_str": str(phi6_order),
        "base_unitary": g_unitary,
        "base_nontrivial": g_nontrivial,
        "unreduced_g_phi6_is_1": g_exp_phi6_is_1,
        "unreduced_t2_phi6_is_id": t2_exp_phi6_is_id,
        "scalars_tested": NUM_SCALARS,
        "h3_identity_ok": h3_identity_ok,
        "h3_neginv_ok": h3_neginv_ok,
        "h3_sqnorm_ok": h3_sqnorm_ok,
        "t2_exp_vs_gphi6_ok": exp_match_ok,
        "boundary_scalars_ok": boundary_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and h3_identity_ok == NUM_SCALARS
            and h3_neginv_ok == NUM_SCALARS
            and h3_sqnorm_ok == NUM_SCALARS
            and exp_match_ok == NUM_SCALARS
            and boundary_ok == len(boundary_scalars)
        ),
    }
    print(
        f"T-8293 T2 exponentiation verifier (p={P}): "
        f"{exp_match_ok}/{NUM_SCALARS} random scalars + {boundary_ok}/{len(boundary_scalars)} boundary, "
        f"H3={h3_identity_ok}/{h3_neginv_ok}/{h3_sqnorm_ok}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
