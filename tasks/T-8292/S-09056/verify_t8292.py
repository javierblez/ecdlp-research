#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8292 (ECDLP.R397J0.H2):
T_2 compressed projective group law and associativity over p = 1000003.

Constructs F_{p^2} = F_p[u]/(u^2 + 1), F_{p^6} = F_{p^2}[t]/(t^3 - xi) with
xi = 1 + u (certified non-square and non-cube in F_{p^2}), and
F_{p^12} = F_{p^6}[w]/(w^2 - t).

Across 50 deterministic pairs (g1, g2) in the exact cyclotomic subgroup
G_{Phi_6}(F_{p^12}) (order | p^4 - p^2 + 1, unitary norm a^2 - t*b^2 = 1):
  1. Verifies (c1 + w)(c2 + w) = (c1*c2 + t) + (c1 + c2)*w and
     (c1 - w)(c2 - w) = (c1*c2 + t) - (c1 + c2)*w in F_{p^12};
  2. Lifts compressed coordinates c1, c2 to projective pairs (N1:D1), (N2:D2)
     with deterministic nontrivial scaling factors lam1, lam2, computes
     (N3:D3) = t2Mul(t, (N1, D1), (N2, D2)), and verifies decompression of
     (N3:D3) matches full G_{Phi_6}(F_{p^12}) multiplication g1 * g2 (50/50);
  3. Verifies exact coordinate-wise associativity t2Mul(t2Mul(p1, p2), p3) ==
     t2Mul(p1, t2Mul(p2, p3)) across 50 deterministic projective triples (50/50),
     plus commutativity, identity (1:0), and inverse (N:-D) -> (N^2 - t*D^2 : 0).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json

P = 1000003
NUM_PAIRS = 50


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
FP6_T = (FP2_ZERO, FP2_ONE, FP2_ZERO)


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


def fp12_pow(x, e: int, xi):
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


# ---- Projective T_2 operations over F_{p^6} (with v = t) ----
def t2_mul(p1, p2, xi):
    N1, D1 = p1
    N2, D2 = p2
    N3 = fp6_add(fp6_mul(N1, N2, xi), fp6_mul_t(fp6_mul(D1, D2, xi), xi))
    D3 = fp6_add(fp6_mul(N1, D2, xi), fp6_mul(D1, N2, xi))
    return (N3, D3)


def t2_decompress_proj(pt, xi):
    """Decompress projective (N : D) -> ((N^2 + t*D^2)/(N^2 - t*D^2), 2*N*D/(N^2 - t*D^2))."""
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
    return (
        det_fp2(label + ":0"),
        det_fp2(label + ":1"),
        det_fp2(label + ":2"),
    )


def sample_gphi6(label: str, xi, cofactor_p2p1: int):
    c0 = det_fp6(label)
    g0 = t2_decompress_proj((c0, FP6_ONE), xi)
    return fp12_pow(g0, cofactor_p2p1, xi)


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

    ext_prod_ok = 0
    t2_vs_gphi6_ok = 0
    assoc_ok = 0
    comm_ok = 0
    id_inv_ok = 0
    gphi6_membership_ok = 0

    for idx in range(NUM_PAIRS):
        g1 = sample_gphi6(f"T-8292:g1:{idx}", xi, cofactor_p2p1)
        g2 = sample_gphi6(f"T-8292:g2:{idx}", xi, cofactor_p2p1)
        g3 = sample_gphi6(f"T-8292:g3:{idx}", xi, cofactor_p2p1)

        # Certify membership in G_{Phi_6}(F_{p^12})
        if (
            fp12_norm(g1, xi) == FP6_ONE
            and fp12_norm(g2, xi) == FP6_ONE
            and fp12_pow(g1, phi6_order, xi) == (FP6_ONE, FP6_ZERO)
            and fp12_pow(g2, phi6_order, xi) == (FP6_ONE, FP6_ZERO)
        ):
            gphi6_membership_ok += 1
        else:
            violations += 1

        c1 = t2_compress(g1, xi)
        c2 = t2_compress(g2, xi)
        c3 = t2_compress(g3, xi)

        # 1. Verify (c1 +/- w)(c2 +/- w) == (c1*c2 + t) +/- (c1 + c2)*w in F_{p^12}
        c1c2_plus_t = fp6_add(fp6_mul(c1, c2, xi), FP6_T)
        c1_plus_c2 = fp6_add(c1, c2)
        prod_plus = fp12_mul((c1, FP6_ONE), (c2, FP6_ONE), xi)
        prod_minus = fp12_mul((c1, fp6_neg(FP6_ONE)), (c2, fp6_neg(FP6_ONE)), xi)
        if prod_plus == (c1c2_plus_t, c1_plus_c2) and prod_minus == (c1c2_plus_t, fp6_neg(c1_plus_c2)):
            ext_prod_ok += 1
        else:
            violations += 1

        # 2. Lift to projective coordinates with nontrivial scales and compare T_2 product vs g1 * g2
        lam1 = det_fp6(f"T-8292:lam1:{idx}")
        lam2 = det_fp6(f"T-8292:lam2:{idx}")
        lam3 = det_fp6(f"T-8292:lam3:{idx}")
        p1 = (fp6_mul(lam1, c1, xi), lam1)
        p2 = (fp6_mul(lam2, c2, xi), lam2)
        p3 = (fp6_mul(lam3, c3, xi), lam3)

        p12 = t2_mul(p1, p2, xi)
        g12_t2 = t2_decompress_proj(p12, xi)
        g12_full = fp12_mul(g1, g2, xi)
        if g12_t2 == g12_full and fp12_pow(g12_t2, phi6_order, xi) == (FP6_ONE, FP6_ZERO):
            t2_vs_gphi6_ok += 1
        else:
            violations += 1

        # 3. Exact projective associativity & commutativity
        lhs_assoc = t2_mul(t2_mul(p1, p2, xi), p3, xi)
        rhs_assoc = t2_mul(p1, t2_mul(p2, p3, xi), xi)
        if lhs_assoc == rhs_assoc and t2_decompress_proj(lhs_assoc, xi) == fp12_mul(g12_full, g3, xi):
            assoc_ok += 1
        else:
            violations += 1

        if t2_mul(p1, p2, xi) == t2_mul(p2, p1, xi):
            comm_ok += 1
        else:
            violations += 1

        # 4. Identity (1:0) and projective inverse (N:-D)
        id_pt = (FP6_ONE, FP6_ZERO)
        p1_inv = (p1[0], fp6_neg(p1[1]))
        prod_inv = t2_mul(p1, p1_inv, xi)
        if (
            t2_mul(id_pt, p1, xi) == p1
            and t2_mul(p1, id_pt, xi) == p1
            and prod_inv[1] == FP6_ZERO
            and t2_decompress_proj(prod_inv, xi) == (FP6_ONE, FP6_ZERO)
        ):
            id_inv_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8292",
        "theorem": "ECDLP.R397J0.H2",
        "p": P,
        "p_prime": p_prime,
        "xi_non_sq_and_cube": xi_valid,
        "pairs_tested": NUM_PAIRS,
        "gphi6_membership_ok": gphi6_membership_ok,
        "ext_product_identity_ok": ext_prod_ok,
        "t2_vs_gphi6_product_ok": t2_vs_gphi6_ok,
        "proj_associativity_ok": assoc_ok,
        "proj_commutativity_ok": comm_ok,
        "proj_identity_inverse_ok": id_inv_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and gphi6_membership_ok == NUM_PAIRS
            and ext_prod_ok == NUM_PAIRS
            and t2_vs_gphi6_ok == NUM_PAIRS
            and assoc_ok == NUM_PAIRS
            and comm_ok == NUM_PAIRS
            and id_inv_ok == NUM_PAIRS
        ),
    }
    print(
        f"T-8292 T2 projective group law verifier (p={P}): "
        f"{t2_vs_gphi6_ok}/{NUM_PAIRS} T2 vs G_Phi6 products, "
        f"{assoc_ok}/{NUM_PAIRS} associativity triples, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
