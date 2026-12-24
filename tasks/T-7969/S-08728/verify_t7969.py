#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7969 (Ethereum BN254 alt_bn128):
parameter polynomial, primality, embedding degree k=12, G1 CM endomorphism,
G2 twist Frobenius, and exact Optimal Ate vanishing relation.

All BN254 parameters, Fp2 arithmetic, and E'/E group operations are inline.
Emits flat timing-free scalar ECDLP_RESULT_JSON (large integers as hex strings).
No general o(sqrt(r)) ECDLP claim.
"""
import json

# Ethereum BN254 seed and polynomial parameters
X = 4965661367192848881
P = 36 * X**4 + 36 * X**3 + 24 * X**2 + 6 * X + 1
R = 36 * X**4 + 36 * X**3 + 18 * X**2 + 6 * X + 1
T = 6 * X**2 + 1
CURVE_B = 3

G1 = (1, 2)


def is_probable_prime(n, bases=(2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
                          41, 43, 47, 53, 59, 61, 67)):
    if n < 2:
        return False
    small = bases
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


# --- Individual Fp2 arithmetic over Fp[u]/(u^2 + 1) ---
def fp2_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def fp2_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def fp2_neg(a):
    return ((-a[0]) % P, (-a[1]) % P)


def fp2_mul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) % P,
            (a[0] * b[1] + a[1] * b[0]) % P)


def fp2_inv(a):
    n = pow((a[0] * a[0] + a[1] * a[1]) % P, -1, P)
    return ((a[0] * n) % P, (-a[1] * n) % P)


def fp2_pow(a, e):
    res = (1, 0)
    base = a
    while e:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_mul(base, base)
        e >>= 1
    return res


def fp2_conj(a):
    return (a[0], (-a[1]) % P)


def is_zero(a):
    return a[0] % P == 0 and a[1] % P == 0


# --- E(Fp): y^2 = x^3 + 3 ---
def g1_on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x * x + CURVE_B)) % P == 0


def g1_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def g1_mul(k, Pt):
    k %= R
    if k == 0 or Pt is None:
        return None
    res = None
    base = Pt
    while k > 0:
        if k & 1:
            res = g1_add(res, base)
        base = g1_add(base, base)
        k >>= 1
    return res


# --- E'(Fp2): y^2 = x^3 + 3/(9 + u), u^2 = -1 ---
XI = (9, 1)
B2 = fp2_mul((3, 0), fp2_inv(XI))
G2 = (
    (10857046999023057135944570762232829481370756359578518086990519993285655852781,
     11559732032986387107991004021392285783925812861821192530917403151452391805634),
    (8495653923123431417604973247489272438418190587263600148770280649306958101930,
     4082367875863433681332203403145435568316851327593401208105741076214120093531),
)


def g2_on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return fp2_mul(y, y) == fp2_add(fp2_mul(fp2_mul(x, x), x), B2)


def g2_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if is_zero(fp2_add(y1, y2)):
            return None
        lam = fp2_mul((3, 0), fp2_mul(fp2_mul(x1, x1), fp2_inv(fp2_add(y1, y1))))
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
    return (x3, y3)


def g2_neg(Pt):
    if Pt is None:
        return None
    return (Pt[0], fp2_neg(Pt[1]))


def g2_mul(k, Pt):
    k %= R
    if k == 0 or Pt is None:
        return None
    res = None
    base = Pt
    while k > 0:
        if k & 1:
            res = g2_add(res, base)
        base = g2_add(base, base)
        k >>= 1
    return res


def twist_frobenius(Pt):
    """Frobenius endomorphism on E'(Fp2): (x,y) -> (c*conj(x), d*conj(y))
    with c = xi^((p-1)/3), d = xi^((p-1)/2), xi = 9 + u.
    """
    if Pt is None:
        return None
    lam = fp2_pow(XI, (P - 1) // 6)
    c = fp2_mul(lam, lam)
    d = fp2_mul(c, lam)
    x, y = Pt
    return (fp2_mul(c, fp2_conj(x)), fp2_mul(d, fp2_conj(y)))


def main():
    violations = 0
    # 1. Parameter polynomial and primality.
    p_formula_ok = (P == 36 * X**4 + 36 * X**3 + 24 * X**2 + 6 * X + 1)
    r_formula_ok = (R == 36 * X**4 + 36 * X**3 + 18 * X**2 + 6 * X + 1)
    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    if not (p_formula_ok and r_formula_ok and p_prime and r_prime):
        violations += 1
    trace_ok = (P + 1 - R == T)
    if not trace_ok:
        violations += 1

    # Embedding degree k=12 and Optimal Ate scalar divisibility.
    phi12_p = (pow(P, 4, R) - pow(P, 2, R) + 1) % R
    r_div_phi12 = (phi12_p == 0)
    r_div_p12_minus_1 = (pow(P, 12, R) == 1)
    smaller_orders = {d: pow(P, d, R) for d in (1, 2, 3, 4, 6)}
    exact_embedding_12 = (
        r_div_phi12 and r_div_p12_minus_1 and
        all(v != 1 for v in smaller_orders.values())
    )
    ate_scalar = ((6 * X + 2) + P - P * P + P**3) % R
    r_div_ate_scalar = (ate_scalar == 0)
    if not (r_div_phi12 and r_div_p12_minus_1 and exact_embedding_12 and r_div_ate_scalar):
        violations += 1

    # 2. G1, CM endomorphism, and order.
    g1_on = g1_on_curve(G1)
    g1_r_order_ok = g1_mul(R, G1) is None
    g1_rm1_neg = g1_mul(R - 1, G1) == (G1[0], (-G1[1]) % P)
    lam = (36 * X**3 + 18 * X**2 + 6 * X + 1) % R
    lam_quad = ((lam * lam + lam + 1) % R == 0)
    # Primitive cube root beta mod p (deterministic search).
    g_scan = 2
    while pow(g_scan, (P - 1) // 3, P) == 1:
        g_scan += 1
    beta = pow(g_scan, (P - 1) // 3, P)
    beta_ok = (pow(beta, 3, P) == 1 and beta != 1 and
               (beta * beta + beta + 1) % P == 0)
    phi_g1 = ((beta * G1[0]) % P, G1[1])
    phi_g1_alt = ((pow(beta, 2, P) * G1[0]) % P, G1[1])
    lam_g1 = g1_mul(lam, G1)
    neg_one_minus_lam = (-1 - lam) % R
    alt_lam_g1 = g1_mul(neg_one_minus_lam, G1)
    g1_phi_lambda_ok = (lam_g1 == phi_g1_alt)
    g1_phi_alt_lambda_ok = (alt_lam_g1 == phi_g1)
    if not (g1_on and g1_r_order_ok and g1_rm1_neg and lam_quad and beta_ok and
            g1_phi_lambda_ok and g1_phi_alt_lambda_ok):
        violations += 1

    # 3. G2, twist Frobenius, and Optimal Ate vanishing relation.
    g2_on = g2_on_curve(G2)
    g2_r_order_ok = g2_mul(R, G2) is None
    g2_rm1_neg = g2_mul(R - 1, G2) == (G2[0], fp2_neg(G2[1]))
    Q1 = twist_frobenius(G2)
    Q2 = twist_frobenius(Q1)
    Q3 = twist_frobenius(Q2)
    frob_on_curve_ok = g2_on_curve(Q1) and g2_on_curve(Q2) and g2_on_curve(Q3)
    frob_eigen_ok = (g2_mul(P % R, G2) == Q1 and
                     g2_mul((P * P) % R, G2) == Q2)
    k_ate = 6 * X + 2
    relation_pt = g2_add(g2_add(g2_mul(k_ate, G2), Q1),
                         g2_add(g2_neg(Q2), Q3))
    g2_optimal_ate_vanishing_ok = (relation_pt is None)
    if not (g2_on and g2_r_order_ok and g2_rm1_neg and frob_on_curve_ok and
            frob_eigen_ok and g2_optimal_ate_vanishing_ok):
        violations += 1

    out = {
        "task": "T-7969",
        "ok": violations == 0,
        "violations": violations,
        "curve": "BN254-alt_bn128",
        "named_curve_required_by_task": True,
        "bn254_parameters_inline": True,
        "seed_x_hex": hex(X),
        "p_hex_prefix": hex(P)[:18],
        "r_hex_prefix": hex(R)[:18],
        "p_bits": P.bit_length(),
        "r_bits": R.bit_length(),
        "bn_p_formula_ok": p_formula_ok,
        "bn_r_formula_ok": r_formula_ok,
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "trace_6x2_plus_1_eq_p_plus_1_minus_r": trace_ok,
        "r_div_phi12_p": r_div_phi12,
        "r_div_p12_minus_1": r_div_p12_minus_1,
        "exact_embedding_degree_k12": exact_embedding_12,
        "r_div_optimal_ate_scalar": r_div_ate_scalar,
        "g1_on_curve": g1_on,
        "g1_r_order_ok": g1_r_order_ok,
        "g1_r_minus_1_neg_g1": g1_rm1_neg,
        "lambda_hex": hex(lam),
        "lambda_quadratic_root_mod_r": lam_quad,
        "beta_hex": hex(beta),
        "beta_primitive_cube_root_ok": beta_ok,
        "g1_phi_equals_lambda_g1": g1_phi_lambda_ok,
        "g1_phi_equals_alt_lambda_g1": g1_phi_alt_lambda_ok,
        "g2_on_twist_curve": g2_on,
        "g2_r_order_ok": g2_r_order_ok,
        "g2_r_minus_1_neg_g2": g2_rm1_neg,
        "frobenius_preserves_twist": frob_on_curve_ok,
        "frobenius_eigen_p_ok": frob_eigen_ok,
        "optimal_ate_loop_scalar_hex": hex(k_ate),
        "g2_optimal_ate_vanishing_relation_ok": g2_optimal_ate_vanishing_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7969 BN254: p_prime={p_prime} r_prime={r_prime} k12={exact_embedding_12} "
        f"G1_order={g1_r_order_ok} phi=lambda:{g1_phi_lambda_ok}/alt:{g1_phi_alt_lambda_ok} "
        f"G2_order={g2_r_order_ok} optimal_ate_vanishing={g2_optimal_ate_vanishing_ok} "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
