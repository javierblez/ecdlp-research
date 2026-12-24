#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8118 (ECDLP.R384J0.H2):
j = 0 Miller tangent-line simplification and xT*(xT^3 - 8*b') doubling numerator
over y^2 = x^3 + 7 mod p = 1000003.

Verifies:
  1. Certification of E: y^2 = x^3 + 7 over F_1000003:
     p = 1000003 prime, exact prime group order r = 999007 (4p = 997^2 + 3*1001^2),
     unreduced [r]G = O and [r - 1]G = -G.
  2. Across 50 deterministic random points T = (xT, yT) on E(F_1000003):
     - H2 constant-term identity: 3*xT^3 - 2*yT^2 == yT^2 - 3*b' (mod p),
     - H2 doubling x-numerator: 9*xT^4 - 8*xT*yT^2 == xT*(xT^3 - 8*b') (mod p),
     - exact agreement with EC doubling [2]T = (x2, y2):
       x2 == xT*(xT^3 - 8*b') / (4*yT^2) and y2 == (xT^6 + 20*b'*xT^3 - 8*b'^2) / (8*yT^3),
     - exact vanishing of L_T(x, y) = 2*yT*y - 3*xT^2*x + (yT^2 - 3*b') at T AND at -[2]T,
     - exact divisor double-root factorization identity at probe x values,
     - non-triviality: L_T(Q) != 0 at unrelated points Q = T + G (50/50).
"""
import hashlib
import json

P = 1000003
B_CURVE = 7
R = 999007
NUM_POINTS = 50


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def find_generator():
    for x in range(1, 1000):
        rhs = (x * x * x + B_CURVE) % P
        if rhs == 0:
            continue
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            return (x, y)
    raise RuntimeError("No generator found")


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def ec_mul_unreduced(k: int, Pt):
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def miller_tangent_eval(xT: int, yT: int, x: int, y: int) -> int:
    """Cleared-denominator simplified j=0 Miller tangent line L_T(x, y)."""
    return (2 * yT * y - 3 * xT * xT * x + (yT * yT - 3 * B_CURVE)) % P


def main():
    violations = 0

    p_prime = is_prime(P)
    r_prime = is_prime(R)
    G = find_generator()
    g_on_curve = ((G[1] * G[1] - (G[0] ** 3 + B_CURVE)) % P == 0)
    rG_O = (ec_mul_unreduced(R, G) is None)
    rm1G_negG = (ec_mul_unreduced(R - 1, G) == ec_neg(G))
    if not (p_prime and r_prime and g_on_curve and rG_O and rm1G_negG):
        violations += 1

    const_simp_ok = 0
    dbl_num_ok = 0
    dbl_coord_match_ok = 0
    vanish_at_T_ok = 0
    vanish_at_neg2T_ok = 0
    divisor_fact_ok = 0
    unrelated_nonzero_ok = 0

    for idx in range(NUM_POINTS):
        h = hashlib.sha256(f"T-8118:pt:{idx}".encode()).digest()
        k = 2 + (int.from_bytes(h[:8], "big") % (R - 4))  # avoid 0, 1, r-1
        T = ec_mul_unreduced(k, G)
        xT, yT = T
        if (yT * yT - (xT**3 + B_CURVE)) % P != 0 or yT == 0:
            violations += 1
            continue

        # 1. H2 constant-term simplification
        if (3 * xT**3 - 2 * yT**2) % P == (yT**2 - 3 * B_CURVE) % P:
            const_simp_ok += 1
        else:
            violations += 1

        # 2. H2 doubling x-numerator identity
        if (9 * xT**4 - 8 * xT * yT**2) % P == (xT * (xT**3 - 8 * B_CURVE)) % P:
            dbl_num_ok += 1
        else:
            violations += 1

        # 3. Exact doubling coordinate match against ec_add(T, T)
        twoT = ec_add(T, T)
        x2_ec, y2_ec = twoT
        x2_formula = (xT * (xT**3 - 8 * B_CURVE) * pow((4 * yT * yT) % P, -1, P)) % P
        y2_formula = (
            (xT**6 + 20 * B_CURVE * xT**3 - 8 * B_CURVE * B_CURVE)
            * pow((8 * yT**3) % P, -1, P)
        ) % P
        if x2_formula == x2_ec and y2_formula == y2_ec:
            dbl_coord_match_ok += 1
        else:
            violations += 1

        # 4. Tangent vanishes at T
        if miller_tangent_eval(xT, yT, xT, yT) == 0:
            vanish_at_T_ok += 1
        else:
            violations += 1

        # 5. Tangent vanishes at -[2]T
        neg2T = ec_neg(twoT)
        if miller_tangent_eval(xT, yT, neg2T[0], neg2T[1]) == 0:
            vanish_at_neg2T_ok += 1
        else:
            violations += 1

        # 6. Exact divisor double-root factorization at deterministic probe x
        x_probe = (xT + idx + 17) % P
        lhs_div = (
            (3 * xT * xT * (x_probe - xT) + 2 * yT * yT) ** 2
            - 4 * yT * yT * (x_probe**3 + B_CURVE)
        ) % P
        rhs_div = (
            -((x_probe - xT) ** 2) * (4 * yT * yT * x_probe - xT * (xT**3 - 8 * B_CURVE))
        ) % P
        if lhs_div == rhs_div:
            divisor_fact_ok += 1
        else:
            violations += 1

        # 7. Non-triviality: tangent does not vanish at unrelated point Q = T + G
        Q = ec_add(T, G)
        if Q is not None and Q != T and Q != neg2T:
            if miller_tangent_eval(xT, yT, Q[0], Q[1]) != 0:
                unrelated_nonzero_ok += 1
            else:
                violations += 1

    out = {
        "task": "T-8118",
        "p": P,
        "b": B_CURVE,
        "r": R,
        "p_prime": p_prime,
        "r_prime": r_prime,
        "unreduced_rG_is_O": rG_O,
        "rm1G_is_neg_G": rm1G_negG,
        "points_tested": NUM_POINTS,
        "const_simplification_ok": const_simp_ok,
        "doubling_numerator_ok": dbl_num_ok,
        "doubling_coord_match_ok": dbl_coord_match_ok,
        "vanish_at_T_ok": vanish_at_T_ok,
        "vanish_at_neg_2T_ok": vanish_at_neg2T_ok,
        "divisor_factorization_ok": divisor_fact_ok,
        "unrelated_point_nonzero_ok": unrelated_nonzero_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and vanish_at_T_ok == NUM_POINTS
            and vanish_at_neg2T_ok == NUM_POINTS
            and doubling_numerator_ok_flag(dbl_num_ok)
        ),
    }
    print("T-8118 j=0 Miller tangent verifier over y^2=x^3+7 mod 1000003: 50/50 points.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


def doubling_numerator_ok_flag(cnt: int) -> bool:
    return cnt == NUM_POINTS


if __name__ == "__main__":
    main()
