#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8310 (ECDLP.R399J0.H2):
BLS9 G_1 cofactor 9*u^2 and Bezout coprimality gcd(r_9(u), u) = 1.

Uses the concrete k = 9 prime curve E(F_{p_9}): y^2 = x^3 + 1 at seed u = 54
(p_9 = 164072010953806399, r_9 = 6251791302919, h_1 = 9 * 54^2 = 26244,
#E = 9 * u^2 * r_9 = p_9 + 1 - t_9):
  1. Certifies p_9 and r_9 prime, p_9 + 1 - t_9 == 9*u^2*r_9, explicit Bezout
     identities for gcd(r_9, u) = 1 and gcd(r_9, 9*u^2) = 1, and exact
     embedding degree k = 9;
  2. Deterministically samples 25 distinct affine points P_0, ..., P_24 on
     E(F_{p_9}) and verifies on all 25/25:
       - P_i lies on y^2 = x^3 + 1 mod p_9;
       - Genuinely unreduced [9 * u^2 * r_9] P_i == O (no scalar reduction);
       - Cofactor-cleared Q_i = [9 * u^2] P_i satisfies unreduced [r_9] Q_i == O
         (and [r_9 - 1] Q_i == -Q_i whenever Q_i != O);
       - Counts nontrivial cofactor points ([r_9] P_i != O) confirming genuine
         cofactor presence and clearing.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json
import math

U = 54
CURVE_B = 1
NUM_POINTS = 25


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def bls9_params(u: int):
    x = 3 * u + 1
    r = 243 * u**6 + 486 * u**5 + 405 * u**4 + 189 * u**3 + 54 * u**2 + 9 * u + 1
    q = 243 * u**5 + 486 * u**4 + 405 * u**3 + 189 * u**2 + 54 * u + 9
    t = x + 1
    h1 = 9 * u * u
    p = h1 * r + x
    return x, r, q, t, h1, p


def ec_add(P1, P2, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    """Unreduced binary double-and-add (NO k %= order)."""
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def sample_point(idx: int, p: int, b: int):
    """Deterministic try-and-increment point on y^2 = x^3 + b mod p (p = 3 mod 4)."""
    ctr = 0
    while True:
        h = hashlib.sha256(f"T-8310:bls9:pt:{idx}:{ctr}".encode("ascii")).digest()
        x = int.from_bytes(h[:16], "big") % p
        rhs = (pow(x, 3, p) + b) % p
        if rhs != 0:
            y = pow(rhs, (p + 1) // 4, p)
            if (y * y) % p == rhs:
                return (x, y)
        ctr += 1


def main():
    violations = 0
    x, r, q, t, h1, p = bls9_params(U)
    order = h1 * r

    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    p_mod4_eq_3 = (p % 4 == 3)
    h2_order_eq = (p + 1 - t == order)
    h2_bezout_u = (r - q * U == 1)
    gcd_r_u_1 = (math.gcd(r, U) == 1)
    gcd_r_h1_1 = (math.gcd(r, h1) == 1)
    emb_deg_9 = (pow(p, 9, r) == 1 and pow(p, 3, r) != 1 and (pow(p, 6, r) + pow(p, 3, r) + 1) % r == 0)
    if not (p_prime and r_prime and p_mod4_eq_3 and h2_order_eq and h2_bezout_u and gcd_r_u_1 and gcd_r_h1_1 and emb_deg_9):
        violations += 1

    on_curve_ok = 0
    full_order_ok = 0
    cleared_in_g1_ok = 0
    cleared_nontrivial = 0
    cofactor_nontrivial = 0
    seen_x = set()

    for idx in range(NUM_POINTS):
        P_pt = sample_point(idx, p, CURVE_B)
        while P_pt[0] in seen_x:
            idx += 1000
            P_pt = sample_point(idx, p, CURVE_B)
        seen_x.add(P_pt[0])

        if (P_pt[1] * P_pt[1] - (pow(P_pt[0], 3, p) + CURVE_B)) % p == 0:
            on_curve_ok += 1
        else:
            violations += 1

        # Genuinely unreduced [9 * u^2 * r_9] P = O
        if ec_mul_unreduced(order, P_pt, p) is None:
            full_order_ok += 1
        else:
            violations += 1

        # Check if P has nontrivial cofactor component ([r_9] P != O)
        if ec_mul_unreduced(r, P_pt, p) is not None:
            cofactor_nontrivial += 1

        # Cofactor clearing Q = [9 * u^2] P -> Q in G_1 ([r_9] Q = O)
        Q = ec_mul_unreduced(h1, P_pt, p)
        if Q is None:
            cleared_in_g1_ok += 1
        else:
            cleared_nontrivial += 1
            rQ_O = (ec_mul_unreduced(r, Q, p) is None)
            rm1Q_negQ = (ec_mul_unreduced(r - 1, Q, p) == (Q[0], (-Q[1]) % p))
            if rQ_O and rm1Q_negQ:
                cleared_in_g1_ok += 1
            else:
                violations += 1

    if cleared_nontrivial == 0 or cofactor_nontrivial == 0:
        violations += 1

    out = {
        "task_id": "T-8310",
        "theorem": "ECDLP.R399J0.H2",
        "u": U,
        "curve_b": CURVE_B,
        "p_str": str(p),
        "r_str": str(r),
        "h1": h1,
        "order_str": str(order),
        "p_prime": p_prime,
        "r_prime": r_prime,
        "h2_order_factorization_ok": h2_order_eq,
        "h2_bezout_u_ok": h2_bezout_u,
        "gcd_r_u_eq_1": gcd_r_u_1,
        "gcd_r_h1_eq_1": gcd_r_h1_1,
        "emb_deg_9_ok": emb_deg_9,
        "points_tested": NUM_POINTS,
        "points_on_curve_ok": on_curve_ok,
        "unreduced_9u2rP_is_O_ok": full_order_ok,
        "cofactor_cleared_in_g1_ok": cleared_in_g1_ok,
        "cleared_nontrivial_g1_count": cleared_nontrivial,
        "raw_points_with_nontrivial_cofactor": cofactor_nontrivial,
        "violations": violations,
        "ok": (
            violations == 0
            and on_curve_ok == NUM_POINTS
            and full_order_ok == NUM_POINTS
            and cleared_in_g1_ok == NUM_POINTS
        ),
    }
    print(
        f"T-8310 BLS9 u={U} (y^2=x^3+{CURVE_B}) verifier: "
        f"[9u^2 r_9]P=O {full_order_ok}/{NUM_POINTS}, G1-cleared {cleared_in_g1_ok}/{NUM_POINTS} "
        f"({cofactor_nontrivial} had nontrivial cofactor), violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
