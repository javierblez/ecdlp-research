#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9217:
Distortion-map reduced Tate pairing MOV ECDLP reduction on supersingular
E / F_1048601 : y^2 = x^3 + 1 (p = 2 mod 3, |E(F_p)| = p + 1 = 6*r, r = 174767, k = 2).

Verifies:
  1. Exact primality of p = 1048601 and r = 174767, p = 2 (mod 3), exact quadratic-character
     count #E(F_p) = p + 1 = 6*r, and embedding degree k = 2 (r nmid p-1, r | p^2 - 1).
  2. Generator P in E(F_p) of exact prime order r via unreduced scalar multiplication
     ([r]P = O, [r - 1]P = -P; NO k %= r reduction).
  3. Exact F_{p^2} = F_p[w]/(w^2 + w + 1) arithmetic, distortion map psi(x, y) = (w*x, y),
     and full Miller's algorithm (including vertical-line denominators) for the reduced Tate
     pairing e(P, psi(Q)) = f_{r,P}(psi(Q))^((p^2 - 1)/r) in mu_r subset F_{p^2}^*.
  4. Non-degeneracy g = e(P, psi(P)) != 1, exact order g^r = 1, general bilinearity
     e([a]P, psi([b]P)) == g^(a*b mod r) across 25 deterministic (a, b) pairs, and
     e(P, psi(Q_j)) == g^{k_j} across all 25 ECDLP targets.
  5. End-to-end MOV reduction solving 25/25 deterministic ECDLP targets Q_j = [k_j]P
     (k_j in [1, r - 1], SEED = 9217) via BSGS in <g> subset F_{p^2}^* and verifying both
     k_rec == k_j and unreduced [k_rec]P == Q_j on 25/25 instances.
"""

import json
import math
import random
import sys
import time


SEED = 9217
P = 1048601
B_CURVE = 1
R = 174767
N_TARGETS = 25
N_BILIN = 25


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod_p(a: int, p: int):
    """Tonelli-Shanks square root mod prime p."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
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
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    assert (r * r) % p == a
    return r


# --- Exact F_p elliptic curve arithmetic on E: y^2 = x^3 + 1 ---

def ec_on_curve(Pt, p: int) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + B_CURVE)) % p == 0


def ec_neg(Pt, p: int):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def ec_add(Pt1, Pt2, p: int):
    if Pt1 is None:
        return Pt2
    if Pt2 is None:
        return Pt1
    x1, y1 = Pt1
    x2, y2 = Pt2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, Pt, p: int):
    """Exact unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(Pt, p), p)
    res = None
    cur = Pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return res


# --- Exact F_{p^2} = F_p[w] / (w^2 + w + 1) arithmetic ---
# Element (a, b) represents a + b*w with w^2 = -w - 1.

FP2_ONE = (1, 0)


def fp2_add(u, v, p: int):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p: int):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_mul(u, v, p: int):
    a, b = u
    c, d = v
    bd = b * d
    return ((a * c - bd) % p, (a * d + b * c - bd) % p)


def fp2_sq(u, p: int):
    a, b = u
    bb = b * b
    return ((a * a - bb) % p, (2 * a * b - bb) % p)


def fp2_inv(u, p: int):
    a, b = u
    norm = (a * a - a * b + b * b) % p
    if norm == 0:
        raise ZeroDivisionError("Inverse of 0 in F_{p^2}")
    inv_norm = pow(norm, -1, p)
    return (((a - b) * inv_norm) % p, ((-b) * inv_norm) % p)


def fp2_div(u, v, p: int):
    return fp2_mul(u, fp2_inv(v, p), p)


def fp2_pow(u, exp: int, p: int):
    res = FP2_ONE
    base = u
    n = exp
    while n > 0:
        if n & 1:
            res = fp2_mul(res, base, p)
        base = fp2_sq(base, p)
        n >>= 1
    return res


def distortion_psi(Q, p: int):
    """Distortion map psi(x, y) = (w*x, y) in E(F_{p^2})."""
    assert Q is not None
    x, y = Q
    return ((0, x % p), (y % p, 0))


def on_curve_fp2(S, p: int) -> bool:
    sx, sy = S
    lhs = fp2_sq(sy, p)
    rhs = fp2_add(fp2_mul(fp2_sq(sx, p), sx, p), (B_CURVE % p, 0), p)
    return lhs == rhs


def miller_line_eval(T, U, S, p: int):
    """
    Evaluate the chord/tangent line through T, U in E(F_p) at S = (sx, sy) in E(F_{p^2}),
    along with the vertical line through T + U (if T + U != O) and the point T + U.
    Returns (T_next, line_val, vert_val) where vert_val = 1 if T + U == O.
    """
    sx, sy = S
    x1, y1 = T
    x2, y2 = U
    if x1 == x2 and (y1 + y2) % p == 0:
        # Vertical line x - x1 = 0, T + U = O
        v_val = fp2_sub(sx, (x1, 0), p)
        return None, v_val, FP2_ONE
    if x1 == x2:
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    # l(S) = (sy - y1) - lam * (sx - x1)
    dx = fp2_sub(sx, (x1, 0), p)
    dy = fp2_sub(sy, (y1, 0), p)
    l_val = fp2_sub(dy, fp2_mul((lam, 0), dx, p), p)
    # v_{T+U}(S) = sx - x3
    v_val = fp2_sub(sx, (x3, 0), p)
    return (x3, y3), l_val, v_val


def reduced_tate_pairing(P_pt, Q_pt, r: int, p: int):
    """
    Full Miller loop (with explicit vertical denominators) for the reduced Tate pairing:
      e(P, psi(Q)) = f_{r, P}(psi(Q))^((p^2 - 1) / r) in mu_r subset F_{p^2}^*.
    Uses separate numerator/denominator accumulation to perform a single F_{p^2} inversion.
    """
    S = distortion_psi(Q_pt, p)
    f_num = FP2_ONE
    f_den = FP2_ONE
    T = P_pt
    bits = bin(r)[3:]  # bits after leading '1'
    for bit in bits:
        # Doubling step
        T, l_val, v_val = miller_line_eval(T, T, S, p)
        f_num = fp2_mul(fp2_sq(f_num, p), l_val, p)
        f_den = fp2_mul(fp2_sq(f_den, p), v_val, p)
        if bit == "1":
            T, l_val, v_val = miller_line_eval(T, P_pt, S, p)
            f_num = fp2_mul(f_num, l_val, p)
            f_den = fp2_mul(f_den, v_val, p)
    assert T is None, "Miller loop did not end at O (r*P != O)"
    f_val = fp2_div(f_num, f_den, p)
    final_exp = (p * p - 1) // r
    return fp2_pow(f_val, final_exp, p)


def build_bsgs_table(g, r: int, p: int):
    """Build baby-step table of size M = isqrt(r) + 1 in <g> subset F_{p^2}^*."""
    m = math.isqrt(r) + 1
    table = {}
    cur = FP2_ONE
    for j in range(m):
        table[cur] = j
        cur = fp2_mul(cur, g, p)
    g_inv_m = fp2_inv(cur, p)
    return m, table, g_inv_m


def solve_bsgs(h, m: int, table, g_inv_m, r: int, p: int):
    """Recover k in [0, r) such that g^k == h in F_{p^2}^*."""
    gamma = h
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            k = i * m + j
            if k < r:
                return k
        gamma = fp2_mul(gamma, g_inv_m, p)
    return None


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Parameter & exact curve-order certification
    p_prime_ok = is_prime_trial(P)
    r_prime_ok = is_prime_trial(R)
    p_mod3_ok = (P % 3 == 2)
    cofactor = (P + 1) // R
    order_formula_ok = (P + 1 == 6 * R) and (cofactor == 6)
    k_eq_2_ok = ((P - 1) % R != 0) and ((P * P - 1) % R == 0)

    # Full quadratic-character sum certifying exact #E(F_p) = p + 1
    leg = [-1] * P
    leg[0] = 0
    for y in range(1, (P - 1) // 2 + 1):
        leg[(y * y) % P] = 1
    char_sum = 0
    for x in range(P):
        char_sum += leg[(x * x % P * x + B_CURVE) % P]
    exact_order = P + 1 + char_sum
    exact_order_ok = (exact_order == 6 * R)
    if not (p_prime_ok and r_prime_ok and p_mod3_ok and order_formula_ok and k_eq_2_ok and exact_order_ok):
        violations += 1

    # 2. Construct deterministic generator P of exact unreduced prime order r
    Pgen = None
    for x0 in range(1, 500):
        rhs = (pow(x0, 3, P) + B_CURVE) % P
        y0 = sqrt_mod_p(rhs, P)
        if y0 is None or y0 == 0:
            continue
        H = ec_mul_unreduced(cofactor, (x0, y0), P)
        if H is not None and ec_on_curve(H, P) and ec_mul_unreduced(R, H, P) is None:
            Pgen = H
            break

    generator_order_ok = (
        Pgen is not None
        and ec_on_curve(Pgen, P)
        and ec_mul_unreduced(R, Pgen, P) is None
        and ec_mul_unreduced(R - 1, Pgen, P) == ec_neg(Pgen, P)
    )
    psi_P_on_curve = Pgen is not None and on_curve_fp2(distortion_psi(Pgen, P), P)
    if not (generator_order_ok and psi_P_on_curve):
        violations += 1

    # 3. Non-degeneracy and exact order r of g = e(P, psi(P))
    g = reduced_tate_pairing(Pgen, Pgen, R, P)
    non_degenerate_ok = (g != FP2_ONE)
    order_r_in_fp2_ok = (fp2_pow(g, R, P) == FP2_ONE) and (fp2_pow(g, R - 1, P) == fp2_inv(g, P))
    if not (non_degenerate_ok and order_r_in_fp2_ok):
        violations += 1

    # 4. General bilinearity check e([a]P, psi([b]P)) == g^(a*b mod r) on 25 pairs
    rng = random.Random(SEED)
    bilin_ok = 0
    for _ in range(N_BILIN):
        a = rng.randrange(1, R)
        b = rng.randrange(1, R)
        aP = ec_mul_unreduced(a, Pgen, P)
        bP = ec_mul_unreduced(b, Pgen, P)
        lhs = reduced_tate_pairing(aP, bP, R, P)
        rhs = fp2_pow(g, (a * b) % R, P)
        if lhs == rhs:
            bilin_ok += 1
        else:
            violations += 1

    # 5. End-to-end MOV ECDLP reduction via F_{p^2}^* BSGS on 25 deterministic targets
    m_bsgs, bsgs_table, g_inv_m = build_bsgs_table(g, R, P)
    targets = []
    seen = set()
    while len(targets) < N_TARGETS:
        k = rng.randrange(1, R)
        if k not in seen:
            seen.add(k)
            targets.append(k)

    target_bilin_ok = 0
    mov_exact_k_ok = 0
    mov_curve_eq_ok = 0
    for k_true in targets:
        Q = ec_mul_unreduced(k_true, Pgen, P)
        h = reduced_tate_pairing(Pgen, Q, R, P)
        if h == fp2_pow(g, k_true, P):
            target_bilin_ok += 1
        else:
            violations += 1
        k_rec = solve_bsgs(h, m_bsgs, bsgs_table, g_inv_m, R, P)
        if k_rec == k_true:
            mov_exact_k_ok += 1
        else:
            violations += 1
        if k_rec is not None and ec_mul_unreduced(k_rec, Pgen, P) == Q:
            mov_curve_eq_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and p_prime_ok
        and r_prime_ok
        and p_mod3_ok
        and order_formula_ok
        and exact_order_ok
        and k_eq_2_ok
        and generator_order_ok
        and psi_P_on_curve
        and non_degenerate_ok
        and order_r_in_fp2_ok
        and bilin_ok == N_BILIN
        and target_bilin_ok == N_TARGETS
        and mov_exact_k_ok == N_TARGETS
        and mov_curve_eq_ok == N_TARGETS
    )
    assert all_ok

    out = {
        "task_id": "T-9217",
        "seed": SEED,
        "p": P,
        "b": B_CURVE,
        "r": R,
        "cofactor": cofactor,
        "exact_curve_order": exact_order,
        "p_prime_ok": p_prime_ok,
        "r_prime_ok": r_prime_ok,
        "p_mod_3_eq_2_ok": p_mod3_ok,
        "exact_order_eq_6r_ok": exact_order_ok,
        "embedding_degree_2_ok": k_eq_2_ok,
        "generator_Px": Pgen[0],
        "generator_Py": Pgen[1],
        "generator_order_r_unreduced_ok": generator_order_ok,
        "psi_P_on_curve_fp2_ok": psi_P_on_curve,
        "pairing_g_c0": g[0],
        "pairing_g_c1": g[1],
        "pairing_non_degenerate_ok": non_degenerate_ok,
        "pairing_order_r_ok": order_r_in_fp2_ok,
        "general_bilinearity_checked": N_BILIN,
        "general_bilinearity_ok": bilin_ok,
        "targets_checked": N_TARGETS,
        "target_bilinearity_ok": target_bilin_ok,
        "bsgs_step_size_M": m_bsgs,
        "mov_exact_k_recovered": mov_exact_k_ok,
        "mov_curve_equation_verified": mov_curve_eq_ok,
        "verdict": "SUPPORTED",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9217.py] E/F_{P}: y^2=x^3+1 (#E={exact_order}=6*{R}, P={Pgen}): "
        f"g={g} != 1, g^r=1, bilin={bilin_ok}/{N_BILIN}, "
        f"MOV BSGS={mov_exact_k_ok}/{N_TARGETS} ([k]P=Q {mov_curve_eq_ok}/{N_TARGETS}), "
        f"violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
