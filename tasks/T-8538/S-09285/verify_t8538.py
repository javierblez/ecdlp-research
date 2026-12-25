#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8538:
Pasta 2-cycle (Pallas E_P/F_p and Vesta E_V/F_q: y^2 = x^3 + 5),
mutual prime orders |E_P(F_p)| = q and |E_V(F_q)| = p, 2^32 FFT-friendliness,
exact Cornacchia norms, and j = 0 CM endomorphism eigenvalues.
"""

import json
import math
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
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


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def find_primitive_cube_root(p: int) -> int:
    assert (p - 1) % 3 == 0
    exp = (p - 1) // 3
    g = 2
    while True:
        cand = pow(g, exp, p)
        if cand != 1 and (cand * cand + cand + 1) % p == 0:
            return cand
        g += 1


def find_primitive_2k_root(p: int, k: int) -> int:
    assert (p - 1) % (1 << k) == 0
    exp = (p - 1) >> k
    g = 2
    while True:
        w = pow(g, exp, p)
        if pow(w, 1 << (k - 1), p) == p - 1 and pow(w, 1 << k, p) == 1:
            return w
        g += 1


def on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_add(P, Q, p: int):
    """Affine addition on y^2 = x^3 + b (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_unreduced(k: int, P, p: int):
    """Exact binary double-and-add with NO modular reduction of k."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def sample_points(p: int, b: int, count: int, rng: random.Random):
    pts = []
    seen_x = set()
    while len(pts) < count:
        x = rng.randrange(1, p)
        if x in seen_x:
            continue
        rhs = (pow(x, 3, p) + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            if rng.getrandbits(1):
                y = p - y
            pts.append((x, y))
            seen_x.add(x)
    return pts


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # Exact Pasta 2-cycle primes (Pallas base p, Vesta base q), b = 5
    p = (1 << 254) + 45560315531419706090280762371685220353
    q = (1 << 254) + 45560315531506369815346746415080538113
    b = 5

    # (a) Primality, bit lengths, 2-adicity = 32, and explicit primitive 2^32 roots
    p_prime = is_prime(p)
    q_prime = is_prime(q)
    v2_pm1 = v2(p - 1)
    v2_qm1 = v2(q - 1)
    if not (p_prime and q_prime and v2_pm1 == 32 and v2_qm1 == 32):
        violations += 1
    if p.bit_length() != 255 or q.bit_length() != 255:
        violations += 1

    omega_p = find_primitive_2k_root(p, 32)
    omega_q = find_primitive_2k_root(q, 32)
    fft_roots_ok = (
        pow(omega_p, 1 << 32, p) == 1
        and pow(omega_p, 1 << 31, p) == p - 1
        and pow(omega_q, 1 << 32, q) == 1
        and pow(omega_q, 1 << 31, q) == q - 1
    )
    if not fft_roots_ok:
        violations += 1

    # (b) Frobenius traces, Hasse bounds, and exact Cornacchia norms
    t_P = p + 1 - q
    t_V = q + 1 - p
    trace_sum_is_2 = (t_P + t_V == 2)
    hasse_bound = 2 * math.isqrt(min(p, q))
    hasse_P_ok = abs(t_P) <= hasse_bound
    hasse_V_ok = abs(t_V) <= hasse_bound
    if not (trace_sum_is_2 and hasse_P_ok and hasse_V_ok):
        violations += 1

    rem_P = 4 * p - t_P * t_P
    rem_V = 4 * q - t_V * t_V
    rem_q_with_tP = 4 * q - t_P * t_P
    y_P = math.isqrt(rem_P // 3) if rem_P % 3 == 0 else -1
    y_V = math.isqrt(rem_V // 3) if rem_V % 3 == 0 else -1
    cornacchia_P_ok = (rem_P % 3 == 0 and 4 * p == t_P * t_P + 3 * y_P * y_P)
    cornacchia_V_ok = (rem_V % 3 == 0 and 4 * q == t_V * t_V + 3 * y_V * y_V)
    shared_y_ok = (y_P == y_V and cornacchia_P_ok and cornacchia_V_ok)
    # Explicitly test literal 4q = t_P^2 + 3*y'^2 (which is false because t_V = 2 - t_P != t_P)
    y_lit = math.isqrt(rem_q_with_tP // 3) if rem_q_with_tP % 3 == 0 else -1
    literal_4q_with_tP_holds = (rem_q_with_tP % 3 == 0 and 4 * q == t_P * t_P + 3 * y_lit * y_lit)
    if not shared_y_ok or literal_4q_with_tP_holds:
        violations += 1

    # (c) Mutual prime-order checks: [q]P = O on 20 Pallas points, [p]Q = O on 20 Vesta points
    n_pts = 20
    pallas_pts = sample_points(p, b, n_pts, rng)
    vesta_pts = sample_points(q, b, n_pts, rng)

    pallas_order_passed = 0
    for P in pallas_pts:
        if not on_curve(P, b, p):
            violations += 1
            continue
        neg_P = (P[0], (-P[1]) % p)
        if ec_mul_unreduced(q, P, p) is None and ec_mul_unreduced(q - 1, P, p) == neg_P:
            pallas_order_passed += 1
        else:
            violations += 1

    vesta_order_passed = 0
    for Q in vesta_pts:
        if not on_curve(Q, b, q):
            violations += 1
            continue
        neg_Q = (Q[0], (-Q[1]) % q)
        if ec_mul_unreduced(p, Q, q) is None and ec_mul_unreduced(p - 1, Q, q) == neg_Q:
            vesta_order_passed += 1
        else:
            violations += 1

    # (d) CM endomorphism phi(x, y) = (beta*x, y) eigenvalues on both curves
    beta_P = find_primitive_cube_root(p)
    beta_V = find_primitive_cube_root(q)

    lam_P_cand = find_primitive_cube_root(q)
    lam_P_other = (-1 - lam_P_cand) % q
    P0 = pallas_pts[0]
    phi_P0 = ((beta_P * P0[0]) % p, P0[1])
    if ec_mul_unreduced(lam_P_cand, P0, p) == phi_P0:
        lam_P = lam_P_cand
    elif ec_mul_unreduced(lam_P_other, P0, p) == phi_P0:
        lam_P = lam_P_other
    else:
        lam_P = 0
        violations += 1

    lam_V_cand = find_primitive_cube_root(p)
    lam_V_other = (-1 - lam_V_cand) % p
    Q0 = vesta_pts[0]
    phi_Q0 = ((beta_V * Q0[0]) % q, Q0[1])
    if ec_mul_unreduced(lam_V_cand, Q0, q) == phi_Q0:
        lam_V = lam_V_cand
    elif ec_mul_unreduced(lam_V_other, Q0, q) == phi_Q0:
        lam_V = lam_V_other
    else:
        lam_V = 0
        violations += 1

    lam_P_poly_ok = ((lam_P * lam_P + lam_P + 1) % q == 0)
    lam_V_poly_ok = ((lam_V * lam_V + lam_V + 1) % p == 0)
    beta_P_poly_ok = ((beta_P * beta_P + beta_P + 1) % p == 0)
    beta_V_poly_ok = ((beta_V * beta_V + beta_V + 1) % q == 0)
    if not (lam_P_poly_ok and lam_V_poly_ok and beta_P_poly_ok and beta_V_poly_ok):
        violations += 1

    pallas_cm_passed = 0
    for P in pallas_pts:
        phi_P = ((beta_P * P[0]) % p, P[1])
        if on_curve(phi_P, b, p) and ec_mul_unreduced(lam_P, P, p) == phi_P:
            pallas_cm_passed += 1
        else:
            violations += 1

    vesta_cm_passed = 0
    for Q in vesta_pts:
        phi_Q = ((beta_V * Q[0]) % q, Q[1])
        if on_curve(phi_Q, b, q) and ec_mul_unreduced(lam_V, Q, q) == phi_Q:
            vesta_cm_passed += 1
        else:
            violations += 1

    result = {
        "task_id": "T-8538",
        "p_hex": hex(p),
        "q_hex": hex(q),
        "p_bits": p.bit_length(),
        "q_bits": q.bit_length(),
        "p_prime": p_prime,
        "q_prime": q_prime,
        "v2_p_minus_1": v2_pm1,
        "v2_q_minus_1": v2_qm1,
        "fft_2p32_roots_ok": fft_roots_ok,
        "t_P_str": str(t_P),
        "t_V_str": str(t_V),
        "trace_sum_is_2": trace_sum_is_2,
        "hasse_P_ok": hasse_P_ok,
        "hasse_V_ok": hasse_V_ok,
        "cornacchia_P_ok": cornacchia_P_ok,
        "cornacchia_V_ok": cornacchia_V_ok,
        "shared_y_ok": shared_y_ok,
        "y_hex": hex(y_P),
        "literal_4q_with_tP_holds": literal_4q_with_tP_holds,
        "points_tested_per_curve": n_pts,
        "pallas_order_passed": pallas_order_passed,
        "vesta_order_passed": vesta_order_passed,
        "beta_P_poly_ok": beta_P_poly_ok,
        "beta_V_poly_ok": beta_V_poly_ok,
        "lam_P_poly_ok": lam_P_poly_ok,
        "lam_V_poly_ok": lam_V_poly_ok,
        "pallas_cm_passed": pallas_cm_passed,
        "vesta_cm_passed": vesta_cm_passed,
        "beta_P_hex": hex(beta_P),
        "lam_P_hex": hex(lam_P),
        "beta_V_hex": hex(beta_V),
        "lam_V_hex": hex(lam_V),
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
