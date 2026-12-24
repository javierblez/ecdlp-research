#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8205 (ECDLP.R358.H3):
Walks a 10-step non-backtracking Velu 2-isogeny chain over p = 1000033,
verifying:
  1. Exact H3 discriminant identities (both mod p and over exact Z):
       disc(A', B') = 256 * B * (A^2 - 4*B)^2
       disc(A, B) * disc(A', B') = (16 * B * (A^2 - 4*B))^3
       disc(-2*A', A'^2 - 4*B') = 4096 * disc(A, B)
  2. Dual curve isomorphism (x, y) -> (4*x, 8*y) and j(E'') = j(E).
  3. Non-zero 2-torsion translation invariance of disc and j-invariant.
  4. Exact group-order invariance #E_i(F_p) = #E_0(F_p) across all 11 curves
     (certified by exact exhaustive Legendre count on E_0 and E_10 PLUS
     deterministic Lagrange + Hasse unique-multiple order certificates
     ord(P_i) > 4*sqrt(p) using unreduced binary-ladder scalar multiplication
     on every curve E_0..E_10).
  5. Explicit point transport phi_i(P) in E_{i+1} and dual composition
     phi_hat_i(phi_i(P)) = [2]P across all 10 steps (50 points total).
"""

import json
import math

P = 1000033
A0 = 20
B0 = 4
CHAIN_STEPS = 10


def is_prime(n: int) -> bool:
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


def factor_int(n: int) -> list:
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            factors.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append((n, 1))
    return factors


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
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


def disc_int(A: int, B: int) -> int:
    return 16 * B * B * (A * A - 4 * B)


def disc_mod(A: int, B: int) -> int:
    return (16 * B * B * (A * A - 4 * B)) % P


def j_inv(A: int, B: int) -> int:
    d = disc_mod(A, B)
    assert d != 0
    num = (4096 * pow((A * A - 3 * B) % P, 3, P)) % P
    return (num * pow(d, P - 2, P)) % P


def on_curve(pt, A: int, B: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x * x + B * x)) % P == 0


def ec_add(P1, P2, A: int, B: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        num = (3 * x1 * x1 + 2 * A * x1 + B) % P
        den = (2 * y1) % P
        lam = (num * pow(den, P - 2, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, P - 2, P)) % P
    x3 = (lam * lam - A - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, A: int, B: int):
    """Exact binary double-and-add with NO modulo reduction on k."""
    assert k >= 0
    acc = None
    addend = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, addend, A, B)
        addend = ec_add(addend, addend, A, B)
        k >>= 1
    return acc


def phi_2iso(pt, A: int, B: int):
    if pt is None:
        return None
    x, y = pt
    if x == 0:
        return None
    inv_x = pow(x, P - 2, P)
    inv_x2 = (inv_x * inv_x) % P
    X = ((x * x + A * x + B) * inv_x) % P
    Y = (y * (x * x - B) * inv_x2) % P
    return (X, Y)


def phi_hat_2iso(pt, A: int, B: int):
    if pt is None:
        return None
    X, Y = pt
    if X == 0:
        return None
    B_p = (A * A - 4 * B) % P
    inv_4X = pow((4 * X) % P, P - 2, P)
    inv_8X2 = pow((8 * X * X) % P, P - 2, P)
    x_hat = ((X * X - 2 * A * X + B_p) * inv_4X) % P
    y_hat = (Y * (X * X - B_p) * inv_8X2) % P
    return (x_hat, y_hat)


def exact_order_legendre(A: int, B: int) -> int:
    """Exact group order #E_{A,B}(F_p) via exhaustive Legendre symbol sum."""
    exp = (P - 1) // 2
    total = P + 1
    for x in range(P):
        rhs = (x * (x * x + A * x + B)) % P
        if rhs != 0:
            leg = pow(rhs, exp, P)
            total += 1 if leg == 1 else -1
    return total


def find_points(A: int, B: int, count: int, start_x: int = 1):
    pts = []
    x = start_x
    while len(pts) < count:
        rhs = (x * (x * x + A * x + B)) % P
        if rhs != 0:
            y = sqrt_mod(rhs, P)
            if y is not None and y != 0:
                pts.append((x, y))
        x += 1
    return pts


def exact_point_order(pt, N_cand: int, prime_factors: list, A: int, B: int) -> int:
    """Certifies exact order of pt dividing N_cand using unreduced scalar mult."""
    assert ec_mul_unreduced(N_cand, pt, A, B) is None
    order = N_cand
    for q, _ in prime_factors:
        while order % q == 0:
            if ec_mul_unreduced(order // q, pt, A, B) is None:
                order //= q
            else:
                break
    # Independent certificate: [order]pt = O and [order/q]pt != O for all prime q | order
    assert ec_mul_unreduced(order, pt, A, B) is None
    for q, _ in prime_factors:
        if order % q == 0:
            assert ec_mul_unreduced(order // q, pt, A, B) is not None
    return order


def certify_curve_order(A: int, B: int, target_N: int, prime_factors: list, hasse_width: int) -> int:
    """
    Deterministically proves #E_{A,B}(F_p) == target_N via Lagrange + Hasse:
    finds a point P on E_{A,B}(F_p) with certified exact order m | target_N and
    m > 4*sqrt(p). Since the Hasse interval has width 4*sqrt(p) < m, target_N is
    the UNIQUE multiple of m in the Hasse interval, proving #E_{A,B}(F_p) == target_N.
    """
    pts = find_points(A, B, 20, start_x=3)
    best_ord = 0
    for pt in pts:
        m = exact_point_order(pt, target_N, prime_factors, A, B)
        if m > best_ord:
            best_ord = m
        if m > hasse_width:
            # Verify uniqueness of target_N as multiple of m in [P+1-2*sqrt(P), P+1+2*sqrt(P)]
            lo = P + 1 - math.isqrt(4 * P)
            hi = P + 1 + math.isqrt(4 * P)
            assert lo <= target_N <= hi
            assert target_N - m < lo and target_N + m > hi
            return m
    raise RuntimeError(f"Failed to certify order for ({A}, {B}); best_ord={best_ord}")


def main():
    violations = 0
    p_prime = is_prime(P)
    if not p_prime:
        violations += 1

    # Exact exhaustive point count on E_0
    N0 = exact_order_legendre(A0, B0)
    pf_N0 = factor_int(N0)
    hasse_width = 2 * math.isqrt(4 * P)  # >= 4*sqrt(p)

    # Walk a 10-step non-backtracking 2-isogeny chain
    curves = [(A0, B0)]
    j_invariants = [j_inv(A0, B0)]
    h3_mod_ok = 0
    h3_int_ok = 0
    dual_iso_pts_ok = 0
    j_dual_inv_ok = 0
    shift_inv_ok = 0
    point_transport_ok = 0
    dual_comp_ok = 0
    order_cert_ok = 0
    min_cert_order = None

    # Certify E_0 order via Lagrange+Hasse certificate as well
    m0 = certify_curve_order(A0, B0, N0, pf_N0, hasse_width)
    min_cert_order = m0
    order_cert_ok += 1

    A_cur, B_cur = A0, B0
    for step in range(CHAIN_STEPS):
        # 1. H3 identities over exact Z (on integer representatives A_cur, B_cur)
        A1_z = -2 * A_cur
        B1_z = A_cur * A_cur - 4 * B_cur
        A2_z = -2 * A1_z
        B2_z = A1_z * A1_z - 4 * B1_z

        d0_z = disc_int(A_cur, B_cur)
        d1_z = disc_int(A1_z, B1_z)
        d2_z = disc_int(A2_z, B2_z)

        ok_z = (
            d1_z == 256 * B_cur * (A_cur * A_cur - 4 * B_cur) ** 2
            and d0_z * d1_z == (16 * B_cur * (A_cur * A_cur - 4 * B_cur)) ** 3
            and d2_z == 4096 * d0_z
        )
        if ok_z:
            h3_int_ok += 1
        else:
            violations += 1

        # 2. H3 identities mod P
        A1 = A1_z % P
        B1 = B1_z % P
        A2 = (-2 * A1) % P
        B2 = (A1 * A1 - 4 * B1) % P

        d0 = disc_mod(A_cur, B_cur)
        d1 = disc_mod(A1, B1)
        d2 = disc_mod(A2, B2)
        rhs1 = (256 * B_cur * pow((A_cur * A_cur - 4 * B_cur) % P, 2, P)) % P
        rhs2 = pow((16 * B_cur * (A_cur * A_cur - 4 * B_cur)) % P, 3, P)
        rhs3 = (4096 * d0) % P

        if d0 != 0 and d1 != 0 and d1 == rhs1 and (d0 * d1) % P == rhs2 and d2 == rhs3:
            h3_mod_ok += 1
        else:
            violations += 1

        # 3. Dual j-invariant invariance j(E'') == j(E)
        if j_inv(A2, B2) == j_inv(A_cur, B_cur):
            j_dual_inv_ok += 1
        else:
            violations += 1

        # 4. Point transport, dual composition phi_hat(phi(P)) == [2]P, and (4x, 8y) in E''
        test_pts = find_points(A_cur, B_cur, 5, start_x=10 + 7 * step)
        for pt in test_pts:
            x, y = pt
            if on_curve(((4 * x) % P, (8 * y) % P), A2, B2):
                dual_iso_pts_ok += 1
            else:
                violations += 1
            Q = phi_2iso(pt, A_cur, B_cur)
            if on_curve(Q, A1, B1):
                point_transport_ok += 1
            else:
                violations += 1
            R = phi_hat_2iso(Q, A_cur, B_cur)
            dbl = ec_add(pt, pt, A_cur, B_cur)
            if R == dbl:
                dual_comp_ok += 1
            else:
                violations += 1

        # Record codomain E_{step+1}
        j1 = j_inv(A1, B1)
        assert j1 not in j_invariants, "Chain backtracked!"
        j_invariants.append(j1)
        curves.append((A1, B1))

        # 5. Certify exact group order #E_{step+1}(F_p) == N0
        m_next = certify_curve_order(A1, B1, N0, pf_N0, hasse_width)
        if m_next < min_cert_order:
            min_cert_order = m_next
        order_cert_ok += 1

        # 6. Prepare next non-backtracking step by shifting a non-zero 2-torsion point to (0, 0)
        if step < CHAIN_STEPS - 1:
            D1 = (A1 * A1 - 4 * B1) % P
            sq = sqrt_mod(D1, P)
            assert sq is not None and sq != 0
            inv2 = (P + 1) // 2
            r1 = ((-A1 + sq) * inv2) % P
            r2 = ((-A1 - sq) * inv2) % P
            chosen = None
            for r in (r1, r2):
                assert (r * r + A1 * r + B1) % P == 0
                As = (A1 + 3 * r) % P
                Bs = (2 * r * r + A1 * r) % P
                # Verify shift preserves discriminant and j-invariant identically
                if disc_mod(As, Bs) != d1 or j_inv(As, Bs) != j1:
                    violations += 1
                An = (-2 * As) % P
                Bn = (As * As - 4 * Bs) % P
                if j_inv(An, Bn) not in j_invariants:
                    chosen = (As, Bs)
                    break
            assert chosen is not None
            shift_inv_ok += 1
            A_cur, B_cur = chosen

    # Independent exact exhaustive Legendre point count on the terminal curve E_10
    A_end, B_end = curves[-1]
    N_end = exact_order_legendre(A_end, B_end)
    if N_end != N0:
        violations += 1

    # Unreduced [N0]P == O check on 10 points per curve (110 points total)
    unreduced_order_pts_ok = 0
    for idx, (Ai, Bi) in enumerate(curves):
        for pt in find_points(Ai, Bi, 10, start_x=50 + 13 * idx):
            if ec_mul_unreduced(N0, pt, Ai, Bi) is None:
                unreduced_order_pts_ok += 1
            else:
                violations += 1

    result = {
        "A0": A0,
        "B0": B0,
        "chain_steps": CHAIN_STEPS,
        "curves_in_chain": len(curves),
        "distinct_j_invariants": len(set(j_invariants)),
        "dual_comp_ok": dual_comp_ok,
        "dual_iso_pts_ok": dual_iso_pts_ok,
        "exact_order_E0": N0,
        "exact_order_E10_legendre": N_end,
        "h3_int_identities_ok": h3_int_ok,
        "h3_mod_p_identities_ok": h3_mod_ok,
        "hasse_width_bound": hasse_width,
        "j_dual_inv_ok": j_dual_inv_ok,
        "min_certified_point_order": min_cert_order,
        "order_certificates_ok": order_cert_ok,
        "p": P,
        "p_is_prime": p_prime,
        "point_transport_ok": point_transport_ok,
        "shift_invariance_ok": shift_inv_ok,
        "task_id": "T-8205",
        "theorem": "ECDLP.R358.H3",
        "unreduced_order_pts_ok": unreduced_order_pts_ok,
        "violations": violations,
    }
    assert violations == 0, f"Violations detected: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
