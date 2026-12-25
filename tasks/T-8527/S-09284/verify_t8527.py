#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8527 (ECDLP.R1028.H2):
dual 2-isogeny phi_hat: E'_{-2A,A^2-4B} -> E_{A,B} and exact duplication
factorizations phi_hat(phi(P)) = [2]P and phi(phi_hat(Q)) = [2]Q across ALL
points (including O and 2-torsion points mapping to O) on the three certified
curves (p, A, B) in {(1009, 11, 13), (2029, 1, 2), (4099, 1, 12)}.
"""
import json

CURVES = ((1009, 11, 13), (2029, 1, 2), (4099, 1, 12))
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def rhs(x, A, B, p):
    return (pow(x, 3, p) + A * x * x + B * x) % p


def enumerate_points(A, B, p):
    pts = [None]  # point at infinity
    for x in range(p):
        y = sqrt_mod(rhs(x, A, B, p), p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts


def ec_double(P, A, B, p):
    if P is None:
        return None
    x, y = P
    if y % p == 0:
        return None
    lam = (3 * x * x + 2 * A * x + B) % p
    lam = lam * pow((2 * y) % p, -1, p) % p
    x2 = (lam * lam - A - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return (x2, y2)


def ec_add_aff(P, Q, A, B, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + B) % p
        lam = lam * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def phi(P, A, B, p):
    """Forward 2-isogeny E_{A,B} -> E'_{-2A,A^2-4B}."""
    if P is None:
        return None
    x, y = P
    if x % p == 0:
        return None
    invx2 = pow((x * x) % p, -1, p)
    X = (y * y % p) * invx2 % p
    Y = y * (x * x - B) % p * invx2 % p
    return (X, Y)


def phi_hat(Q, A, B, p):
    """Dual 2-isogeny E'_{-2A,A^2-4B} -> E_{A,B}."""
    if Q is None:
        return None
    X, Y = Q
    if X % p == 0:
        return None
    Bp = (A * A - 4 * B) % p
    invX2 = pow((X * X) % p, -1, p)
    U = (Y * Y % p) * invX2 % p * pow(4, -1, p) % p
    V = Y * (X * X - Bp) % p * invX2 % p * pow(8, -1, p) % p
    return (U, V)


def main():
    violations = 0
    all_prime_ok = True
    all_disc_ok = True
    all_order_ok = True
    all_forward_ok = True
    all_symmetric_ok = True
    total_E_points = 0
    total_Ep_points = 0
    total_forward_checks = 0
    total_forward_ok = 0
    total_symmetric_checks = 0
    total_symmetric_ok = 0
    out = {
        "task": "T-8527",
        "theorem": "ECDLP.R1028.H2",
        "no_security_claim": True,
    }

    for p, A, B in CURVES:
        Ap = (-2 * A) % p
        Bp = (A * A - 4 * B) % p
        p_ok = is_prime(p)
        if not p_ok:
            all_prime_ok = False
            violations += 1
        disc = (16 * B * B * (A * A - 4 * B)) % p
        discp = (16 * Bp * Bp * (Ap * Ap - 4 * Bp)) % p
        disc_ok = disc != 0 and discp != 0
        if not disc_ok:
            all_disc_ok = False
            violations += 1

        E_pts = enumerate_points(A, B, p)
        Ep_pts = enumerate_points(Ap, Bp, p)
        # Both certified cofactor-2 curves have order 2*r:
        # 982, 2062, 4106 for these three pairs.
        order_ok = len(E_pts) == len(Ep_pts) and len(E_pts) in (982, 2062, 4106)
        if not order_ok:
            all_order_ok = False
            violations += 1

        fwd_ok = 0
        sym_ok = 0
        for P in E_pts:
            total_E_points += 1
            total_forward_checks += 1
            lhs = phi_hat(phi(P, A, B, p), A, B, p)
            rhs_pt = ec_double(P, A, B, p)
            if lhs == rhs_pt:
                fwd_ok += 1
                total_forward_ok += 1
            else:
                all_forward_ok = False
                violations += 1
        for Q in Ep_pts:
            total_Ep_points += 1
            total_symmetric_checks += 1
            lhs = phi(phi_hat(Q, A, B, p), A, B, p)
            rhs_pt = ec_double(Q, Ap, Bp, p)
            if lhs == rhs_pt:
                sym_ok += 1
                total_symmetric_ok += 1
            else:
                all_symmetric_ok = False
                violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok
        out[f"{prefix}_disc_nonzero"] = disc_ok
        out[f"{prefix}_order_E"] = len(E_pts)
        out[f"{prefix}_order_E_prime"] = len(Ep_pts)
        out[f"{prefix}_order_ok"] = order_ok
        out[f"{prefix}_forward_phi_hat_phi_eq_2P_ok"] = fwd_ok
        out[f"{prefix}_symmetric_phi_phi_hat_eq_2Q_ok"] = sym_ok

    out["all_primes_ok"] = all_prime_ok
    out["all_discriminants_nonzero_ok"] = all_disc_ok
    out["all_order_checks_ok"] = all_order_ok
    out["all_forward_phi_hat_phi_eq_2P_ok"] = all_forward_ok
    out["all_symmetric_phi_phi_hat_eq_2Q_ok"] = all_symmetric_ok
    out["total_E_points"] = total_E_points
    out["total_E_prime_points"] = total_Ep_points
    out["total_forward_checks"] = total_forward_checks
    out["total_forward_ok"] = total_forward_ok
    out["total_symmetric_checks"] = total_symmetric_checks
    out["total_symmetric_ok"] = total_symmetric_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and all_prime_ok
        and all_disc_ok
        and all_order_ok
        and all_forward_ok
        and all_symmetric_ok
        and total_forward_ok == total_forward_checks
        and total_symmetric_ok == total_symmetric_checks
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8527 dual 2-isogeny composition verifier.")
    print(
        f"E points={total_E_points}, E' points={total_Ep_points}, "
        f"phi_hat_phi={total_forward_ok}/{total_forward_checks}, "
        f"phi_phi_hat={total_symmetric_ok}/{total_symmetric_checks}, "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
