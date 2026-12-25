#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8566 (ECDLP.R374.H1):
Weierstrass u-isomorphism phi_u(x, y) = (u^2 x, u^3 y) from E_{a,b} to E_{u^4 a, u^6 b},
discriminant scaling Delta' = u^12 Delta, j-invariance, slope scaling lam' = u*lam,
group homomorphism phi_u(P+Q) = phi_u(P) + phi_u(Q), and order preservation
across p in {1009, 2029, 4099}.
"""

import json
import random

PRIMES = (1009, 2029, 4099)
A0 = 3
B0 = 7


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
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


def enumerate_points(a: int, b: int, p: int):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, p - y))
    return pts


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def phi_u(P, u: int, p: int):
    if P is None:
        return None
    u2 = (u * u) % p
    u3 = (u2 * u) % p
    return ((u2 * P[0]) % p, (u3 * P[1]) % p)


def disc_mod(a: int, b: int, p: int) -> int:
    return (-16 * (4 * pow(a, 3, p) + 27 * b * b)) % p


def j_inv_mod(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * b * b) % p
    return (num * pow(den, -1, p)) % p


def main() -> None:
    violations = 0
    rng = random.Random(20261225)
    out = {
        "task_id": "T-8566",
        "theorem": "ECDLP.R374.H1",
        "a0": A0,
        "b0": B0,
    }

    total_isos = 0
    total_disc_ok = 0
    total_j_ok = 0
    total_order_ok = 0
    total_bijection_pts_ok = 0
    total_hom_pairs = 0
    total_hom_ok = 0
    total_slope_checked = 0
    total_slope_ok = 0

    for p in PRIMES:
        if not is_prime(p):
            violations += 1
        d0 = disc_mod(A0, B0, p)
        j0 = j_inv_mod(A0, B0, p)
        if d0 == 0 or j0 in (0, 1728 % p):
            violations += 1
        pts0 = enumerate_points(A0, B0, p)
        order0 = len(pts0)

        p_hom_ok = 0
        p_order_ok = 0
        # 3 distinct random nontrivial u in F_p^* per prime -> 300 hom pairs per prime (900 total)
        us = []
        while len(us) < 3:
            u = rng.randrange(2, p - 1)
            if u not in us:
                us.append(u)

        for u in us:
            total_isos += 1
            a1 = (pow(u, 4, p) * A0) % p
            b1 = (pow(u, 6, p) * B0) % p
            d1 = disc_mod(a1, b1, p)
            j1 = j_inv_mod(a1, b1, p)
            if d1 == (pow(u, 12, p) * d0) % p:
                total_disc_ok += 1
            else:
                violations += 1
            if j1 == j0:
                total_j_ok += 1
            else:
                violations += 1

            pts1 = enumerate_points(a1, b1, p)
            if len(pts1) == order0:
                total_order_ok += 1
                p_order_ok += 1
            else:
                violations += 1

            # Exhaustive bijection check on all |E| points
            u_inv = pow(u, -1, p)
            mapped = set()
            for P in pts0:
                Q = phi_u(P, u, p)
                if phi_u(Q, u_inv, p) == P:
                    mapped.add(Q)
                    total_bijection_pts_ok += 1
                else:
                    violations += 1
            if mapped != set(pts1):
                violations += 1

            # 100 random pairs per u (300 per prime, 900 total) including forced doubling & inverse cases
            for idx in range(100):
                if idx == 0:
                    P = pts0[1]
                    Q = pts0[1]  # doubling
                elif idx == 1:
                    P = pts0[1]
                    Q = (P[0], (-P[1]) % p)  # inverse
                elif idx == 2:
                    P = pts0[1]
                    Q = None  # identity
                else:
                    P = pts0[rng.randrange(len(pts0))]
                    Q = pts0[rng.randrange(len(pts0))]
                total_hom_pairs += 1
                lhs = phi_u(ec_add(P, Q, A0, p), u, p)
                rhs = ec_add(phi_u(P, u, p), phi_u(Q, u, p), a1, p)
                if lhs == rhs:
                    total_hom_ok += 1
                    p_hom_ok += 1
                else:
                    violations += 1

                # Slope scaling check lam' == u * lam for distinct-x affine pairs and non-2-torsion doublings
                if P is not None and Q is not None:
                    pP = phi_u(P, u, p)
                    pQ = phi_u(Q, u, p)
                    if P[0] != Q[0]:
                        total_slope_checked += 1
                        lam0 = ((Q[1] - P[1]) * pow((Q[0] - P[0]) % p, -1, p)) % p
                        lam1 = ((pQ[1] - pP[1]) * pow((pQ[0] - pP[0]) % p, -1, p)) % p
                        if lam1 == (u * lam0) % p:
                            total_slope_ok += 1
                        else:
                            violations += 1
                    elif P == Q and P[1] != 0:
                        total_slope_checked += 1
                        lam0 = ((3 * P[0] * P[0] + A0) * pow((2 * P[1]) % p, -1, p)) % p
                        lam1 = ((3 * pP[0] * pP[0] + a1) * pow((2 * pP[1]) % p, -1, p)) % p
                        if lam1 == (u * lam0) % p:
                            total_slope_ok += 1
                        else:
                            violations += 1

        pref = f"p{p}"
        out[f"{pref}_order"] = order0
        out[f"{pref}_j"] = j0
        out[f"{pref}_order_matches"] = p_order_ok
        out[f"{pref}_hom_ok"] = p_hom_ok

    out["total_isos"] = total_isos
    out["total_disc_ok"] = total_disc_ok
    out["total_j_ok"] = total_j_ok
    out["total_order_ok"] = total_order_ok
    out["total_bijection_pts_ok"] = total_bijection_pts_ok
    out["total_hom_pairs"] = total_hom_pairs
    out["total_hom_ok"] = total_hom_ok
    out["total_slope_checked"] = total_slope_checked
    out["total_slope_ok"] = total_slope_ok
    out["violations"] = violations
    out["all_passed"] = violations == 0

    print(f"ECDLP_RESULT_JSON: {json.dumps(out, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
