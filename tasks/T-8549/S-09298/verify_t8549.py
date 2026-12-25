#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8549 (ECDLP.R407J0.H1):
Explicit cubic bijection (x^3)^(2m+1) = x on F_p (p = 3m+2) forcing
|E_b(F_p)| = p + 1 for p in {1019, 2027, 4091, 8171} and b in {1, 3, 7}.
"""

import json

PRIMES = (1019, 2027, 4091, 8171)
BS = (1, 3, 7)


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


def build_legendre_table(p: int):
    leg = [-1] * p
    leg[0] = 0
    for i in range(1, (p + 1) // 2):
        leg[(i * i) % p] = 1
    return leg


def ec_add(P, Q, p: int):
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


def main() -> None:
    violations = 0
    out = {
        "task_id": "T-8549",
        "theorem": "ECDLP.R407J0.H1",
    }

    total_elements_checked = 0
    total_cube_fwd_ok = 0
    total_cube_rev_ok = 0
    total_curves_checked = 0
    total_curves_order_ok = 0
    total_bijection_pts_ok = 0
    total_group_order_pts_checked = 0
    total_group_order_pts_ok = 0

    for p in PRIMES:
        if not is_prime(p) or p % 3 != 2:
            violations += 1
        m = (p - 2) // 3
        exp = 2 * m + 1
        if 3 * m + 2 != p:
            violations += 1

        # 1. Exhaustive cubic bijection check across all x in [0, p - 1]
        fwd_ok = 0
        rev_ok = 0
        cubes = set()
        for x in range(p):
            total_elements_checked += 1
            x3 = pow(x, 3, p)
            cubes.add(x3)
            if pow(x3, exp, p) == x:
                fwd_ok += 1
                total_cube_fwd_ok += 1
            else:
                violations += 1
            x_inv = pow(x, exp, p)
            if pow(x_inv, 3, p) == x:
                rev_ok += 1
                total_cube_rev_ok += 1
            else:
                violations += 1
        bijective_set_ok = (len(cubes) == p)
        if not bijective_set_ok:
            violations += 1

        leg = build_legendre_table(p)

        # 2. Curve order checks for b in {1, 3, 7}
        curves_ok_p = 0
        for b in BS:
            total_curves_checked += 1
            # Method A: Direct Legendre symbol count over all x in F_p
            direct_count = 1  # point at infinity
            for x in range(p):
                rhs = (x * x * x + b) % p
                lval = leg[rhs]
                if lval == 0:
                    direct_count += 1
                elif lval == 1:
                    direct_count += 2

            # Method B: Explicit bijection y -> ((y^2 - b)^(2m+1), y)
            bij_pts = []
            bij_ok = 0
            for y in range(p):
                x = pow((y * y - b) % p, exp, p)
                if (y * y - (x * x * x + b)) % p == 0:
                    bij_ok += 1
                    bij_pts.append((x, y))
                else:
                    violations += 1
            bij_count = len(set(bij_pts)) + 1
            total_bijection_pts_ok += bij_ok

            if direct_count == p + 1 and bij_count == p + 1:
                curves_ok_p += 1
                total_curves_order_ok += 1
            else:
                violations += 1

            # Method C: Live unreduced [p + 1]P = O and [p]P = -P on 10 sample points
            for idx in range(1, 11):
                P = bij_pts[(idx * 37) % p]
                total_group_order_pts_checked += 1
                neg_P = (P[0], (-P[1]) % p)
                if ec_mul_unreduced(p + 1, P, p) is None and ec_mul_unreduced(p, P, p) == neg_P:
                    total_group_order_pts_ok += 1
                else:
                    violations += 1

        pref = f"p{p}"
        out[f"{pref}_m"] = m
        out[f"{pref}_exp"] = exp
        out[f"{pref}_fwd_ok"] = fwd_ok
        out[f"{pref}_rev_ok"] = rev_ok
        out[f"{pref}_bijective_set_ok"] = bijective_set_ok
        out[f"{pref}_curves_order_p1_ok"] = curves_ok_p

    out["total_elements_checked"] = total_elements_checked
    out["total_cube_fwd_ok"] = total_cube_fwd_ok
    out["total_cube_rev_ok"] = total_cube_rev_ok
    out["total_curves_checked"] = total_curves_checked
    out["total_curves_order_ok"] = total_curves_order_ok
    out["total_bijection_pts_ok"] = total_bijection_pts_ok
    out["total_group_order_pts_checked"] = total_group_order_pts_checked
    out["total_group_order_pts_ok"] = total_group_order_pts_ok
    out["violations"] = violations
    out["all_passed"] = violations == 0

    print(f"ECDLP_RESULT_JSON: {json.dumps(out, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
