#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8365:
BLS-3d prime-order obstruction for 3 not dividing d and corrected Phi_{3d}(x)
subgroup order with corrected G1 cofactor 9*u^2*(3*u^2+3*u+1).

For d in {5, 7}, deterministically scans positive seeds u = 1,2,... until
  x = 3*u + 1,
  r = (x^(2d) + x^d + 1) / 3,
  p = 9*u^2*r + x,
  Phi_{3d}(x) = exact cyclotomic polynomial evaluation
are such that both p and Phi_{3d}(x) are probable prime (20-base
Miller-Rabin).  For each found seed verifies:
  1. exact factorizations/identities
       x^(2d) + x^d + 1 = 3*r,
       r = (3*u^2 + 3*u + 1) * Phi_{3d}(x),
       p = 9*u^2*r + x,
       h*Phi = p - x  with h = 9*u^2*(3*u^2 + 3*u + 1);
  2. gcd(Phi_{3d}(x), h) = 1;
  3. a concrete j=0 curve E_b: y^2 = x^3 + b over F_p and nonzero point
     G = [h]P (or point found directly) satisfying genuinely unreduced
     [Phi_{3d}(x)]G = O and [Phi_{3d}(x)-1]G = -G;
  4. cofactor clearing on deterministic points of E_b(F_p): for every
     tested point P outside the Phi-torsion subgroup ([Phi]P != O), checks
     Q = [h]P satisfies [Phi]Q = O; reports counts and whether all tested
     non-subgroup points are cleared.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r))
ECDLP or cryptographic security claim.
"""
import hashlib
import json
import math

DS = (5, 7)
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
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
    for a in SMALL_BASES:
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


def poly_div_exact(num, den):
    r = num[:]
    while r and r[-1] == 0:
        r.pop()
    qlen = len(r) - len(den) + 1
    if qlen < 0:
        raise ValueError("not divisible")
    q = [0] * qlen
    while len(r) >= len(den):
        shift = len(r) - len(den)
        coef = r[-1] // den[-1]
        q[shift] = coef
        for i in range(len(den)):
            r[i + shift] -= coef * den[i]
        while r and r[-1] == 0:
            r.pop()
    if r:
        raise ValueError("nonzero remainder")
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


_CYCLO_CACHE = {1: [-1, 1]}


def cyclotomic_low(n):
    """Exact cyclotomic polynomial Phi_n coefficients, low-to-high."""
    if n in _CYCLO_CACHE:
        return _CYCLO_CACHE[n]
    poly = [-1] + [0] * (n - 1) + [1]
    for div in range(1, n):
        if n % div == 0:
            poly = poly_div_exact(poly, cyclotomic_low(div))
    _CYCLO_CACHE[n] = poly
    return poly


def eval_poly(poly, x):
    res = 0
    for c in reversed(poly):
        res = res * x + c
    return res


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


def on_curve(pt, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, pt, p):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def main():
    violations = 0
    out = {
        "task_id": "T-8365",
        "ds_tested_str": ",".join(str(d) for d in DS),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    for d in DS:
        # Deterministically find the first positive seed u with p and Phi prime.
        found_seed = None
        u = 1
        while u < 500:
            x = 3 * u + 1
            r = (pow(x, 2 * d) + pow(x, d) + 1) // 3
            p = 9 * u * u * r + x
            phi_poly = cyclotomic_low(3 * d)
            phi = eval_poly(phi_poly, x)
            if is_probable_prime(p) and is_probable_prime(phi):
                found_seed = (u, x, r, p, phi, phi_poly)
                break
            u += 1
        if found_seed is None:
            violations += 1
            out[f"d{d}_found"] = False
            continue
        u, x, r, p, phi, phi_poly = found_seed
        q_factor = 3 * u * u + 3 * u + 1
        h = 9 * u * u * q_factor
        p_prime = is_probable_prime(p)
        phi_prime = is_probable_prime(phi)
        div3_ok = (3 * r == pow(x, 2 * d) + pow(x, d) + 1)
        factor_ok = (r == q_factor * phi)
        p_identity_ok = (p == 9 * u * u * r + x)
        cofactor_order_ok = (h * phi == p - x)
        gcd_ok = (math.gcd(phi, h) == 1)
        if not (
            p_prime and phi_prime and div3_ok and factor_ok
            and p_identity_ok and cofactor_order_ok and gcd_ok
        ):
            violations += 1

        # Find concrete j=0 curve E_b and nonzero Phi-torsion point G=[h]P.
        curve_found = None
        for b in range(1, 100):
            for px in range(1, 100):
                rhs = (px * px * px + b) % p
                if rhs == 0:
                    continue
                y = sqrt_mod(rhs, p)
                if y is None or y == 0:
                    continue
                P0 = (px, y)
                if ec_mul_unreduced(h * phi, P0, p) is not None:
                    continue
                G = ec_mul_unreduced(h, P0, p)
                if G is not None and on_curve(G, b, p) and ec_mul_unreduced(phi, G, p) is None:
                    curve_found = (b, P0, G)
                    break
            if curve_found is not None:
                break
        if curve_found is None:
            violations += 1
            out[f"d{d}_found"] = True
            out[f"d{d}_curve_found"] = False
            continue
        b, P0, G = curve_found
        G_on = on_curve(P0, b, p) and on_curve(G, b, p)
        phi_kills = ec_mul_unreduced(phi, G, p) is None
        phi_minus1_neg = ec_mul_unreduced(phi - 1, G, p) == ec_neg(G, p)
        generator_ok = (
            G_on and G is not None and phi_kills and phi_minus1_neg
        )
        if not generator_ok:
            violations += 1

        # Cofactor clearing on deterministic points of E_b(F_p).
        tested_pts = []
        ctr = 0
        while len(tested_pts) < 20 and ctr < 5000:
            ctr += 1
            px = ctr % p
            rhs = (px * px * px + b) % p
            if rhs == 0:
                continue
            y = sqrt_mod(rhs, p)
            if y is None or y == 0:
                continue
            pt = (px, y)
            if pt not in tested_pts:
                tested_pts.append(pt)
        non_subgroup_checked = 0
        non_subgroup_cleared = 0
        in_subgroup_checked = 0
        in_subgroup_cleared = 0
        for pt in tested_pts:
            Q = ec_mul_unreduced(h, pt, p)
            gone = (Q is None) or (ec_mul_unreduced(phi, Q, p) is None)
            if ec_mul_unreduced(phi, pt, p) is not None:
                non_subgroup_checked += 1
                if gone:
                    non_subgroup_cleared += 1
            else:
                in_subgroup_checked += 1
                if gone:
                    in_subgroup_cleared += 1
        clears_all_non_subgroup_ok = (
            non_subgroup_checked > 0
            and non_subgroup_cleared == non_subgroup_checked
        )
        if not clears_all_non_subgroup_ok:
            violations += 1

        out[f"d{d}_found"] = True
        out[f"d{d}_u"] = u
        out[f"d{d}_x"] = x
        out[f"d{d}_p_bits"] = p.bit_length()
        out[f"d{d}_phi_bits"] = phi.bit_length()
        out[f"d{d}_phi_degree"] = len(phi_poly) - 1
        out[f"d{d}_p_hex"] = hex(p)
        out[f"d{d}_phi_hex"] = hex(phi)
        out[f"d{d}_p_probable_prime"] = p_prime
        out[f"d{d}_phi_probable_prime"] = phi_prime
        out[f"d{d}_divisibility_factor_identity_ok"] = div3_ok and factor_ok
        out[f"d{d}_p_identity_ok"] = p_identity_ok
        out[f"d{d}_cofactor_order_h_phi_eq_p_minus_x_ok"] = cofactor_order_ok
        out[f"d{d}_gcd_phi_h_eq_1_ok"] = gcd_ok
        out[f"d{d}_curve_b"] = b
        out[f"d{d}_point_px_hex"] = hex(P0[0])
        out[f"d{d}_point_py_hex"] = hex(P0[1])
        out[f"d{d}_generator_gx_hex"] = hex(G[0])
        out[f"d{d}_generator_gy_hex"] = hex(G[1])
        out[f"d{d}_generator_on_curve_ok"] = G_on
        out[f"d{d}_unreduced_phi_order_ok"] = phi_kills and phi_minus1_neg
        out[f"d{d}_cofactor_points_tested"] = len(tested_pts)
        out[f"d{d}_non_subgroup_points_checked"] = non_subgroup_checked
        out[f"d{d}_non_subgroup_points_cleared_ok"] = non_subgroup_cleared
        out[f"d{d}_cofactor_clears_all_non_subgroup_ok"] = clears_all_non_subgroup_ok
        out[f"d{d}_in_subgroup_points_cleared_ok"] = in_subgroup_cleared
        out[f"d{d}_in_subgroup_points_checked"] = in_subgroup_checked

    out["violations"] = violations
    out["ok"] = violations == 0 and all(out.get(f"d{d}_found", False) for d in DS)
    print("T-8365 BLS-3d prime-order obstruction and corrected Phi_{3d} subgroup verifier: d=5,7.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
