#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8696 (ECDLP.R378.H3):
Twisted Edwards negation collapse and d-independent doubling over
p in {1009, 2029} and Ed25519.

Course of checks for E_{a,d}: a*x^2 + y^2 = 1 + d*x^2*y^2:
  - (x,y) + (-x,y) = (0,1) using unified addition;
  - 1 + d*x^2*y^2 = a*x^2 + y^2 and 1 - d*x^2*y^2 = 2 - a*x^2 - y^2;
  - d-independent doubling (2xy/(a*x^2+y^2),
    (y^2-a*x^2)/(2-a*x^2-y^2)) equals unified P+P;
  - Ed25519 basepoint B satisfies unreduced [l]B=O and [l-1]B=-B.

Finite arithmetic verification only; emits flat timing-free scalar
ECDLP_RESULT_JSON.  No ECDLP complexity or cryptographic security claim.
"""
import json
import sys
import time

ED_P = (1 << 255) - 19
ED_A = ED_P - 1
ED_D = (-121665 * pow(121666, -1, ED_P)) % ED_P
ED_BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
ED_BY = (4 * pow(5, -1, ED_P)) % ED_P
ED_B = (ED_BX, ED_BY)
ED_L = (1 << 252) + 27742317777372353535851937790883648493

CURVES = (
    {"name": "p1009", "p": 1009, "a": 1, "d": 11},
    {"name": "p2029", "p": 2029, "a": 1, "d": 2},
)
ED_POINTS = 200


def is_prime(n):
    if n < 2:
        return False
    if n < (1 << 40):
        if n % 2 == 0:
            return n == 2
        d = 3
        while d * d <= n:
            if n % d == 0:
                return False
            d += 2
        return True
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n % sp == 0:
            return n == sp
    d = n - 1
    s = 0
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


def sqrt_table(p):
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, y)
    return sq


def roots(val, p, sq):
    val %= p
    if val not in sq:
        return []
    y = sq[val]
    return [y] if y == 0 else [y, p - y]


def enumerate_points(p, a, d, sq):
    pts = []
    for x in range(p):
        num = (1 - a * x * x) % p
        den = (1 - d * x * x) % p
        if den == 0:
            continue
        y2 = num * pow(den, -1, p) % p
        for y in roots(y2, p, sq):
            pts.append((x, y))
    return pts


def on_curve(P, a, d, p):
    x, y = P
    return (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0


def ed_add(P, Q, a, d, p):
    x1, y1 = P
    x2, y2 = Q
    t = d * x1 * x2 % p * y1 % p * y2 % p
    Dp = (1 + t) % p
    Dm = (1 - t) % p
    if Dp == 0 or Dm == 0:
        return None
    X = (x1 * y2 + y1 * x2) % p
    Y = (y1 * y2 - a * x1 * x2) % p
    return (X * pow(Dp, -1, p) % p, Y * pow(Dm, -1, p) % p)


def ed_neg(P, p):
    return ((-P[0]) % p, P[1])


def ed_mul_unreduced(k, P, a, d, p):
    if k < 0:
        return ed_mul_unreduced(-k, ed_neg(P, p), a, d, p)
    R = (0, 1)
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ed_add(R, Q, a, d, p)
            if R is None:
                return None
        Q = ed_add(Q, Q, a, d, p)
        if Q is None:
            return None
        n >>= 1
    return R


def check_point(P, a, d, p):
    x, y = P
    if not on_curve(P, a, d, p):
        return False, False, False, False
    # Negation collapse: (x,y) + (-x,y) == (0,1)
    neg = (-x % p, y)
    neg_sum = ed_add(P, neg, a, d, p)
    neg_ok = (neg_sum == (0, 1))
    # Denominator identities
    den_plus = (1 + d * x * x * y * y) % p
    den_minus = (1 - d * x * x * y * y) % p
    ind_plus = (a * x * x + y * y) % p
    ind_minus = (2 - a * x * x - y * y) % p
    den_id_ok = (den_plus == ind_plus and den_minus == ind_minus)
    # Unified doubling P+P vs d-independent doubling
    pp = ed_add(P, P, a, d, p)
    if pp is None or ind_plus == 0 or ind_minus == 0:
        return True, neg_ok, den_id_ok, False
    x_ind = (2 * x * y) % p * pow(ind_plus, -1, p) % p
    y_ind = (y * y - a * x * x) % p * pow(ind_minus, -1, p) % p
    dbl_ok = (pp == (x_ind, y_ind) and on_curve(pp, a, d, p))
    return True, neg_ok, den_id_ok, dbl_ok


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8696",
        "theorem": "ECDLP.R378.H3",
        "ed25519_points_tested": ED_POINTS,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    total_points = 0
    total_dbl_ok = 0
    total_neg_ok = 0
    total_den_ok = 0

    for idx, spec in enumerate(CURVES):
        p, a, d = spec["p"], spec["a"], spec["d"]
        name = spec["name"]
        sq = sqrt_table(p)
        pts = enumerate_points(p, a, d, sq)
        a_sq = (pow(a % p, (p - 1) // 2, p) == 1)
        d_ns = (pow(d % p, (p - 1) // 2, p) == p - 1)
        if not (is_prime(p) and a_sq and d_ns):
            violations += 1
        curve_ok = neg_ok = den_ok = dbl_ok = 0
        for P in pts:
            c, n_ok, d_id, dbl = check_point(P, a, d, p)
            if c:
                curve_ok += 1
            else:
                violations += 1
            if n_ok:
                neg_ok += 1
            else:
                violations += 1
            if d_id:
                den_ok += 1
            else:
                violations += 1
            if dbl:
                dbl_ok += 1
            else:
                violations += 1
        out[f"{name}_affine_points"] = len(pts)
        out[f"{name}_curve_ok"] = curve_ok
        out[f"{name}_neg_collapse_ok"] = neg_ok
        out[f"{name}_den_identities_ok"] = den_ok
        out[f"{name}_d_indep_doubling_ok"] = dbl_ok
        total_points += len(pts)
        total_dbl_ok += dbl_ok
        total_neg_ok += neg_ok
        total_den_ok += den_ok
        if not (curve_ok == neg_ok == den_ok == dbl_ok == len(pts)
                and len(pts) > 0):
            violations += 1

    # Ed25519: a=-1 (square mod p), d nonsquare, basepoint B.
    ed_p = ED_P
    ed_a = ED_A
    ed_d = ED_D
    ed_p_prime = is_prime(ed_p)
    ed_l_prime = is_prime(ED_L)
    ed_a_sq = (pow(ed_a, (ed_p - 1) // 2, ed_p) == 1)
    ed_d_ns = (pow(ed_d, (ed_p - 1) // 2, ed_p) == ed_p - 1)
    ed_base_ok = on_curve(ED_B, ed_a, ed_d, ed_p)
    if not (ed_p_prime and ed_l_prime and ed_a_sq and ed_d_ns and ed_base_ok):
        violations += 1
    ell_B = ed_mul_unreduced(ED_L, ED_B, ed_a, ed_d, ed_p)
    ellm1_B = ed_mul_unreduced(ED_L - 1, ED_B, ed_a, ed_d, ed_p)
    ell_order_ok = (ell_B == (0, 1))
    ellm1_order_ok = (ellm1_B == ed_neg(ED_B, ed_p))
    if not (ell_order_ok and ellm1_order_ok):
        violations += 1

    ed_curve_ok = ed_neg_ok = ed_den_ok = ed_dbl_ok = 0
    cur = (0, 1)
    for _ in range(ED_POINTS):
        cur = ed_add(cur, ED_B, ed_a, ed_d, ed_p)
        if cur is None:
            violations += 1
            continue
        c, n_ok, d_id, dbl = check_point(cur, ed_a, ed_d, ed_p)
        if c:
            ed_curve_ok += 1
        else:
            violations += 1
        if n_ok:
            ed_neg_ok += 1
        else:
            violations += 1
        if d_id:
            ed_den_ok += 1
        else:
            violations += 1
        if dbl:
            ed_dbl_ok += 1
        else:
            violations += 1

    out.update({
        "ed25519_p_hex": hex(ed_p),
        "ed25519_ell_hex": hex(ED_L),
        "ed25519_p_prime_ok": ed_p_prime,
        "ed25519_ell_prime_ok": ed_l_prime,
        "ed25519_a_square_ok": ed_a_sq,
        "ed25519_d_nonsquare_ok": ed_d_ns,
        "ed25519_basepoint_on_curve_ok": ed_base_ok,
        "ed25519_unreduced_ell_B_is_O_ok": ell_order_ok,
        "ed25519_unreduced_ellm1_B_is_negB_ok": ellm1_order_ok,
        "ed25519_points": ED_POINTS,
        "ed25519_curve_ok": ed_curve_ok,
        "ed25519_neg_collapse_ok": ed_neg_ok,
        "ed25519_den_identities_ok": ed_den_ok,
        "ed25519_d_indep_doubling_ok": ed_dbl_ok,
    })
    total_points += ED_POINTS
    total_dbl_ok += ed_dbl_ok
    total_neg_ok += ed_neg_ok
    total_den_ok += ed_den_ok
    if not (ed_curve_ok == ed_neg_ok == ed_den_ok == ed_dbl_ok == ED_POINTS):
        violations += 1

    out.update({
        "total_points_tested": total_points,
        "total_d_indep_doubling_ok": total_dbl_ok,
        "total_neg_collapse_ok": total_neg_ok,
        "total_den_identities_ok": total_den_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and ell_order_ok
            and ellm1_order_ok
            and total_dbl_ok == total_points
            and total_neg_ok == total_points
            and total_den_ok == total_points
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8696 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
