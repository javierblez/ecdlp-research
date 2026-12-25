#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8768 (ECDLP.R1038.H2):
Tate normal form invariants (b2, b4, b6, b8, c4, c6, Delta), exact syzygy
1728 * Delta = c4^3 - c6^2, modular-curve discriminant factorizations for
X_1(4), X_1(5), X_1(6), X_1(7), j-invariant j = c4^3 / Delta, exact curve
order N * r, and exact unreduced torsion order N of P = (0, 0) across all
12 pre-verified prime-subgroup benchmark curves over p in {1009, 2029, 4099}.

Emits flat, deterministic, timing-free scalar ECDLP_RESULT_JSON.
Pure algebraic verification; no named curves or security/complexity claims.
"""

import json
import sys
import time

# All 12 pre-verified X_1(4..7) benchmark curves: (family_N, p, b, c, r, param)
CURVES = (
    # X_1(4): c = 0, param = b
    (4, 1009, 11, 0, 241, 11),
    (4, 2029, 22, 0, 509, 22),
    (4, 4099, 36, 0, 997, 36),
    # X_1(5): c = b, param = b
    (5, 1009, 21, 21, 191, 21),
    (5, 2029, 11, 11, 397, 11),
    (5, 4099, 3, 3, 809, 3),
    # X_1(6): b = c + c^2, param = c
    (6, 1009, 702, 26, 163, 26),
    (6, 2029, 110, 10, 337, 10),
    (6, 4099, 1722, 41, 683, 41),
    # X_1(7): b = d^3 - d^2, c = d^2 - d, param = d
    (7, 1009, 18, 6, 139, 3),
    (7, 2029, 100, 20, 281, 5),
    (7, 4099, 3150, 210, 571, 15),
)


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


def tate_invariants(b: int, c: int, p: int):
    a1 = (1 - c) % p
    b2 = (a1 * a1 - 4 * b) % p
    b4 = (-b * a1) % p
    b6 = (b * b) % p
    b8 = (-b * b * b) % p
    c4 = (b2 * b2 - 24 * b4) % p
    c6 = (-pow(b2, 3, p) + 36 * b2 * b4 - 216 * b6) % p
    delta = (
        -b2 * b2 * b8
        - 8 * pow(b4, 3, p)
        - 27 * b6 * b6
        + 9 * b2 * b4 * b6
    ) % p
    return b2, b4, b6, b8, c4, c6, delta


def factored_delta(fam_n: int, param: int, p: int) -> int:
    if fam_n == 4:
        b = param
        return (pow(b, 4, p) * (1 + 16 * b)) % p
    if fam_n == 5:
        b = param
        return (pow(b, 5, p) * (b * b - 11 * b - 1)) % p
    if fam_n == 6:
        c = param
        return (pow(c, 6, p) * pow(1 + c, 3, p) * (1 + 9 * c)) % p
    if fam_n == 7:
        d = param
        return (pow(d, 7, p) * pow(d - 1, 7, p) * (pow(d, 3, p) - 8 * d * d + 5 * d + 1)) % p
    raise ValueError(fam_n)


def tate_on_curve(pt, b: int, c: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    lhs = (y * y + (1 - c) * x * y - b * y) % p
    rhs = (x * x * x - b * x * x) % p
    return lhs == rhs


def tate_neg(pt, b: int, c: int, p: int):
    if pt is None:
        return None
    x, y = pt
    return (x, (-y - (1 - c) * x + b) % p)


def tate_add(p1, p2, b: int, c: int, p: int):
    """Exact general Weierstrass addition on y^2 + a1*x*y + a3*y = x^3 + a2*x^2
    with a1 = 1 - c, a2 = -b, a3 = -b, a4 = 0, a6 = 0."""
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    a1 = (1 - c) % p
    a2 = (-b) % p
    a3 = (-b) % p
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2 + a1 * x1 + a3) % p == 0:
            return None
        num = (3 * x1 * x1 + 2 * a2 * x1 - a1 * y1) % p
        den = (2 * y1 + a1 * x1 + a3) % p
        lam = (num * pow(den, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    nu = (y1 - lam * x1) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam + a1) * x3 - nu - a3) % p
    return (x3, y3)


def tate_mul_unreduced(k: int, pt, b: int, c: int, p: int):
    res = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            res = tate_add(res, cur, b, c, p)
        cur = tate_add(cur, cur, b, c, p)
        n >>= 1
    return res


def count_tate_order(b: int, c: int, p: int) -> int:
    """Count #E_{b,c}(F_p) by quadratic discriminant in y for each x in F_p."""
    a1 = (1 - c) % p
    cnt = 1  # point at infinity
    half_exp = (p - 1) // 2
    for x in range(p):
        # y^2 + (a1*x - b)*y - (x^3 - b*x^2) = 0
        lin = (a1 * x - b) % p
        rhs = (x * x * x - b * x * x) % p
        disc = (lin * lin + 4 * rhs) % p
        if disc == 0:
            cnt += 1
        elif pow(disc, half_exp, p) == 1:
            cnt += 2
    return cnt


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task": "T-8768",
        "branch": "R1038",
        "curves_total": len(CURVES),
        "no_ecdlp_security_claim": True,
    }

    syzygy_ok_all = 0
    delta_factored_ok_all = 0
    delta_nonzero_all = 0
    j_ok_all = 0
    order_ok_all = 0
    torsion_exact_ok_all = 0
    x1_7_p7_o_all = 0

    for fam_n, p, b, c, r, param in CURVES:
        tag = f"x1_{fam_n}_p{p}"
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        if not (p_prime and r_prime):
            violations += 1

        # Verify parameterization consistency
        if fam_n == 4:
            param_ok = (b == param and c == 0)
        elif fam_n == 5:
            param_ok = (b == param and c == param)
        elif fam_n == 6:
            param_ok = (c == param and b == (param + param * param) % p)
        else:  # fam_n == 7
            param_ok = (b == (param ** 3 - param ** 2) % p and c == (param ** 2 - param) % p)
        if not param_ok:
            violations += 1

        b2, b4, b6, b8, c4, c6, delta = tate_invariants(b, c, p)
        f_delta = factored_delta(fam_n, param, p)
        syz_ok = ((1728 * delta) % p == (pow(c4, 3, p) - pow(c6, 2, p)) % p)
        fac_ok = (delta == f_delta)
        nz_ok = (delta != 0)
        j_inv = (pow(c4, 3, p) * pow(delta, -1, p)) % p if nz_ok else -1
        # Cross-check j = 1728 * c4^3 / (c4^3 - c6^2)
        denom_sw = (pow(c4, 3, p) - pow(c6, 2, p)) % p
        j_sw = (1728 * pow(c4, 3, p) * pow(denom_sw, -1, p)) % p if denom_sw != 0 else -2
        j_ok = nz_ok and (j_inv == j_sw)

        group_order = count_tate_order(b, c, p)
        ord_ok = (group_order == fam_n * r)

        # Verify P = (0, 0) on curve and has EXACT unreduced order fam_n
        p0 = (0, 0)
        p0_on = tate_on_curve(p0, b, c, p)
        exact_ord_ok = p0_on
        cur = None
        for k in range(1, fam_n + 1):
            cur = tate_add(cur, p0, b, c, p)
            if k < fam_n and (cur is None or not tate_on_curve(cur, b, c, p)):
                exact_ord_ok = False
            if k == fam_n and cur is not None:
                exact_ord_ok = False
        # Cross-check via unreduced binary scalar multiplication [fam_n]P == O and [fam_n - 1]P == -P
        if tate_mul_unreduced(fam_n, p0, b, c, p) is not None:
            exact_ord_ok = False
        if tate_mul_unreduced(fam_n - 1, p0, b, c, p) != tate_neg(p0, b, c, p):
            exact_ord_ok = False

        if syz_ok:
            syzygy_ok_all += 1
        else:
            violations += 1
        if fac_ok:
            delta_factored_ok_all += 1
        else:
            violations += 1
        if nz_ok:
            delta_nonzero_all += 1
        else:
            violations += 1
        if j_ok:
            j_ok_all += 1
        else:
            violations += 1
        if ord_ok:
            order_ok_all += 1
        else:
            violations += 1
        if exact_ord_ok:
            torsion_exact_ok_all += 1
        else:
            violations += 1
        if fam_n == 7 and exact_ord_ok:
            x1_7_p7_o_all += 1

        out[f"{tag}_delta"] = delta
        out[f"{tag}_j"] = j_inv
        out[f"{tag}_order"] = group_order
        out[f"{tag}_ok"] = bool(param_ok and syz_ok and fac_ok and nz_ok and j_ok and ord_ok and exact_ord_ok)

    out.update({
        "syzygy_1728_ok": syzygy_ok_all,
        "delta_factored_ok": delta_factored_ok_all,
        "delta_nonzero_ok": delta_nonzero_all,
        "j_invariant_ok": j_ok_all,
        "group_order_ok": order_ok_all,
        "torsion_exact_order_ok": torsion_exact_ok_all,
        "x1_7_p7_is_o_ok": x1_7_p7_o_all,
        "violations": violations,
        "ok": (
            violations == 0
            and syzygy_ok_all == 12
            and delta_factored_ok_all == 12
            and delta_nonzero_all == 12
            and j_ok_all == 12
            and order_ok_all == 12
            and torsion_exact_ok_all == 12
            and x1_7_p7_o_all == 3
        ),
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8768 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON: " + compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
