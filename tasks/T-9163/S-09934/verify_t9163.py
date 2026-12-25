#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-9163 (ECDLP.R393.H3):
Miller support vanishing, negation symmetry L_{P,Q}(-T) = -L_{-P,-Q}(T),
and exact even-embedding-degree (k = 2) denominator elimination in the reduced
Tate pairing over F_{p^2}^* = (F_p[i]/(i^2 + 1))^*.

Across 5 supersingular k = 2 curves (all p = 3 mod 4, #E(F_p) = p + 1):
  - 3 j = 1728 curves y^2 = x^3 + x (p = 1019, 1031, 1091) with twist/distortion
    map psi(x, y) = (-x, i*y) in E(F_{p^2}) having x(psi(Q)) in F_p;
  - 2 j = 0 curves y^2 = x^3 + b (p = 1019, b = 1; p = 1031, b = 2; p = 11 mod 12)
    with quadratic-twist points Q_tw = (-x', i*y') in E(F_{p^2}) mapped from
    E^{(-1)}: y'^2 = x'^3 - b over F_p, ALSO having x(Q_tw) in F_p!

For each of the 5 curves:
  1. Verifies support vanishing L_{P,Q}(P) = L_{P,Q}(Q) = L_{P,P}(P) = 0 and
     negation symmetries (cleared and affine) across 20 random triples (100 total);
  2. Verifies unreduced [r]G = O for the F_p-rational order-r generator G and
     unreduced [r]Q_base = O for the twist-lifted order-r point Q_base in E(F_{p^2});
  3. Evaluates BOTH the full Miller-loop reduced Tate pairing (dividing by
     vertical lines v_R(T) at every doubling and addition step) AND the
     denominator-eliminated reduced Tate pairing (omitting all vertical
     denominators v_R(T) completely!) across 10 seeded pairs per curve (50 pairs
     total), confirming:
       - every omitted vertical line v_R(T) lies strictly in F_p^* (imag part = 0),
       - exact bit-for-bit equality e_full(P, Q) == e_no_denom(P, Q) in F_{p^2}^*
         for 50/50 pairs,
       - non-degeneracy (g != 1, g^r = 1) and bilinearity e([u]G, [v]Q_base) = g^(u*v mod r).

Emits flat, timing-free ECDLP_RESULT_JSON on the last stdout line.
Finite arithmetic verification only; no ECDLP complexity/security claim.
"""
import json
import random
import sys
import time

SEED = 9163
CURVES = (
    ("j1728", 1019, 1, 0),   # p+1 = 1020 -> r = 17
    ("j1728", 1031, 1, 0),   # p+1 = 1032 -> r = 43
    ("j1728", 1091, 1, 0),   # p+1 = 1092 -> r = 13
    ("j0",    1019, 0, 1),   # p = 11 mod 12, twist y^2 = x^3 - 1 -> r = 17
    ("j0",    1031, 0, 2),   # p = 11 mod 12, twist y^2 = x^3 - 2 -> r = 43
)
SYM_TRIPLES_PER_CURVE = 20
TATE_PAIRS_PER_CURVE = 10


def is_prime_trial(n):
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


def largest_prime_factor(n):
    m = n
    best = 1
    d = 2
    while d * d <= m:
        while m % d == 0:
            best = d
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        best = m
    return best


def sqrt_mod_p_3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    r = pow(a, (p + 1) // 4, p)
    return r if (r * r) % p == a else None


# F_{p^2} = F_p[i]/(i^2 + 1)
def fp2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_mul(u, v, p):
    return (
        (u[0] * v[0] - u[1] * v[1]) % p,
        (u[0] * v[1] + u[1] * v[0]) % p,
    )


def fp2_inv(u, p):
    norm = (u[0] * u[0] + u[1] * u[1]) % p
    inv_n = pow(norm, -1, p)
    return ((u[0] * inv_n) % p, ((-u[1]) * inv_n) % p)


def fp2_pow(u, e, p):
    res = (1, 0)
    base = u
    k = e
    while k > 0:
        if k & 1:
            res = fp2_mul(res, base, p)
        base = fp2_mul(base, base, p)
        k >>= 1
    return res


def fp2_of(c, p):
    return (c % p, 0)


# Elliptic curve over F_p
def ec_add_fp(P, Q, a, p):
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
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k, P, a, p):
    # Unreduced double-and-add
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add_fp(R, Q, a, p)
        Q = ec_add_fp(Q, Q, a, p)
        m >>= 1
    return R


# Elliptic curve over F_{p^2} (for verifying [r]Q_base == O in E(F_{p^2}))
def ec_add_fp2(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_add(fp2_mul(fp2_of(3, p), fp2_mul(x1, x1, p), p), fp2_of(a, p), p)
        den = fp2_mul(fp2_of(2, p), y1, p)
        lam = fp2_mul(num, fp2_inv(den, p), p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p), p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p), y1, p)
    return (x3, y3)


def ec_mul_fp2(k, P, a, p):
    # Unreduced double-and-add
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add_fp2(R, Q, a, p)
        Q = ec_add_fp2(Q, Q, a, p)
        m >>= 1
    return R


def enumerate_fp(a, b, p):
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_mod_p_3mod4(rhs, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def miller_line_fp2(P_fp, Q_fp, T_fp2, a, p):
    xT, yT = T_fp2
    if P_fp is None or Q_fp is None:
        return (1, 0)
    x1, y1 = P_fp
    x2, y2 = Q_fp
    if x1 == x2 and (y1 + y2) % p == 0:
        return fp2_sub(xT, fp2_of(x1, p), p)
    if x1 == x2:
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    dy = fp2_sub(yT, fp2_of(y1, p), p)
    dx = fp2_sub(xT, fp2_of(x1, p), p)
    return fp2_sub(dy, fp2_mul(fp2_of(lam, p), dx, p), p)


def tate_both(P_fp, Q_fp2, r, a, p):
    """Compute BOTH full reduced Tate pairing AND denominator-eliminated reduced
    Tate pairing in parallel, checking that every omitted vertical denominator
    v_R(Q_fp2) = x(Q_fp2) - x_R lies strictly in F_p^* (imag part == 0)."""
    f_full = (1, 0)
    f_nod = (1, 0)
    R = P_fp
    v_in_fp_ok = True
    v_steps = 0

    for bit in bin(r)[3:]:
        l_val = miller_line_fp2(R, R, Q_fp2, a, p)
        R2 = ec_add_fp(R, R, a, p)
        f_nod = fp2_mul(fp2_mul(f_nod, f_nod, p), l_val, p)
        if R2 is not None:
            v_val = fp2_sub(Q_fp2[0], fp2_of(R2[0], p), p)
            v_steps += 1
            if v_val[1] != 0 or v_val[0] == 0:
                v_in_fp_ok = False
            f_full = fp2_mul(fp2_mul(f_full, f_full, p), fp2_mul(l_val, fp2_inv(v_val, p), p), p)
        else:
            f_full = fp2_mul(fp2_mul(f_full, f_full, p), l_val, p)
        R = R2

        if bit == "1":
            l_val = miller_line_fp2(R, P_fp, Q_fp2, a, p)
            Rnext = ec_add_fp(R, P_fp, a, p)
            f_nod = fp2_mul(f_nod, l_val, p)
            if Rnext is not None:
                v_val = fp2_sub(Q_fp2[0], fp2_of(Rnext[0], p), p)
                v_steps += 1
                if v_val[1] != 0 or v_val[0] == 0:
                    v_in_fp_ok = False
                f_full = fp2_mul(f_full, fp2_mul(l_val, fp2_inv(v_val, p), p), p)
            else:
                f_full = fp2_mul(f_full, l_val, p)
            R = Rnext

    assert R is None
    final_exp = (p * p - 1) // r
    e_full = fp2_pow(f_full, final_exp, p)
    e_nod = fp2_pow(f_nod, final_exp, p)
    return e_full, e_nod, v_in_fp_ok, v_steps


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task_id": "T-9163",
        "seed": SEED,
        "curves_total": len(CURVES),
        "sym_triples_per_curve": SYM_TRIPLES_PER_CURVE,
        "tate_pairs_per_curve": TATE_PAIRS_PER_CURVE,
        "all_curves_k2_ok": True,
        "all_support_vanishing_ok": True,
        "all_negation_symmetry_ok": True,
        "all_verticals_in_fp_ok": True,
        "all_denom_elim_exact_ok": True,
        "all_nondegenerate_ok": True,
        "all_bilinear_ok": True,
        "total_sym_triples": 0,
        "total_tate_pairs_checked": 0,
        "total_tate_pairs_equal": 0,
        "total_vertical_steps_eliminated": 0,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| kind | p | r | #E | sym/vanish | nondeg | denom_elim | bilin | v_steps |",
        file=sys.stderr,
    )
    print("|:---|---:|---:|---:|---:|:---:|---:|---:|---:|", file=sys.stderr)

    for idx, (kind, p, a, b) in enumerate(CURVES):
        prime_ok = is_prime_trial(p) and (p % 4 == 3)
        pts = enumerate_fp(a, b, p)
        order = len(pts) + 1
        ss_ok = (order == p + 1)
        r = largest_prime_factor(order)
        k2_ok = (is_prime_trial(r) and r >= 13 and (p % r != 1) and ((p * p) % r == 1))
        cofactor = order // r

        # Find order-r generator G in E(F_p)
        G = None
        for cand in pts:
            H = ec_mul_fp(cofactor, cand, a, p)
            if H is not None and ec_mul_fp(r, H, a, p) is None:
                G = H
                break

        # Construct order-r point Q_base in E(F_{p^2}) with x(Q_base) in F_p:
        #   - j=1728 (y^2=x^3+x): twist is itself via (-x, i*y)
        #   - j=0 (y^2=x^3+b): twist is E^{(-1)}: y'^2 = x'^3 - b, mapped via (-x', i*y')
        if kind == "j1728":
            Q_base = (fp2_of(-G[0], p), (0, G[1] % p))
        else:
            twist_pts = enumerate_fp(0, (-b) % p, p)
            assert len(twist_pts) + 1 == p + 1
            Gt = None
            for cand in twist_pts:
                Ht = ec_mul_fp(cofactor, cand, 0, p)
                if Ht is not None and ec_mul_fp(r, Ht, 0, p) is None:
                    Gt = Ht
                    break
            Q_base = (fp2_of(-Gt[0], p), (0, Gt[1] % p))

        # Verify Q_base lies on E(F_{p^2}) and has exact unreduced order r
        xQ, yQ = Q_base
        lhs_q = fp2_mul(yQ, yQ, p)
        rhs_q = fp2_add(
            fp2_add(fp2_mul(fp2_mul(xQ, xQ, p), xQ, p), fp2_mul(fp2_of(a, p), xQ, p), p),
            fp2_of(b, p),
            p,
        )
        q_ok = (
            G is not None
            and ec_mul_fp(r, G, a, p) is None
            and lhs_q == rhs_q
            and xQ[1] == 0
            and ec_mul_fp2(r, Q_base, a, p) is None
        )

        rng = random.Random(SEED * 1000 + idx * 53 + p)

        # 1. Support vanishing and negation symmetry checks
        sym_ok_cnt = 0
        for _ in range(SYM_TRIPLES_PER_CURVE):
            P = pts[rng.randrange(len(pts))]
            while True:
                Q = pts[rng.randrange(len(pts))]
                if Q[0] != P[0]:
                    break
            T = pts[rng.randrange(len(pts))]
            x1, y1 = P
            x2, y2 = Q
            xT, yT = T

            def L_ch(ax1, ay1, ax2, ay2, bx, by):
                return ((ax2 - ax1) * (by - ay1) - (ay2 - ay1) * (bx - ax1)) % p

            def L_tan(ax1, ay1, bx, by):
                return (2 * ay1 * (by - ay1) - (3 * ax1 * ax1 + a) * (bx - ax1)) % p

            def L_tan_conj(ax1, ay1, bx, by):
                return (2 * ay1 * (by + ay1) + (3 * ax1 * ax1 + a) * (bx - ax1)) % p

            v1 = (L_ch(x1, y1, x2, y2, x1, y1) == 0)
            v2 = (L_ch(x1, y1, x2, y2, x2, y2) == 0)
            v3 = (L_tan(x1, y1, x1, y1) == 0)
            s_ch = (L_ch(x1, y1, x2, y2, xT, (-yT) % p) == (-L_ch(x1, (-y1) % p, x2, (-y2) % p, xT, yT)) % p)
            s_tan_c = (L_tan(x1, y1, xT, (-yT) % p) == (-L_tan_conj(x1, y1, xT, yT)) % p)
            s_tan_raw = (L_tan(x1, y1, xT, (-yT) % p) == L_tan(x1, (-y1) % p, xT, yT))
            # Affine negation symmetry when 2*y1 != 0
            s_aff = True
            if y1 != 0:
                lam_c = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
                l_c_nT = ((-yT - y1) - lam_c * (xT - x1)) % p
                lam_nc = ((-y2 + y1) * pow((x2 - x1) % p, -1, p)) % p
                l_nc_T = ((yT + y1) - lam_nc * (xT - x1)) % p
                lam_t = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
                l_t_nT = ((-yT - y1) - lam_t * (xT - x1)) % p
                lam_nt = ((3 * x1 * x1 + a) * pow((-2 * y1) % p, -1, p)) % p
                l_nt_T = ((yT + y1) - lam_nt * (xT - x1)) % p
                s_aff = (l_c_nT == (-l_nc_T) % p and l_t_nT == (-l_nt_T) % p)

            if v1 and v2 and v3 and s_ch and s_tan_c and s_tan_raw and s_aff:
                sym_ok_cnt += 1
            else:
                violations += 1

        # 2. Full vs denominator-eliminated reduced Tate pairing on 10 pairs per curve
        g_full, g_nod, g_vok, _ = tate_both(G, Q_base, r, a, p)
        nondeg_ok = (
            g_full == g_nod
            and g_vok
            and g_full != (1, 0)
            and fp2_pow(g_full, r, p) == (1, 0)
        )
        if not nondeg_ok:
            violations += 1

        pairs_equal = 0
        bilin_ok = 0
        v_all_ok = g_vok
        v_steps_curve = 0
        for _ in range(TATE_PAIRS_PER_CURVE):
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            uG = ec_mul_fp(u, G, a, p)
            vQ = ec_mul_fp2(v, Q_base, a, p)
            ef, en, vok, vsteps = tate_both(uG, vQ, r, a, p)
            v_steps_curve += vsteps
            if not vok:
                v_all_ok = False
                violations += 1
            if ef == en:
                pairs_equal += 1
            else:
                violations += 1
            if en == fp2_pow(g_nod, (u * v) % r, p):
                bilin_ok += 1
            else:
                violations += 1

        local_ok = (
            prime_ok and ss_ok and k2_ok and q_ok
            and sym_ok_cnt == SYM_TRIPLES_PER_CURVE
            and nondeg_ok and v_all_ok
            and pairs_equal == TATE_PAIRS_PER_CURVE
            and bilin_ok == TATE_PAIRS_PER_CURVE
        )
        if not local_ok:
            violations += 1

        out["all_curves_k2_ok"] &= (prime_ok and ss_ok and k2_ok and q_ok)
        out["all_support_vanishing_ok"] &= (sym_ok_cnt == SYM_TRIPLES_PER_CURVE)
        out["all_negation_symmetry_ok"] &= (sym_ok_cnt == SYM_TRIPLES_PER_CURVE)
        out["all_verticals_in_fp_ok"] &= v_all_ok
        out["all_denom_elim_exact_ok"] &= (pairs_equal == TATE_PAIRS_PER_CURVE)
        out["all_nondegenerate_ok"] &= nondeg_ok
        out["all_bilinear_ok"] &= (bilin_ok == TATE_PAIRS_PER_CURVE)
        out["total_sym_triples"] += sym_ok_cnt
        out["total_tate_pairs_checked"] += TATE_PAIRS_PER_CURVE
        out["total_tate_pairs_equal"] += pairs_equal
        out["total_vertical_steps_eliminated"] += v_steps_curve

        out.update({
            f"kind{idx}": kind,
            f"p{idx}": p,
            f"r{idx}": r,
            f"order{idx}": order,
            f"sym_ok{idx}": sym_ok_cnt,
            f"nondeg_ok{idx}": nondeg_ok,
            f"pairs_equal{idx}": pairs_equal,
            f"bilin_ok{idx}": bilin_ok,
            f"v_steps{idx}": v_steps_curve,
            f"ok{idx}": local_ok,
        })

        print(
            f"| {kind} | {p} | {r} | {order} | {sym_ok_cnt}/{SYM_TRIPLES_PER_CURVE} | "
            f"{nondeg_ok} | {pairs_equal}/{TATE_PAIRS_PER_CURVE} | "
            f"{bilin_ok}/{TATE_PAIRS_PER_CURVE} | {v_steps_curve} |",
            file=sys.stderr,
        )

    all_ok = (
        violations == 0
        and out["all_curves_k2_ok"]
        and out["all_support_vanishing_ok"]
        and out["all_negation_symmetry_ok"]
        and out["all_verticals_in_fp_ok"]
        and out["all_denom_elim_exact_ok"]
        and out["all_nondegenerate_ok"]
        and out["all_bilinear_ok"]
        and out["total_tate_pairs_equal"] == len(CURVES) * TATE_PAIRS_PER_CURVE
    )
    out["violations"] = violations
    out["computation_ok"] = all_ok
    out["ok"] = all_ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9163 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"sym={out['total_sym_triples']}/{len(CURVES)*SYM_TRIPLES_PER_CURVE}, "
        f"denom_elim={out['total_tate_pairs_equal']}/{out['total_tate_pairs_checked']}, "
        f"v_steps_eliminated={out['total_vertical_steps_eliminated']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
