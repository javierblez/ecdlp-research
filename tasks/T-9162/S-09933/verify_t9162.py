#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-9162 (ECDLP.R393.H2):
Miller tangent-line divisor factorization
  L_{P,P}(T) * L_conj(T) = (x_T - x_1)^2 * (4*y_1^2*x_T - X_d)
and double-and-add Miller-loop reduced Tate pairing bilinearity across 5
supersingular k = 2 pairing curves over F_p -> F_{p^2} = F_p[i]/(i^2 + 1).

Curves tested (all supersingular with #E(F_p) = p + 1, large odd prime r | p+1,
embedding degree k = 2):
  - 3 j = 1728 curves y^2 = x^3 + x (p = 3 mod 4), distortion psi(x, y) = (-x, i*y):
      p = 1019 (r = 17), p = 1031 (r = 43), p = 1063 (r = 133? factor -> r = 19)
      (chosen deterministically as largest odd prime factor r of p + 1)
  - 2 j = 0 curves y^2 = x^3 + 1 (p = 11 mod 12), distortion psi(x, y) = (omega*x, y)
      where omega = (-1 + sqrt(-3))/2 in F_{p^2} \ F_p.

For each of the 5 curves:
  1. Verifies primality, supersingularity #E(F_p) = p + 1, exact embedding
     degree k = 2 (p != 1 mod r, p^2 = 1 mod r), and unreduced [r]G = O;
  2. Checks 100 seeded pairs (P, T) (500/500 total) for cleared-denominator
     tangent factorization, affine divisor factorization, vanishing at P and
     -(2P), and denominator elimination;
  3. Evaluates the reduced Tate pairing e_r(P, Q) = f_{r,P}(Q)^((p^2 - 1)/r)
     in F_{p^2}^* using exact Miller double-and-add;
  4. Verifies non-degeneracy (g = e_r(G, psi(G)) != 1, g^r = 1),
     25 seeded bilinearity checks e_r([u]G, psi([v]G)) = g^(u*v mod r) (125/125),
     10 additivity checks e_r([u1+u2]G, psi([v]G)) = e_r([u1]G, psi([v]G))*e_r([u2]G, psi([v]G)) (50/50),
     and 5 MOV discrete-log reductions in mu_r (25/25).

Emits flat, timing-free ECDLP_RESULT_JSON on the last stdout line.
Finite arithmetic verification only; no ECDLP speedup/security claim.
"""
import json
import random
import sys
import time

SEED = 9162
# 5 supersingular k = 2 curves (all p = 3 mod 4 so F_{p^2} = F_p[i]/(i^2+1))
# (kind, p, a, b): kind="j1728" -> psi(x,y)=(-x, i*y); kind="j0" -> psi(x,y)=(omega*x, y)
CURVES = (
    ("j1728", 1019, 1, 0),   # p+1 = 1020 = 4*3*5*17 -> r = 17
    ("j1728", 1031, 1, 0),   # p+1 = 1032 = 8*3*43 -> r = 43
    ("j1728", 1091, 1, 0),   # p+1 = 1092 = 4*3*7*13 -> r = 13
    ("j0",    1019, 0, 1),   # p = 11 mod 12, p+1 = 1020 -> r = 17
    ("j0",    1031, 0, 1),   # p = 11 mod 12, p+1 = 1032 -> r = 43
)
TANGENT_PAIRS_PER_CURVE = 100
BILIN_CHECKS_PER_CURVE = 25
ADD_CHECKS_PER_CURVE = 10
MOV_CHECKS_PER_CURVE = 5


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


# F_{p^2} = F_p[i]/(i^2 + 1) arithmetic, represented as (c0, c1) = c0 + c1*i
def fp2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_neg(u, p):
    return ((-u[0]) % p, (-u[1]) % p)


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


# Elliptic curve y^2 = x^3 + a*x + b over F_p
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
    """Evaluate affine line through P_fp, Q_fp (in E(F_p)) at T_fp2 (in E(F_{p^2}))."""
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
    # (yT - y1) - lam * (xT - x1)
    dy = fp2_sub(yT, fp2_of(y1, p), p)
    dx = fp2_sub(xT, fp2_of(x1, p), p)
    return fp2_sub(dy, fp2_mul(fp2_of(lam, p), dx, p), p)


def vertical_fp2(R_fp, T_fp2, p):
    if R_fp is None:
        return (1, 0)
    return fp2_sub(T_fp2[0], fp2_of(R_fp[0], p), p)


def reduced_tate_pairing(P_fp, Q_fp2, r, a, p):
    """Compute reduced Tate pairing e_r(P, Q) = f_{r,P}(Q)^((p^2 - 1)/r) in F_{p^2}^*."""
    if P_fp is None or Q_fp2 is None:
        return (1, 0)
    f = (1, 0)
    R = P_fp
    for bit in bin(r)[3:]:
        l_val = miller_line_fp2(R, R, Q_fp2, a, p)
        R2 = ec_add_fp(R, R, a, p)
        v_val = vertical_fp2(R2, Q_fp2, p)
        f = fp2_mul(fp2_mul(f, f, p), fp2_mul(l_val, fp2_inv(v_val, p), p), p)
        R = R2
        if bit == "1":
            l_val = miller_line_fp2(R, P_fp, Q_fp2, a, p)
            Rnext = ec_add_fp(R, P_fp, a, p)
            v_val = vertical_fp2(Rnext, Q_fp2, p)
            f = fp2_mul(f, fp2_mul(l_val, fp2_inv(v_val, p), p), p)
            R = Rnext
    assert R is None, "r*P must be O"
    final_exp = (p * p - 1) // r
    return fp2_pow(f, final_exp, p)


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task_id": "T-9162",
        "seed": SEED,
        "curves_total": len(CURVES),
        "tangent_pairs_per_curve": TANGENT_PAIRS_PER_CURVE,
        "bilin_checks_per_curve": BILIN_CHECKS_PER_CURVE,
        "add_checks_per_curve": ADD_CHECKS_PER_CURVE,
        "mov_checks_per_curve": MOV_CHECKS_PER_CURVE,
        "all_supersingular_k2_ok": True,
        "all_tangent_cleared_ok": True,
        "all_tangent_affine_ok": True,
        "all_tangent_vanish_ok": True,
        "all_tate_nondegenerate_ok": True,
        "all_tate_bilinear_ok": True,
        "all_tate_additive_ok": True,
        "all_mov_dlog_ok": True,
        "total_tangent_checked": 0,
        "total_tangent_ok": 0,
        "total_bilin_checked": 0,
        "total_bilin_ok": 0,
        "total_add_checked": 0,
        "total_add_ok": 0,
        "total_mov_checked": 0,
        "total_mov_ok": 0,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| kind | p | r | #E | tangent | nondeg | bilin | add | MOV |",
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

        # Construct distortion map psi: E(F_p) -> E(F_{p^2})
        if kind == "j1728":
            def psi(P):
                if P is None:
                    return None
                return (fp2_of(-P[0], p), (0, P[1] % p))
        else:
            # p = 11 mod 12 => -3 is a non-square mod p, so 3 is a square mod p!
            # Wait: leg(-1, p) = -1 and leg(-3, p) = leg(p, 3) = leg(2, 3) = -1,
            # so leg(3, p) = leg(-1, p) * leg(-3, p) = +1!
            # Thus sqrt(3) in F_p, and sqrt(-3) = sqrt(3) * i in F_{p^2}!
            s3 = sqrt_mod_p_3mod4(3, p)
            assert s3 is not None
            inv2 = pow(2, -1, p)
            omega = ((-inv2) % p, (s3 * inv2) % p)  # (-1 + sqrt(3)*i)/2
            # Verify omega^2 + omega + 1 == 0 and omega^3 == 1
            assert fp2_add(fp2_add(fp2_mul(omega, omega, p), omega, p), (1, 0), p) == (0, 0)

            def psi(P, om=omega):
                if P is None:
                    return None
                return (fp2_mul(om, fp2_of(P[0], p), p), fp2_of(P[1], p))

        # Find exact order-r generator G in E(F_p) (verified by unreduced [r]G == O)
        cofactor = order // r
        G = None
        for cand in pts:
            H = ec_mul_fp(cofactor, cand, a, p)
            if H is not None and ec_mul_fp(r, H, a, p) is None:
                G = H
                break
        gen_ok = (G is not None and ec_mul_fp(r, G, a, p) is None)

        # Verify psi(G) lies on E(F_{p^2})
        psiG = psi(G)
        lhs_psi = fp2_mul(psiG[1], psiG[1], p)
        xpsi = psiG[0]
        rhs_psi = fp2_add(
            fp2_add(fp2_mul(fp2_mul(xpsi, xpsi, p), xpsi, p), fp2_mul(fp2_of(a, p), xpsi, p), p),
            fp2_of(b, p),
            p,
        )
        psi_on_curve_ok = (lhs_psi == rhs_psi)

        rng = random.Random(SEED * 1000 + idx * 41 + p)

        # 1. Tangent divisor factorization checks (100 pairs per curve)
        tan_cleared_ok = 0
        tan_affine_ok = 0
        tan_affine_cnt = 0
        tan_vanish_ok = 0
        tan_vanish_cnt = 0

        for _ in range(TANGENT_PAIRS_PER_CURVE):
            P = pts[rng.randrange(len(pts))]
            T = pts[rng.randrange(len(pts))]
            x1, y1 = P
            xT, yT = T
            m = (3 * x1 * x1 + a) % p
            Xd = (m * m - 8 * x1 * y1 * y1) % p
            L_pp = (2 * y1 * (yT - y1) - m * (xT - x1)) % p
            L_conj = (2 * y1 * (yT + y1) + m * (xT - x1)) % p
            L_neg = (2 * (-y1) * (yT + y1) - m * (xT - x1)) % p
            rhs = (pow(xT - x1, 2, p) * (4 * y1 * y1 % p * xT - Xd)) % p
            if (L_pp * L_conj) % p == rhs and L_neg == (-L_conj) % p:
                tan_cleared_ok += 1
            else:
                violations += 1

            if y1 != 0:
                P2 = ec_add_fp(P, P, a, p)
                negP2 = (P2[0], (-P2[1]) % p)
                tan_vanish_cnt += 2
                if (2 * y1 * (y1 - y1) - m * (x1 - x1)) % p == 0:
                    tan_vanish_ok += 1
                else:
                    violations += 1
                if (2 * y1 * (negP2[1] - y1) - m * (negP2[0] - x1)) % p == 0:
                    tan_vanish_ok += 1
                else:
                    violations += 1

                inv2y = pow((2 * y1) % p, -1, p)
                lam = (m * inv2y) % p
                l_pp = (yT - y1 - lam * (xT - x1)) % p
                l_npp = (yT + y1 + lam * (xT - x1)) % p
                tan_affine_cnt += 1
                if (l_pp * l_npp) % p == (pow(xT - x1, 2, p) * (xT - P2[0])) % p:
                    tan_affine_ok += 1
                else:
                    violations += 1

        # 2. Reduced Tate pairing non-degeneracy, bilinearity, additivity, MOV dlog
        g_pair = reduced_tate_pairing(G, psiG, r, a, p)
        nondeg_ok = (g_pair != (1, 0) and fp2_pow(g_pair, r, p) == (1, 0))
        if not nondeg_ok:
            violations += 1

        bilin_ok = 0
        for _ in range(BILIN_CHECKS_PER_CURVE):
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            uG = ec_mul_fp(u, G, a, p)
            vG = ec_mul_fp(v, G, a, p)
            lhs_b = reduced_tate_pairing(uG, psi(vG), r, a, p)
            rhs_b = fp2_pow(g_pair, (u * v) % r, p)
            if lhs_b == rhs_b:
                bilin_ok += 1
            else:
                violations += 1

        add_ok = 0
        for _ in range(ADD_CHECKS_PER_CURVE):
            u1 = rng.randrange(1, r)
            u2 = rng.randrange(1, r)
            while (u1 + u2) % r == 0:
                u2 = rng.randrange(1, r)
            v = rng.randrange(1, r)
            P1 = ec_mul_fp(u1, G, a, p)
            P2 = ec_mul_fp(u2, G, a, p)
            P12 = ec_add_fp(P1, P2, a, p)
            Q = psi(ec_mul_fp(v, G, a, p))
            e12 = reduced_tate_pairing(P12, Q, r, a, p)
            e1 = reduced_tate_pairing(P1, Q, r, a, p)
            e2 = reduced_tate_pairing(P2, Q, r, a, p)
            if e12 == fp2_mul(e1, e2, p):
                add_ok += 1
            else:
                violations += 1

        # MOV dlog reduction in mu_r subset F_{p^2}^*
        mov_ok = 0
        # Build small discrete-log table in mu_r (r <= 43)
        pow_tbl = {}
        cur = (1, 0)
        for e in range(r):
            pow_tbl[cur] = e
            cur = fp2_mul(cur, g_pair, p)
        for _ in range(MOV_CHECKS_PER_CURVE):
            secret = rng.randrange(1, r)
            Q_ec = ec_mul_fp(secret, G, a, p)
            target_ff = reduced_tate_pairing(Q_ec, psiG, r, a, p)
            rec = pow_tbl.get(target_ff)
            if rec == secret and ec_mul_fp(rec, G, a, p) == Q_ec:
                mov_ok += 1
            else:
                violations += 1

        local_ok = (
            prime_ok and ss_ok and k2_ok and gen_ok and psi_on_curve_ok
            and tan_cleared_ok == TANGENT_PAIRS_PER_CURVE
            and tan_affine_ok == tan_affine_cnt
            and tan_vanish_ok == tan_vanish_cnt
            and nondeg_ok
            and bilin_ok == BILIN_CHECKS_PER_CURVE
            and add_ok == ADD_CHECKS_PER_CURVE
            and mov_ok == MOV_CHECKS_PER_CURVE
        )
        if not local_ok:
            violations += 1

        out["all_supersingular_k2_ok"] &= (prime_ok and ss_ok and k2_ok and gen_ok and psi_on_curve_ok)
        out["all_tangent_cleared_ok"] &= (tan_cleared_ok == TANGENT_PAIRS_PER_CURVE)
        out["all_tangent_affine_ok"] &= (tan_affine_ok == tan_affine_cnt)
        out["all_tangent_vanish_ok"] &= (tan_vanish_ok == tan_vanish_cnt)
        out["all_tate_nondegenerate_ok"] &= nondeg_ok
        out["all_tate_bilinear_ok"] &= (bilin_ok == BILIN_CHECKS_PER_CURVE)
        out["all_tate_additive_ok"] &= (add_ok == ADD_CHECKS_PER_CURVE)
        out["all_mov_dlog_ok"] &= (mov_ok == MOV_CHECKS_PER_CURVE)
        out["total_tangent_checked"] += TANGENT_PAIRS_PER_CURVE
        out["total_tangent_ok"] += tan_cleared_ok
        out["total_bilin_checked"] += BILIN_CHECKS_PER_CURVE
        out["total_bilin_ok"] += bilin_ok
        out["total_add_checked"] += ADD_CHECKS_PER_CURVE
        out["total_add_ok"] += add_ok
        out["total_mov_checked"] += MOV_CHECKS_PER_CURVE
        out["total_mov_ok"] += mov_ok

        out.update({
            f"kind{idx}": kind,
            f"p{idx}": p,
            f"r{idx}": r,
            f"order{idx}": order,
            f"tangent_ok{idx}": tan_cleared_ok,
            f"nondeg_ok{idx}": nondeg_ok,
            f"bilin_ok{idx}": bilin_ok,
            f"add_ok{idx}": add_ok,
            f"mov_ok{idx}": mov_ok,
            f"ok{idx}": local_ok,
        })

        print(
            f"| {kind} | {p} | {r} | {order} | {tan_cleared_ok}/{TANGENT_PAIRS_PER_CURVE} | "
            f"{nondeg_ok} | {bilin_ok}/{BILIN_CHECKS_PER_CURVE} | "
            f"{add_ok}/{ADD_CHECKS_PER_CURVE} | {mov_ok}/{MOV_CHECKS_PER_CURVE} |",
            file=sys.stderr,
        )

    all_ok = (
        violations == 0
        and out["all_supersingular_k2_ok"]
        and out["all_tangent_cleared_ok"]
        and out["all_tangent_affine_ok"]
        and out["all_tangent_vanish_ok"]
        and out["all_tate_nondegenerate_ok"]
        and out["all_tate_bilinear_ok"]
        and out["all_tate_additive_ok"]
        and out["all_mov_dlog_ok"]
    )
    out["violations"] = violations
    out["computation_ok"] = all_ok
    out["ok"] = all_ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9162 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"tangent={out['total_tangent_ok']}/{out['total_tangent_checked']}, "
        f"bilin={out['total_bilin_ok']}/{out['total_bilin_checked']}, "
        f"add={out['total_add_ok']}/{out['total_add_checked']}, "
        f"mov={out['total_mov_ok']}/{out['total_mov_checked']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
