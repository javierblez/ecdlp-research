#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8486:
Tate pairing MOV reduction on supersingular j = 0 elliptic curves
E_b : y^2 = x^3 + b over primes p = 2 (mod 3) transferring ECDLP to F_{p^2}^*.

Explicit inline supersingular curves (p = 6*r - 1 in [10^4, 10^5], r > 500 prime):
  - c1: p = 12101, r = 2017,  E_1 : y^2 = x^3 + 1
  - c2: p = 36473, r = 6079,  E_7 : y^2 = x^3 + 7
  - c3: p = 90437, r = 15073, E_5 : y^2 = x^3 + 5

Implements exact F_{p^2} = F_p[omega]/(omega^2 + omega + 1) arithmetic,
distortion map psi(x, y) = (omega*x, y) on E_b(F_{p^2}), full Miller's
algorithm for the reduced Tate pairing e_r(P, Q) = f_{r,P}(Q)^((p^2 - 1)/r),
and finite-field BSGS in mu_r <= F_{p^2}^*.

Verifies on all 3 curves:
  (a) Exact supersingular order |E_b(F_p)| = p + 1 (by direct Legendre sum),
      embedding degree k = 2 (r | (p^2 - 1) and r nmid (p - 1)), and unreduced
      [r]P = O, [r - 1]P = -P for subgroup generator P in E_b(F_p)[r];
  (b) Non-degeneracy g = e_r(P, psi(P)) != 1 and g^r = 1 in F_{p^2}^*;
  (c) Exact bilinearity e_r([a]P, psi([b]P)) == g^(a*b mod r) across 100
      deterministic random pairs (a, b) per curve (300 pairs total);
  (d) 100% exact MOV ECDLP recovery across 30 deterministic random instances
      Q = [k]P per curve (90 instances total) by solving g^k = e_r(Q, psi(P))
      purely inside F_{p^2}^* and verifying k_rec == k_true and unreduced
      [k_rec]P == Q.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json
import math
import random

CURVES = (
    ("c1", 12101, 2017, 1),
    ("c2", 36473, 6079, 7),
    ("c3", 90437, 15073, 5),
)
BILINEAR_PAIRS = 100
MOV_INSTANCES = 30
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


# ---------- F_{p^2} = F_p[omega] / (omega^2 + omega + 1) ----------
# Element (a0, a1) represents a0 + a1*omega.
def fp2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_mul(u, v, p):
    a0, a1 = u
    b0, b1 = v
    # (a0 + a1*w)(b0 + b1*w) = (a0*b0 - a1*b1) + (a0*b1 + a1*b0 - a1*b1)*w
    return (
        (a0 * b0 - a1 * b1) % p,
        (a0 * b1 + a1 * b0 - a1 * b1) % p,
    )


def fp2_sq(u, p):
    a0, a1 = u
    return (
        (a0 * a0 - a1 * a1) % p,
        (a1 * (2 * a0 - a1)) % p,
    )


def fp2_inv(u, p):
    a0, a1 = u
    # Conj(a0 + a1*w) = (a0 - a1) - a1*w; Norm = a0^2 - a0*a1 + a1^2
    norm = (a0 * a0 - a0 * a1 + a1 * a1) % p
    inv_n = pow(norm, -1, p)
    return (((a0 - a1) * inv_n) % p, (-a1 * inv_n) % p)


def fp2_pow(u, e, p):
    res = (1, 0)
    base = u
    n = e
    while n > 0:
        if n & 1:
            res = fp2_mul(res, base, p)
        base = fp2_sq(base, p)
        n >>= 1
    return res


# ---------- Elliptic curve E_b : y^2 = x^3 + b over F_p ----------
def ec_neg(Pt, p):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def ec_add(Pt, Qt, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, Pt, p):
    """Unreduced binary scalar multiplication on E_b(F_p)."""
    acc = None
    base = Pt
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, base, p)
        base = ec_add(base, base, p)
        n >>= 1
    return acc


def distortion_psi(Pt, p):
    """Distortion map psi(x, y) = (omega * x, y) in E_b(F_{p^2})."""
    x, y = Pt
    return ((0, x % p), (y % p, 0))


def line_eval(xT, yT, lam, xQ, yQ, p):
    """Evaluate (yQ - yT) - lam*(xQ - xT) in F_{p^2} for F_p point T and F_{p^2} point Q."""
    # yQ - yT
    dy = ((yQ[0] - yT) % p, yQ[1])
    # xQ - xT
    dx = ((xQ[0] - xT) % p, xQ[1])
    return ((dy[0] - lam * dx[0]) % p, (dy[1] - lam * dx[1]) % p)


def vert_eval(xR, xQ, p):
    """Evaluate vertical line xQ - xR in F_{p^2}."""
    return ((xQ[0] - xR) % p, xQ[1])


def reduced_tate_pairing(P_fp, Q_fp2, r, p):
    """Full Miller-loop reduced Tate pairing e_r(P, Q) = f_{r,P}(Q)^((p^2 - 1)/r)
    in mu_r <= F_{p^2}^* for P in E_b(F_p)[r] and Q in E_b(F_{p^2}) \\ <P>."""
    if P_fp is None:
        return (1, 0)
    xQ, yQ = Q_fp2
    xP, yP = P_fp
    num = (1, 0)
    den = (1, 0)
    T = P_fp
    bits = bin(r)[3:]  # skip '0b1'
    for bit in bits:
        # Doubling step: T -> 2T
        xT, yT = T
        lam = (3 * xT * xT * pow((2 * yT) % p, -1, p)) % p
        x2T = (lam * lam - 2 * xT) % p
        y2T = (lam * (xT - x2T) - yT) % p
        num = fp2_mul(fp2_sq(num, p), line_eval(xT, yT, lam, xQ, yQ, p), p)
        den = fp2_mul(fp2_sq(den, p), vert_eval(x2T, xQ, p), p)
        T = (x2T, y2T)

        if bit == "1":
            xT, yT = T
            if xT == xP and (yT + yP) % p == 0:
                # Final addition T + P = O: vertical line through P and -P
                num = fp2_mul(num, vert_eval(xP, xQ, p), p)
                T = None
            else:
                if xT == xP:
                    lam = (3 * xT * xT * pow((2 * yT) % p, -1, p)) % p
                else:
                    lam = ((yP - yT) * pow((xP - xT) % p, -1, p)) % p
                x3 = (lam * lam - xT - xP) % p
                y3 = (lam * (xT - x3) - yT) % p
                num = fp2_mul(num, line_eval(xT, yT, lam, xQ, yQ, p), p)
                den = fp2_mul(den, vert_eval(x3, xQ, p), p)
                T = (x3, y3)

    assert T is None
    f_val = fp2_mul(num, fp2_inv(den, p), p)
    final_exp = (p * p - 1) // r
    return fp2_pow(f_val, final_exp, p)


def fp2_bsgs(g, h, r, p):
    """Solve g^k == h in mu_r <= F_{p^2}^* for 0 <= k < r via BSGS."""
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    baby = {}
    cur = (1, 0)
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = fp2_mul(cur, g, p)
    g_inv_m = fp2_inv(cur, p)  # g^(-m)
    gamma = h
    for q in range(m + 1):
        if gamma in baby:
            k = q * m + baby[gamma]
            if k < r and fp2_pow(g, k, p) == h:
                return k
        gamma = fp2_mul(gamma, g_inv_m, p)
    raise RuntimeError("F_{p^2}^* BSGS failed")


def exact_legendre_order_j0(b, p):
    leg = [-1] * p
    leg[0] = 0
    for y in range(1, (p - 1) // 2 + 1):
        leg[(y * y) % p] = 1
    s = 0
    for x in range(p):
        s += leg[(pow(x, 3, p) + b) % p]
    return p + 1 + s


def find_r_generator(b, r, p):
    """Find a point P of exact prime order r on E_b(F_p) with cofactor (p+1)//r."""
    cof = (p + 1) // r
    for x in range(1, p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            # p = 3 mod 4? Check both cases via Tonelli-Shanks / p=3 mod 4
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                q = p - 1
                s = 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while pow(z, (p - 1) // 2, p) != p - 1:
                    z += 1
                m, c, t, rv = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                while t != 1:
                    i, tt = 1, (t * t) % p
                    while tt != 1:
                        tt = (tt * tt) % p
                        i += 1
                    bv = pow(c, 1 << (m - i - 1), p)
                    m, c, t, rv = i, (bv * bv) % p, (t * bv * bv) % p, (rv * bv) % p
                y = rv
            cand = ec_mul_unreduced(cof, (x, y), p)
            if cand is not None and ec_mul_unreduced(r, cand, p) is None:
                return cand
    raise RuntimeError("No r-torsion generator found")


def main():
    violations = 0
    out = {
        "task_id": "T-8486",
        "bilinear_pairs_per_curve": BILINEAR_PAIRS,
        "mov_instances_per_curve": MOV_INSTANCES,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }

    all_curves_ok = True
    all_nondegenerate_ok = True
    all_bilinear_ok = True
    all_mov_ok = True
    total_bilinear_ok = 0
    total_mov_ok = 0

    for label, p, r, b in CURVES:
        # Certify supersingular curve and embedding degree k = 2
        p_ok = is_prime(p) and (p % 3 == 2) and (10000 <= p <= 100000)
        r_ok = is_prime(r) and (r > 500) and ((p + 1) % r == 0)
        emb_k2_ok = ((p * p - 1) % r == 0) and ((p - 1) % r != 0)
        order_ss = exact_legendre_order_j0(b, p)
        order_ok = (order_ss == p + 1)
        P_gen = find_r_generator(b, r, p)
        # Verify unreduced [r]P = O and [r-1]P = -P and P on curve
        gen_ok = (
            P_gen is not None
            and (P_gen[1] * P_gen[1] - (pow(P_gen[0], 3, p) + b)) % p == 0
            and ec_mul_unreduced(r, P_gen, p) is None
            and ec_mul_unreduced(r - 1, P_gen, p) == ec_neg(P_gen, p)
        )
        # Verify psi(P) lies on E_b(F_{p^2})
        psiP = distortion_psi(P_gen, p)
        psi_x, psi_y = psiP
        psi_on_curve = fp2_sq(psi_y, p) == fp2_add(fp2_mul(fp2_sq(psi_x, p), psi_x, p), (b % p, 0), p)

        curve_ok = p_ok and r_ok and emb_k2_ok and order_ok and gen_ok and psi_on_curve
        if not curve_ok:
            all_curves_ok = False
            violations += 1

        # (b) Non-degeneracy: g = e_r(P, psi(P)) != 1 and g^r == 1
        g = reduced_tate_pairing(P_gen, psiP, r, p)
        nondeg_ok = (g != (1, 0)) and (fp2_pow(g, r, p) == (1, 0))
        if not nondeg_ok:
            all_nondegenerate_ok = False
            violations += 1

        # (a) Bilinearity across 100 random (a, b) pairs
        rng = random.Random(int.from_bytes(
            hashlib.sha256(f"T-8486:{label}".encode("ascii")).digest()[:8], "big"
        ))
        bilin_ok = 0
        for _ in range(BILINEAR_PAIRS):
            a_sc = rng.randrange(1, r)
            b_sc = rng.randrange(1, r)
            aP = ec_mul_unreduced(a_sc, P_gen, p)
            bP = ec_mul_unreduced(b_sc, P_gen, p)
            lhs = reduced_tate_pairing(aP, distortion_psi(bP, p), r, p)
            rhs = fp2_pow(g, (a_sc * b_sc) % r, p)
            if lhs == rhs:
                bilin_ok += 1
                total_bilinear_ok += 1
            else:
                all_bilinear_ok = False
                violations += 1

        # (c) MOV ECDLP reduction across 30 random instances Q = [k]P
        mov_ok = 0
        for _ in range(MOV_INSTANCES):
            k_true = rng.randrange(1, r)
            Q_ec = ec_mul_unreduced(k_true, P_gen, p)
            h_fp2 = reduced_tate_pairing(Q_ec, psiP, r, p)
            k_rec = fp2_bsgs(g, h_fp2, r, p)
            if k_rec == k_true and ec_mul_unreduced(k_rec, P_gen, p) == Q_ec:
                mov_ok += 1
                total_mov_ok += 1
            else:
                all_mov_ok = False
                violations += 1

        out[f"{label}_p"] = p
        out[f"{label}_r"] = r
        out[f"{label}_b"] = b
        out[f"{label}_order_p_plus_1"] = order_ss
        out[f"{label}_gen_x"] = P_gen[0]
        out[f"{label}_gen_y"] = P_gen[1]
        out[f"{label}_tate_g0"] = g[0]
        out[f"{label}_tate_g1"] = g[1]
        out[f"{label}_curve_certified_ok"] = curve_ok
        out[f"{label}_nondegenerate_order_r_ok"] = nondeg_ok
        out[f"{label}_bilinear_ok"] = bilin_ok
        out[f"{label}_mov_recovered_ok"] = mov_ok

    out["all_curves_certified_ok"] = all_curves_ok
    out["all_nondegenerate_ok"] = all_nondegenerate_ok
    out["all_bilinear_ok"] = all_bilinear_ok
    out["all_mov_recovered_ok"] = all_mov_ok
    out["total_bilinear_checks_ok"] = total_bilinear_ok
    out["total_mov_recovered_ok"] = total_mov_ok
    out["ok"] = (
        violations == 0
        and all_curves_ok
        and all_nondegenerate_ok
        and all_bilinear_ok
        and all_mov_ok
        and total_bilinear_ok == len(CURVES) * BILINEAR_PAIRS
        and total_mov_ok == len(CURVES) * MOV_INSTANCES
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8486 Supersingular j=0 reduced Tate pairing + MOV ECDLP verifier.")
    print(
        f"bilinear={total_bilinear_ok}/{len(CURVES)*BILINEAR_PAIRS}, "
        f"mov={total_mov_ok}/{len(CURVES)*MOV_INSTANCES}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
