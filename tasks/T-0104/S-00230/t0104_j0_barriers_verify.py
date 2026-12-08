#!/usr/bin/env python3
"""
Reproducible verification suite for T-0104:
ECDLP on j = 0 CM Curves y^2 = x^3 + b over Pseudo-Mersenne Primes p = 2^k - c = 1 (mod 3), h = 1.

Verifies three original proved theorems explicitly isolating a = 0, phi^2 + phi + 1 = 0, and p = 2^k - c:
  1. Exp 1 (Theorem 1): Exact a = 0 Fuss-Catalan / hypergeometric formal-group log z + (3b/7)z^7 (mod p^8),
     canonical Deuring CM lift E0/Z_p with Teichmuller beta^3 = 1 (mod p^8), unique phi-equivariant r-torsion
     splitting mod p^8, and exhaustive zero-mutual-information lift bijection on Mersenne prime p = 127.
  2. Exp 2 (Theorem 2): Exact mu_6-quotient summation polynomial Q_3(t_1, t_2; t_3) (t_i = x_i^3) over F_p,
     exact weighted top form E_2^6, exact q-binomial colon-ideal Hilbert series [B_t choose 2]_t - t^12 [B_t-6 choose 2]_t,
     exact d_reg^wt = B_t + 4 (B_t >= 8), and inhomogeneous Macaulay RREF root recovery.
  3. Exp 3 (Theorem 3): Rigid Eisenstein A_2 hexagonal lattice Lambda_lambda ~= (pi - 1) in Z[omega] with exact
     Eisenstein norm r and sqrt(2r/3) <= ||v_i||_2 <= sqrt(2r) across k = 16..256, plus rank-2 phi-augmented
     Cayley spectral-gap upper bound (2/3)(1-cos(2*pi/N_{2k})) + (1/3)(1-cos(4*pi/N_{2k})).
  4. Exp 4: Calibrated plain vs negation-map vs strictly stateless order-6 G_6 = <-1, phi> vOW Pollard rho
     across pseudo-Mersenne j = 0 family curves k = 16..24 (300 solves) + k = 28, 32 + secp256k1 (k = 256) audit.

Pure Python 3 standard library. Deterministic seeds. Final stdout line is compact JSON matching reproduce.expected.
"""

import json
import math
import random
import time


# ============================================================================
# 0. Prime-field, j=0 elliptic curve, pseudo-Mersenne generator, and RCB Z/p^kZ
# ============================================================================

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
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
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cube_root_of_unity(p: int) -> int:
    assert p % 3 == 1
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and pow(beta, 3, p) == 1:
            return beta
    raise RuntimeError("No cube root of unity")


def ec_on_j0(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add_j0(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_j0(k: int, P, p: int):
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R, Q = None, P
    while k:
        if k & 1:
            R = ec_add_j0(R, Q, p)
        Q = ec_add_j0(Q, Q, p)
        k >>= 1
    return R


def cornacchia_4p(p: int):
    """For prime p = 1 (mod 3), solve 4*p = A^2 + 3*B^2 in positive integers via Cornacchia."""
    assert p % 3 == 1
    # Find r0 with r0^2 = -3 (mod p)
    r0 = tonelli_shanks(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0  # make r0 odd so r0^2 = -3 (mod 4p)
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    B = math.isqrt(rem // 3)
    assert b * b + 3 * B * B == 4 * p
    return b, B


def j0_candidate_orders(p: int) -> list:
    """Exact 6 possible orders of y^2 = x^3 + b over F_p (p = 1 mod 3) via Eisenstein representation."""
    A, B = cornacchia_4p(p)
    # 6 traces are +-A, +-(A + 3B)/2, +-(A - 3B)/2
    traces = [A, -A, (A + 3 * B) // 2, -(A + 3 * B) // 2, (A - 3 * B) // 2, -(A - 3 * B) // 2]
    return [p + 1 - t for t in traces]


def find_pseudo_mersenne_j0_curve(bits: int, rng: random.Random, min_c: int = 1):
    """
    Deterministic generator for prime-order j=0 CM curves:
      p = 2^bits - c = 1 (mod 3) prime with smallest sparse odd c >= min_c,
      E/F_p: y^2 = x^3 + b with prime #E(F_p) = r (h = 1, r != p),
      explicit beta (beta^3 = 1 mod p) and lambda (phi(P) = [lambda]P).
    """
    base = 1 << bits
    c = min_c if (min_c & 1) else (min_c + 1)
    while True:
        p = base - c
        if p > 7 and p % 3 == 1 and is_probable_prime(p):
            orders = j0_candidate_orders(p)
            prime_orders = [r for r in orders if r != p and is_probable_prime(r)]
            if prime_orders:
                # Test b = 1, 2, 3, ... (only 6 sextic twist classes!)
                for b in range(1, 200):
                    # Find a point P on y^2 = x^3 + b
                    P = None
                    for x in range(1, 500):
                        y = tonelli_shanks((x * x * x + b) % p, p)
                        if y is not None and y != 0:
                            P = (x, y)
                            break
                    if P is None:
                        continue
                    matched_r = None
                    for r in prime_orders:
                        if ec_mul_j0(r, P, p) is None:
                            matched_r = r
                            break
                    if matched_r is not None:
                        beta = cube_root_of_unity(p)
                        lam_base = cube_root_of_unity(matched_r)
                        phiP = ((beta * P[0]) % p, P[1])
                        if ec_mul_j0(lam_base, P, p) == phiP:
                            lam = lam_base
                        else:
                            lam = (lam_base * lam_base) % matched_r
                            assert ec_mul_j0(lam, P, p) == phiP
                        n_true = rng.randrange(2, matched_r - 1)
                        Q = ec_mul_j0(n_true, P, p)
                        return {
                            "bits": bits, "c": c, "p": p, "b": b, "r": matched_r,
                            "beta": beta, "lam": lam, "P": P, "Q": Q, "n_true": n_true,
                        }
        c += 2


def rcb_add_j0_proj(P, Q, b: int, mod: int):
    """Complete division-free Renes-Costello-Batina projective addition for a = 0 over Z/mod Z."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod
    Z3 = (b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t4 = (b3 * t4) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_mul_j0_proj(k: int, P, b: int, mod: int):
    R = (0, 1, 0)
    Q = P
    while k:
        if k & 1:
            R = rcb_add_j0_proj(R, Q, b, mod)
        Q = rcb_add_j0_proj(Q, Q, b, mod)
        k >>= 1
    return R


def hensel_lift_j0_pk(P, b_l: int, p: int, k: int, x_pert: int = 0):
    pk = p ** k
    x = (P[0] + x_pert * p) % pk
    rhs = (pow(x, 3, pk) + b_l) % pk
    y = P[1] % pk
    mod_cur = p
    while mod_cur < pk:
        mod_next = min(pk, mod_cur * mod_cur)
        diff = (rhs - y * y) % mod_next
        inv2y = pow((2 * y) % mod_next, -1, mod_next)
        y = (y + diff * inv2y) % mod_next
        mod_cur = mod_next
    assert (y * y - rhs) % pk == 0
    return (x, y, 1)


def teichmuller_beta_pk(beta: int, p: int, k: int) -> int:
    """Unique Hensel lift of beta^3 = 1 (mod p) to beta_tilde^3 = 1 (mod p^k)."""
    pk = p ** k
    cur = beta % pk
    mod_cur = p
    while mod_cur < pk:
        mod_next = min(pk, mod_cur * mod_cur)
        f = (pow(cur, 3, mod_next) - 1) % mod_next
        df = (3 * cur * cur) % mod_next
        cur = (cur - f * pow(df, -1, mod_next)) % mod_next
        mod_cur = mod_next
    assert pow(cur, 3, pk) == 1 and cur % p == beta % p
    return cur


def formal_log_j0_pk(R_proj, b_l: int, p: int, k: int) -> int:
    """Exact a = 0 formal-group logarithm z + (3b/7)z^7 (mod p^k) for k <= 12, p > 7."""
    pk = p ** k
    X, Y, Z = R_proj
    assert X % p == 0 and Z % p == 0 and Y % p != 0
    z = (-X * pow(Y % pk, -1, pk)) % pk
    z7 = pow(z, 7, pk)
    return (z + 3 * b_l * pow(7, -1, pk) * z7) % pk


def hensel_torsion_j0_pk(P, r: int, b_l: int, p: int, k: int):
    x_pert = 0
    for prec in range(2, k + 1):
        mod = p ** prec
        P0 = hensel_lift_j0_pk(P, b_l, p, prec, x_pert=x_pert)
        L0 = formal_log_j0_pk(rcb_mul_j0_proj(r, P0, b_l, mod), b_l, p, prec)
        step = p ** (prec - 2)
        P1 = hensel_lift_j0_pk(P, b_l, p, prec, x_pert=x_pert + step)
        L1 = formal_log_j0_pk(rcb_mul_j0_proj(r, P1, b_l, mod), b_l, p, prec)
        p_prev = p ** (prec - 1)
        val0 = (L0 // p_prev) % p
        slope = ((L1 - L0) // p_prev) % p
        assert slope != 0
        delta = (-val0 * pow(slope, p - 2, p)) % p
        x_pert = (x_pert + delta * step) % (p ** (prec - 1))
    return hensel_lift_j0_pk(P, b_l, p, k, x_pert=x_pert)


# ============================================================================
# 1. Experiment 1 (Theorem 1): a = 0 Formal-Group Log & Canonical CM Lift mod p^8
# ============================================================================

def run_experiment_1():
    rng = random.Random(20260201)

    # 1A. Verify exact homomorphism of log_Ehat(z) = z + (3b/7)z^7 (mod p^8) and failure of raw z at O(p^7)
    hom_checked = 0
    hom_exact = 0
    raw_z_failed_at_p7 = 0
    for bits in (10, 12, 14, 16, 18):
        c = find_pseudo_mersenne_j0_curve(bits, rng)
        p, b = c["p"], c["b"]
        p8 = p ** 8
        def pt_from_z(z):
            w = 0
            for _ in range(12):
                w = (pow(z, 3, p8) + b * pow(w, 3, p8)) % p8
            return (z % p8, (-1) % p8, w % p8)
        P1 = pt_from_z(2 * p)
        P2 = pt_from_z(5 * p)
        P3 = rcb_add_j0_proj(P1, P2, b, p8)
        l1 = formal_log_j0_pk(P1, b, p, 8)
        l2 = formal_log_j0_pk(P2, b, p, 8)
        l3 = formal_log_j0_pk(P3, b, p, 8)
        hom_checked += 1
        if (l3 - l1 - l2) % p8 == 0:
            hom_exact += 1
        z1 = (-P1[0] * pow(P1[1], -1, p8)) % p8
        z2 = (-P2[0] * pow(P2[1], -1, p8)) % p8
        z3 = (-P3[0] * pow(P3[1], -1, p8)) % p8
        if (z3 - z1 - z2) % p8 != 0 and (z3 - z1 - z2) % (p ** 7) == 0:
            raw_z_failed_at_p7 += 1

    # 1B. Canonical Deuring CM lift E0: y^2 = x^3 + b (mod p^8) with Teichmuller beta_tilde^3 = 1 (mod p^8)
    # Verify unique r-torsion splitting & exact phi-equivariance sigma(phi(P)) = phi_tilde(sigma(P)) (mod p^8)
    cm_rows = []
    cm_split_ok = 0
    cm_equiv_ok = 0
    for bits in (16, 18, 20, 22, 24, 28):
        c = find_pseudo_mersenne_j0_curve(bits, rng)
        p, b, r, beta, P, Q = c["p"], c["b"], c["r"], c["beta"], c["P"], c["Q"]
        p8 = p ** 8
        beta_t = teichmuller_beta_pk(beta, p, 8)
        P_tor = hensel_torsion_j0_pk(P, r, b, p, 8)
        Q_tor = hensel_torsion_j0_pk(Q, r, b, p, 8)
        phiP_aff = ((beta * P[0]) % p, P[1])
        phiP_tor = hensel_torsion_j0_pk(phiP_aff, r, b, p, 8)
        # Apply lifted endomorphism phi_tilde(X, Y, Z) = (beta_t * X, Y, Z) to P_tor
        phi_tilde_P_tor = ((beta_t * P_tor[0]) % p8, P_tor[1] % p8, P_tor[2] % p8)
        split_ok = (
            formal_log_j0_pk(rcb_mul_j0_proj(r, P_tor, b, p8), b, p, 8) == 0
            and formal_log_j0_pk(rcb_mul_j0_proj(r, Q_tor, b, p8), b, p, 8) == 0
        )
        # Since Z = 1 for both affine-normalized lifts, compare X, Y mod p^8 directly
        equiv_ok = (phi_tilde_P_tor == phiP_tor)
        if split_ok:
            cm_split_ok += 1
        if equiv_ok:
            cm_equiv_ok += 1
        cm_rows.append({
            "bits": bits, "c": c["c"], "p": p, "b": b, "r": r,
            "mod_p8_torsion_annihilated": split_ok,
            "mod_p8_phi_equivariant": equiv_ok,
        })

    # 1C. Exhaustive lift bijection on Mersenne prime p = 2^7 - 1 = 127 (127 = 1 mod 3!)
    c_m7 = find_pseudo_mersenne_j0_curve(7, rng, min_c=1)
    assert c_m7["p"] == 127
    p_m, b_m, r_m, Q_m = c_m7["p"], c_m7["b"], c_m7["r"], c_m7["Q"]
    p2_m = p_m * p_m
    logs_m = set()
    for dx in range(p_m):
        Ql = hensel_lift_j0_pk(Q_m, b_m, p_m, 2, x_pert=dx)
        logs_m.add(formal_log_j0_pk(rcb_mul_j0_proj(r_m, Ql, b_m, p2_m), b_m, p_m, 2) // p_m)
    m7_bijection_ok = (len(logs_m) == p_m)

    return {
        "log_p8_hom_exact": f"{hom_exact}/{hom_checked}",
        "log_p8_all_exact": (hom_exact == hom_checked),
        "raw_z_fails_precisely_at_p7": (raw_z_failed_at_p7 == hom_checked),
        "canonical_cm_p8_splitting": f"{cm_split_ok}/{len(cm_rows)}",
        "canonical_cm_p8_equivariant": f"{cm_equiv_ok}/{len(cm_rows)}",
        "canonical_cm_all_ok": (cm_split_ok == len(cm_rows) and cm_equiv_ok == len(cm_rows)),
        "mersenne_p127_exhaustive_bijection": f"{len(logs_m)}/{p_m}",
        "mersenne_p127_bijection_ok": m7_bijection_ok,
        "cm_rows": cm_rows,
    }


# ============================================================================
# 2. Experiment 2 (Theorem 2): Q_3(t_1, t_2; t_3) Exact q-Binomial Macaulay Barrier
# ============================================================================

def mpoly2_add(A, B, mod):
    out = dict(A)
    for k, v in B.items():
        nv = (out.get(k, 0) + v) % mod
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def mpoly2_sub(A, B, mod):
    return mpoly2_add(A, {k: (-v) % mod for k, v in B.items()}, mod)


def mpoly2_mul(A, B, mod):
    out = {}
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            k = (i1 + i2, j1 + j2)
            nv = (out.get(k, 0) + v1 * v2) % mod
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
    return out


def mpoly2_pow(A, n, mod):
    res = {(0, 0): 1}
    base = A
    while n:
        if n & 1:
            res = mpoly2_mul(res, base, mod)
        base = mpoly2_mul(base, base, mod)
        n >>= 1
    return res


def build_Q3_sym(b: int, x3: int, beta: int, p: int):
    """Exact Q_3(t_1, t_2; t_3) = prod_{i,j in Z/3} S_3(beta^i x_1, beta^j x_2, x_3) in E_1=t_1+t_2, E_2=t_1*t_2."""
    Q = {(0, 0): 1}
    for i in range(3):
        bi = pow(beta, i, p)
        for j in range(3):
            bj = pow(beta, j, p)
            f = {
                (2, 2): (bi * bi * bj * bj) % p,
                (2, 1): (-2 * x3 * bi * bi * bj) % p,
                (1, 2): (-2 * x3 * bi * bj * bj) % p,
                (2, 0): (x3 * x3 * bi * bi) % p,
                (0, 2): (x3 * x3 * bj * bj) % p,
                (1, 1): (-2 * x3 * x3 * bi * bj) % p,
                (1, 0): (-4 * b * bi) % p,
                (0, 1): (-4 * b * bj) % p,
                (0, 0): (-4 * b * x3) % p,
            }
            Q = mpoly2_mul(Q, f, p)
    all_div3 = all(i % 3 == 0 and j % 3 == 0 for i, j in Q.keys())
    Q_t = {(i // 3, j // 3): v for (i, j), v in Q.items()}
    # Convert symmetric polynomial Q_t(t_1, t_2) to elementary symmetric (E_1, E_2)
    e1 = {(1, 0): 1, (0, 1): 1}
    e2 = {(1, 1): 1}
    rem = dict(Q_t)
    Q_sym = {}
    while rem:
        lead = max(rem.keys())
        i, j = lead
        val = rem[lead]
        k1, k2 = i - j, j
        Q_sym[(k1, k2)] = (Q_sym.get((k1, k2), 0) + val) % p
        term = mpoly2_mul(mpoly2_pow(e1, k1, p), mpoly2_pow(e2, k2, p), p)
        term = {k: (v * val) % p for k, v in term.items()}
        rem = mpoly2_sub(rem, term, p)
    Q_sym = {k: v for k, v in Q_sym.items() if v}
    return all_div3, Q_t, Q_sym


def q_binom_2(B: int) -> list:
    """Exact Gaussian q-binomial [B choose 2]_t."""
    if B < 2:
        return []
    # (1 - t^B)(1 - t^{B-1}) / ((1-t)(1-t^2))
    num = [0] * (2 * B)
    num[0] += 1
    num[B] -= 1
    num[B - 1] -= 1
    num[2 * B - 1] += 1
    for k in (1, 2):
        q = [0] * (len(num) - k)
        rem = list(num)
        for i in range(len(q)):
            q[i] = rem[i]
            rem[i] -= q[i]
            rem[i + k] += q[i]
        num = q
    return num


def newton_waring_2(B_vals: list, mod: int):
    g = [1]
    for bv in B_vals:
        ng = [0] * (len(g) + 1)
        for i, c in enumerate(g):
            ng[i + 1] = (ng[i + 1] + c) % mod
            ng[i] = (ng[i] - c * bv) % mod
        g = ng
    e1, e2 = {(1, 0): 1}, {(0, 1): 1}
    cur = [{(0, 0): 1}, {}]
    r = [{}, {}]
    for i, ci in enumerate(g):
        if ci:
            for j in range(2):
                if cur[j]:
                    r[j] = mpoly2_add(r[j], {k: (v * ci) % mod for k, v in cur[j].items()}, mod)
        if i + 1 < len(g):
            top = cur[1]
            nxt = [{}, cur[0]]
            if top:
                nxt[0] = mpoly2_add(nxt[0], {k: (-v) % mod for k, v in mpoly2_mul(top, e2, mod).items()}, mod)
                nxt[1] = mpoly2_add(nxt[1], mpoly2_mul(top, e1, mod), mod)
            cur = nxt
    return r


def monoms2_weight(d: int) -> list:
    return [(d - 2 * c2, c2) for c2 in range(d // 2 + 1)]


def monoms2_le_weight(d: int) -> list:
    out = []
    for w in range(d + 1):
        out.extend(monoms2_weight(w))
    return out


def fp_rref(rows: list, mod: int):
    pivots = {}
    for row in rows:
        r = dict(row)
        while r:
            c = min(r)
            if c in pivots:
                piv = pivots[c]
                fac = r[c]
                for pc, pv in piv.items():
                    nv = (r.get(pc, 0) - fac * pv) % mod
                    if nv:
                        r[pc] = nv
                    else:
                        r.pop(pc, None)
            else:
                inv_v = pow(r[c], mod - 2, mod)
                pivots[c] = {k: (v * inv_v) % mod for k, v in r.items()}
                break
    return pivots


def run_experiment_2():
    rng = random.Random(20260202)
    # Pseudo-Mersenne j=0 curve over p = 2^10 - 3 = 1021 (1021 = 1 mod 3!)
    c10 = find_pseudo_mersenne_j0_curve(10, rng, min_c=1)
    p, b, beta = c10["p"], c10["b"], c10["beta"]
    assert p == 1021

    # Pick distinct G_6 orbits on E/F_1021
    orbits = []
    seen_t = set()
    for x in range(1, p):
        t = pow(x, 3, p)
        if t in seen_t:
            continue
        y = tonelli_shanks((t + b) % p, p)
        if y is not None and y != 0:
            seen_t.add(t)
            orbits.append((t, (x, y)))
        if len(orbits) == 10:
            break

    # Plant a 2-orbit relation Q = P0 + phi(P1) so t(Q) decomposes into orbits 0 and 1!
    P0 = orbits[0][1]
    P1_phi = ((beta * orbits[1][1][0]) % p, orbits[1][1][1])
    Q_target = ec_add_j0(P0, P1_phi, p)
    all_div3, Q_t, Q_sym = build_Q3_sym(b, Q_target[0], beta, p)
    wtop_terms = {k: v for k, v in Q_sym.items() if k[0] + 2 * k[1] == 12}
    q3_structure_ok = (
        all_div3
        and len(Q_t) == 49
        and max(k[0] + 2 * k[1] for k in Q_sym) == 12
        and wtop_terms == {(0, 6): 1}
    )

    # Verify exact Hilbert series [B_t choose 2]_t - t^12 [B_t-6 choose 2]_t and d_reg^wt = B_t + 4 (B_t >= 8)
    colon_rows = []
    all_colon_ok = True
    all_dreg_ok = True
    e2_6 = {(0, 6): 1}
    for Bt in range(4, 13):
        # Compute u_{Bt, 0}, u_{Bt, 1} as top forms of newton_waring_2([0]*Bt)
        rs_hom = newton_waring_2([0] * Bt, p)
        gens = [(rs_hom[0], Bt), (rs_hom[1], Bt - 1), (e2_6, 12)]
        Dmax = 2 * (Bt - 2)
        pred = q_binom_2(Bt)
        if Bt >= 8:
            sub = q_binom_2(Bt - 6)
            for i, cv in enumerate(sub):
                pred[i + 12] -= cv
        emp = []
        for d in range(Dmax + 2):
            mons = monoms2_weight(d)
            idx = {m: i for i, m in enumerate(mons)}
            rows = []
            for g, wg in gens:
                if d >= wg:
                    for mult in monoms2_weight(d - wg):
                        row = {}
                        for gk, gv in g.items():
                            mk = (gk[0] + mult[0], gk[1] + mult[1])
                            row[idx[mk]] = (row.get(idx[mk], 0) + gv) % p
                        rows.append({k: v for k, v in row.items() if v})
            emp.append(len(mons) - len(fp_rref(rows, p)))
        colon_ok = (emp[:Dmax + 1] == pred and emp[Dmax + 1] == 0)
        emp_dreg = next(d for d, v in enumerate(emp) if v == 0)
        pred_dreg = (2 * (Bt - 2) + 1) if Bt < 8 else (Bt + 4)
        dreg_ok = (emp_dreg == pred_dreg)
        all_colon_ok &= colon_ok
        all_dreg_ok &= dreg_ok
        colon_rows.append({
            "B_t": Bt, "dim_quot": sum(emp), "d_reg_wt": emp_dreg, "pred_d_reg_wt": pred_dreg,
            "colon_ok": colon_ok, "dreg_ok": dreg_ok,
        })

    # Inhomogeneous Q_3_sym RREF root recovery of (E_1, E_2) = (t_0 + t_1, t_0 * t_1) for B_t = 4, 5, 6, 7
    true_E1 = (orbits[0][0] + orbits[1][0]) % p
    true_E2 = (orbits[0][0] * orbits[1][0]) % p
    inhom_rows = []
    all_inhom_ok = True
    for Bt in (4, 5, 6, 7):
        t_vals = [orbits[i][0] for i in range(Bt)]
        rs = newton_waring_2(t_vals, p)
        gens = [(rs[0], Bt), (rs[1], Bt - 1), (Q_sym, 12)]
        d_solv = None
        rec_ok = False
        for d in range(12, 2 * Bt + 14):
            mons = sorted(monoms2_le_weight(d), key=lambda m: (-(m[0] + 2 * m[1]), -m[1], -m[0]))
            idx = {m: i for i, m in enumerate(mons)}
            rows = []
            for g, wg in gens:
                if d >= wg:
                    for mult in monoms2_le_weight(d - wg):
                        row = {}
                        for gk, gv in g.items():
                            mk = (gk[0] + mult[0], gk[1] + mult[1])
                            row[idx[mk]] = (row.get(idx[mk], 0) + gv) % p
                        rows.append({k: v for k, v in row.items() if v})
            pivs = fp_rref(rows, p)
            if len(mons) - len(pivs) == 1:
                d_solv = d
                val = {idx[(0, 0)]: 1}
                for col in sorted(pivs.keys(), reverse=True):
                    row = pivs[col]
                    s = sum(v * val[k] for k, v in row.items() if k != col) % p
                    val[col] = (-s) % p
                rec_ok = (val.get(idx[(1, 0)]) == true_E1 and val.get(idx[(0, 1)]) == true_E2)
                inhom_rows.append({"B_t": Bt, "d_solv_wt": d_solv, "cols": len(mons), "recovered_exact": rec_ok})
                break
        all_inhom_ok &= (rec_ok and d_solv is not None and d_solv >= Bt - 1)

    return {
        "p_test": p,
        "Q3_t_monomials": len(Q_t),
        "Q3_sym_monomials": len(Q_sym),
        "Q3_structure_and_wtop_E2_6_ok": q3_structure_ok,
        "all_qbinom_colon_exact": all_colon_ok,
        "all_dreg_wt_exact": all_dreg_ok,
        "all_inhom_Q3_recovered": all_inhom_ok,
        "colon_rows": colon_rows,
        "inhom_rows": inhom_rows,
    }


# ============================================================================
# 3. Experiment 3 (Theorem 3): Eisenstein A_2 Lattice Rigidity & Rank-2 G_6 Spectral Barrier
# ============================================================================

def gauss_reduce_2d(v1, v2):
    """Exact 2D Lagrange-Gauss lattice reduction in Euclidean norm."""
    a, b = list(v1), list(v2)
    def norm2(u): return u[0] * u[0] + u[1] * u[1]
    def dot(u, v): return u[0] * v[0] + u[1] * v[1]
    if norm2(b) < norm2(a):
        a, b = b, a
    while True:
        na = norm2(a)
        nb = norm2(b)
        mu = (2 * dot(a, b) + na) // (2 * na) if dot(a, b) >= 0 else -((2 * (-dot(a, b)) + na) // (2 * na))
        cand = [b[0] - mu * a[0], b[1] - mu * a[1]]
        if norm2(cand) >= nb:
            break
        b = cand
        if norm2(b) < norm2(a):
            a, b = b, a
    return a, b


def eisenstein_norm(v) -> int:
    # Exact norm N(x + y*omega) = x^2 - x*y + y^2 for omega^2 + omega + 1 = 0
    x, y = v
    return x * x - x * y + y * y


def exact_g6_spectral_gap(r: int, lam: int, base_steps: list) -> float:
    all_steps = []
    lam2 = (lam * lam) % r
    for s in base_steps:
        all_steps.extend([s % r, (lam * s) % r, (lam2 * s) % r])
    m = len(all_steps)
    two_pi_over_r = 2.0 * math.pi / r
    best = 2.0
    for a in range(1, (r + 1) // 2):
        tot = 0.0
        for st in all_steps:
            tot += 1.0 - math.cos(two_pi_over_r * ((a * st) % r))
        val = tot / m
        if val < best:
            best = val
    return best


def run_experiment_3():
    rng = random.Random(20260203)

    # 3A. Rigid Eisenstein A_2 GLV lattice norm = r and sqrt(2r/3) <= ||v_i||_2 <= sqrt(2r) across k = 16..256
    glv_curves = []
    for bits in (16, 18, 20, 22, 24, 28, 32, 48, 64, 128):
        glv_curves.append(find_pseudo_mersenne_j0_curve(bits, rng))
    # Add secp256k1 (k = 256, c = 2^32 + 977)
    glv_curves.append({
        "bits": 256, "c": (1 << 32) + 977,
        "p": (1 << 256) - (1 << 32) - 977,
        "r": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
        "lam": 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72,
    })

    a2_rows = []
    all_a2_exact = True
    for c in glv_curves:
        r, lam = c["r"], c["lam"]
        # Kernel lattice Lambda_lambda = {(x, y) : x + y*lam = 0 mod r}, basis (r, 0), (-lam, 1)
        v1, v2 = gauss_reduce_2d([r, 0], [(-lam) % r, 1])
        assert (v1[0] + v1[1] * lam) % r == 0 and (v2[0] + v2[1] * lam) % r == 0
        e1 = eisenstein_norm(v1)
        e2 = eisenstein_norm(v2)
        n1_ratio = (v1[0] * v1[0] + v1[1] * v1[1]) / r
        n2_ratio = (v2[0] * v2[0] + v2[1] * v2[1]) / r
        ok = (
            e1 == r and e2 == r
            and (2.0 / 3.0 - 1e-9) <= n1_ratio <= (1.0 + 1e-9)
            and (1.0 - 1e-9) <= n2_ratio <= (5.0 / 3.0 + 1e-9)
        )
        all_a2_exact &= ok
        a2_rows.append({
            "bits": c["bits"], "c": c["c"],
            "eisenstein_norm_eq_r": (e1 == r and e2 == r),
            "v1_norm2_over_r": round(n1_ratio, 4),
            "v2_norm2_over_r": round(n2_ratio, 4),
        })

    # 3B. Rank-2 phi^2 + phi + 1 = 0 Cayley spectral-gap upper bound for G_6 * S
    spec_checked = 0
    spec_passed = 0
    max_spec_ratio = 0.0
    spec_curves = [find_pseudo_mersenne_j0_curve(bits, rng, min_c=1 + 2 * i) for bits in (11, 12, 13) for i in range(3)]
    for sc in spec_curves:
        r, lam = sc["r"], sc["lam"]
        for k_gen in (1, 2):
            N2k = int((r - 1) ** (1.0 / (2 * k_gen)))
            while (N2k + 1) ** (2 * k_gen) <= r - 1:
                N2k += 1
            while N2k ** (2 * k_gen) > r - 1:
                N2k -= 1
            if N2k < 4:
                continue
            ub = (2.0 / 3.0) * (1.0 - math.cos(2.0 * math.pi / N2k)) + (1.0 / 3.0) * (1.0 - math.cos(4.0 * math.pi / N2k))
            for _ in range(3):
                base_steps = [rng.randrange(1, r) for _ in range(k_gen)]
                gap = exact_g6_spectral_gap(r, lam, base_steps)
                spec_checked += 1
                if gap <= ub + 1e-12:
                    spec_passed += 1
                max_spec_ratio = max(max_spec_ratio, gap / ub)

    return {
        "a2_curves_checked": len(a2_rows),
        "all_a2_rigidity_exact": all_a2_exact,
        "a2_rows": a2_rows,
        "g6_spectral_passed": f"{spec_passed}/{spec_checked}",
        "all_g6_spectral_hold": (spec_checked > 0 and spec_passed == spec_checked),
        "max_g6_gap_over_rank2_ub": round(max_spec_ratio, 4),
    }


# ============================================================================
# 4. Experiment 4: Calibrated Order-6 Automorphism vOW Pollard-Rho + secp256k1
# ============================================================================

def pollard_rho_j0(P, Q, p: int, r: int, beta: int, lam: int, mode: str, seed: int, L: int = 32):
    """
    Strictly stateless vOW distinguished-point Pollard rho on j=0 curves:
      mode in {"plain", "neg", "aut6"}.
    In "aut6", canonicalizes every state to the unique minimal x in {x, beta*x, beta^2*x} with y <= (p-1)//2,
    and avoids both 2-cycles (flipped=-1, same branch) and 3-cycles (same branch with phi^1/phi^2 orbit step)
    via deterministic memoryless doubling fallback.
    """
    rng = random.Random(seed)
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    steps = []
    for _ in range(L):
        u, v = rng.randrange(r), rng.randrange(r)
        steps.append((ec_add_j0(ec_mul_j0(u, P, p), ec_mul_j0(v, Q, p), p), u, v))

    dp_mask = 0 if r < (1 << 23) else ((1 << max(1, (r.bit_length() // 4) - 2)) - 1)
    max_no_dp = 24 * (dp_mask + 1) if dp_mask > 0 else (24 * math.isqrt(r) + 4000)
    table = {}
    ec_ops = 0
    phi_ops = 0

    def canon(pt, u, v):
        nonlocal phi_ops
        if pt is None:
            return None, u, v, 1, 0
        x, y = pt
        sgn = 1
        pow_phi = 0
        if mode == "neg":
            if y > (p - 1) // 2:
                y, u, v, sgn = p - y, (-u) % r, (-v) % r, -1
        elif mode == "aut6":
            x1 = (beta * x) % p
            x2 = (beta2 * x) % p
            phi_ops += 1
            if x1 < x and x1 <= x2:
                x, u, v, pow_phi = x1, (lam * u) % r, (lam * v) % r, 1
            elif x2 < x and x2 < x1:
                x, u, v, pow_phi = x2, (lam2 * u) % r, (lam2 * v) % r, 2
            if y > (p - 1) // 2:
                y, u, v, sgn = p - y, (-u) % r, (-v) % r, -1
        return (x, y), u, v, sgn, pow_phi

    aut_scalars = [1] if mode == "plain" else ([1, r - 1] if mode == "neg" else [1, r - 1, lam, (-lam) % r, lam2, (-lam2) % r])

    for _ in range(300):
        u, v = rng.randrange(r), rng.randrange(r)
        cur = ec_add_j0(ec_mul_j0(u, P, p), ec_mul_j0(v, Q, p), p)
        cur, u, v, _, _ = canon(cur, u, v)
        no_dp = 0
        for _w in range(24 * math.isqrt(r) + 4000):
            if cur is not None:
                if (cur[0] & dp_mask) == 0:
                    no_dp = 0
                    key = cur if mode == "plain" else cur[0]
                    if key in table:
                        u0, v0 = table[key]
                        for mult in aut_scalars:
                            dv = (v - mult * v0) % r
                            if dv != 0:
                                n_cand = ((mult * u0 - u) * pow(dv, r - 2, r)) % r
                                if ec_mul_j0(n_cand, P, p) == Q:
                                    return n_cand, ec_ops, phi_ops
                        break
                    table[key] = (u, v)
                else:
                    no_dp += 1
                    if no_dp > max_no_dp:
                        break
            idx = (cur[0] % L) if cur is not None else 0
            M, du, dv = steps[idx]
            nxt = ec_add_j0(cur, M, p)
            ec_ops += 1
            nu, nv = (u + du) % r, (v + dv) % r
            nxt, nu, nv, sgn, pphi = canon(nxt, nu, nv)
            # Memoryless 2-cycle and 3-cycle escape: if next lands in same branch with nontrivial aut
            if mode in ("neg", "aut6") and nxt is not None and (nxt[0] % L) == idx and (sgn == -1 or pphi != 0):
                nxt = ec_add_j0(cur, cur, p)
                ec_ops += 1
                nxt, nu, nv, _, _ = canon(nxt, (2 * u) % r, (2 * v) % r)
            cur, u, v = nxt, nu, nv
    raise RuntimeError(f"Pollard rho ({mode}) failed to converge")


def run_experiment_4():
    rng = random.Random(20260204)
    bench_rows = []
    xs, y_plain, y_neg, y_aut6 = [], [], [], []
    all_dlogs_ok = True

    for bits in (16, 18, 20, 22, 24):
        c = find_pseudo_mersenne_j0_curve(bits, rng)
        p, r, beta, lam, P = c["p"], c["r"], c["beta"], c["lam"], c["P"]
        sr = math.sqrt(r)
        r_pl, r_ng, r_a6 = [], [], []
        for j in range(20):
            n_true = rng.randrange(2, r - 1)
            Q = ec_mul_j0(n_true, P, p)
            n1, o1, _ = pollard_rho_j0(P, Q, p, r, beta, lam, "plain", seed=1000 * bits + j)
            n2, o2, _ = pollard_rho_j0(P, Q, p, r, beta, lam, "neg", seed=2000 * bits + j)
            n3, o3, _ = pollard_rho_j0(P, Q, p, r, beta, lam, "aut6", seed=3000 * bits + j)
            all_dlogs_ok &= (n1 == n_true and n2 == n_true and n3 == n_true)
            r_pl.append(o1 / sr)
            r_ng.append(o2 / sr)
            r_a6.append(o3 / sr)
            xs.append(math.log(r))
            y_plain.append(math.log(max(1, o1)))
            y_neg.append(math.log(max(1, o2)))
            y_aut6.append(math.log(max(1, o3)))
        bench_rows.append({
            "bits": bits, "c": c["c"], "p": p, "r": r, "samples": 20,
            "c_plain": round(sum(r_pl) / len(r_pl), 4),
            "c_neg": round(sum(r_ng) / len(r_ng), 4),
            "c_aut6": round(sum(r_a6) / len(r_a6), 4),
            "speedup_aut6_vs_plain": round(sum(r_pl) / sum(r_a6), 4),
        })

    def ols(x, y):
        mx, my = sum(x) / len(x), sum(y) / len(y)
        return sum((a - mx) * (b - my) for a, b in zip(x, y)) / sum((a - mx) ** 2 for a in x)

    # Larger pseudo-Mersenne j=0 solves at k = 28 and k = 32 using aut6 vOW rho
    large_solves = []
    for bits in (28, 32):
        c = find_pseudo_mersenne_j0_curve(bits, rng)
        n_rec, ops, phis = pollard_rho_j0(c["P"], c["Q"], c["p"], c["r"], c["beta"], c["lam"], "aut6", seed=9000 + bits)
        ok = (n_rec == c["n_true"] and ec_mul_j0(n_rec, c["P"], c["p"]) == c["Q"])
        all_dlogs_ok &= ok
        large_solves.append({
            "bits": bits, "c": c["c"], "r": c["r"], "ops": ops,
            "ops_over_sqrt_r": round(ops / math.sqrt(c["r"]), 4), "verified": ok,
        })

    # Concrete secp256k1 (k = 256, c = 2^32 + 977) audit
    p_s = (1 << 256) - (1 << 32) - 977
    r_s = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    b_s = 7
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    G = (Gx, Gy)
    beta_s = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    lam_s = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    p2_s = p_s * p_s
    beta_t_s = teichmuller_beta_pk(beta_s, p_s, 2)
    G_tor = hensel_torsion_j0_pk(G, r_s, b_s, p_s, 2)
    phiG_tor = hensel_torsion_j0_pk(((beta_s * Gx) % p_s, Gy), r_s, b_s, p_s, 2)
    secp_cm_equiv = (
        formal_log_j0_pk(rcb_mul_j0_proj(r_s, G_tor, b_s, p2_s), b_s, p_s, 2) == 0
        and ((beta_t_s * G_tor[0]) % p2_s, G_tor[1] % p2_s, G_tor[2] % p2_s) == phiG_tor
    )
    log2_r_s = math.log2(r_s)
    # Theorem 2 Q_3 vs S_3 Macaulay column lower bounds at B = r^(1/2) => B_t = B/3
    log2_B_s3 = log2_r_s / 2.0
    log2_cols_S3 = 2.0 * log2_B_s3 - 2.0  # B^2 / 4
    log2_cols_Q3 = 2.0 * (log2_B_s3 - math.log2(3.0)) - 2.0  # (B/3)^2 / 4 => exactly 9x (3.17 bits) constant factor!

    c_pl_mean = sum(row["c_plain"] for row in bench_rows) / len(bench_rows)
    c_ng_mean = sum(row["c_neg"] for row in bench_rows) / len(bench_rows)
    c_a6_mean = sum(row["c_aut6"] for row in bench_rows) / len(bench_rows)

    return {
        "all_dlogs_verified": all_dlogs_ok,
        "ols_slope_plain": round(ols(xs, y_plain), 4),
        "ols_slope_neg": round(ols(xs, y_neg), 4),
        "ols_slope_aut6": round(ols(xs, y_aut6), 4),
        "mean_c_plain": round(c_pl_mean, 4),
        "mean_c_neg": round(c_ng_mean, 4),
        "mean_c_aut6": round(c_a6_mean, 4),
        "theory_c_aut6": round(math.sqrt(math.pi / 12.0), 4),
        "mean_speedup_aut6_vs_plain": round(c_pl_mean / c_a6_mean, 4),
        "theory_speedup_sqrt6": round(math.sqrt(6.0), 4),
        "bench_rows": bench_rows,
        "large_solves": large_solves,
        "secp256k1": {
            "cm_mod_p2_teichmuller_equivariant": secp_cm_equiv,
            "aut6_rho_log2_ops": round(0.5 * math.log2(math.pi * r_s / 12.0), 4),
            "S3_macaulay_log2_cols": round(log2_cols_S3, 2),
            "Q3_macaulay_log2_cols": round(log2_cols_Q3, 2),
            "Q3_vs_S3_constant_gain_bits": round(log2_cols_S3 - log2_cols_Q3, 2),
            "g6_k8_spectral_gap_log2_ub": round(math.log2(4.0 * math.pi * math.pi) - log2_r_s / 8.0, 2),
            "g6_k16_spectral_gap_log2_ub": round(math.log2(4.0 * math.pi * math.pi) - log2_r_s / 16.0, 2),
        },
    }


def main():
    t0 = time.perf_counter()
    exp1 = run_experiment_1()
    exp2 = run_experiment_2()
    exp3 = run_experiment_3()
    exp4 = run_experiment_4()
    elapsed = round(time.perf_counter() - t0, 3)

    ok = (
        exp1["log_p8_all_exact"]
        and exp1["raw_z_fails_precisely_at_p7"]
        and exp1["canonical_cm_all_ok"]
        and exp1["mersenne_p127_bijection_ok"]
        and exp2["Q3_structure_and_wtop_E2_6_ok"]
        and exp2["all_qbinom_colon_exact"]
        and exp2["all_dreg_wt_exact"]
        and exp2["all_inhom_Q3_recovered"]
        and exp3["all_a2_rigidity_exact"]
        and exp3["all_g6_spectral_hold"]
        and exp4["all_dlogs_verified"]
        and exp4["secp256k1"]["cm_mod_p2_teichmuller_equivariant"]
    )

    print(json.dumps({"exp1": exp1, "exp2": exp2, "exp3": exp3, "exp4": exp4}, indent=2))
    final_line = {
        "ok": ok,
        "elapsed_s": elapsed,
        "exp1_log_p8_all_exact": exp1["log_p8_all_exact"],
        "exp1_raw_z_fails_at_p7": exp1["raw_z_fails_precisely_at_p7"],
        "exp1_canonical_cm_p8_ok": exp1["canonical_cm_all_ok"],
        "exp1_mersenne_p127_bijection_ok": exp1["mersenne_p127_bijection_ok"],
        "exp2_Q3_wtop_E2_6_ok": exp2["Q3_structure_and_wtop_E2_6_ok"],
        "exp2_colon_hilbert_exact": exp2["all_qbinom_colon_exact"],
        "exp2_dreg_exact": exp2["all_dreg_wt_exact"],
        "exp2_inhom_Q3_recovered": exp2["all_inhom_Q3_recovered"],
        "exp3_a2_rigidity_exact": exp3["all_a2_rigidity_exact"],
        "exp3_g6_spectral_all_hold": exp3["all_g6_spectral_hold"],
        "exp4_all_dlogs_verified": exp4["all_dlogs_verified"],
        "exp4_ols_slope_aut6": exp4["ols_slope_aut6"],
        "exp4_mean_speedup_aut6": exp4["mean_speedup_aut6_vs_plain"],
        "exp4_secp256k1_cm_equiv_ok": exp4["secp256k1"]["cm_mod_p2_teichmuller_equivariant"],
    }
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()
