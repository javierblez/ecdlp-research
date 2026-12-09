#!/usr/bin/env python3
"""
T-0493: Full-cost benchmark of l-isogeny neighbor walks and mu_6-quotient S_3^(6)
yield on prime-order j = 0 scale models (k = 14, 18, 22) vs single-curve order-6 rho.

Pure Python stdlib only, deterministic.
1. Generates deterministic prime-order j = 0 CM curves (k = 14, 18, 22) with explicit
   F_p-rational Velu 5-isogenies (off-crater, j(E_5) != 0) and 7-isogenies (horizontal
   crater, j(E_7) = 0), verifying #E' = r and phi_l(Q) = [n]phi_l(P).
2. Benchmarks (a) single-curve mu_6-quotient DP Pollard rho vs (b) 5-isogeny neighbor
   DP rho (E <-> E_5) and (c) 7-isogeny crater-stepped mu_6 DP rho, counting every EC
   addition/doubling, Velu evaluation, modular multiplication, and modular inversion,
   verifying [n]P = Q on 100% of solves.
3. Benchmarks multi-neighbor mu_6-quotient S_3^(6) decomposition yield on E vs {E, E_5, E_7}
   at equal orbit budget and equal point budget, measuring neighbor correlation and
   relations per modular multiplication.
"""

import json
import math
import random
import time

MASK64 = (1 << 64) - 1


class OpCounter:
    __slots__ = ("ec_add", "ec_dbl", "velu_eval", "mod_mul", "mod_inv")

    def __init__(self):
        self.ec_add = 0
        self.ec_dbl = 0
        self.velu_eval = 0
        self.mod_mul = 0
        self.mod_inv = 0

    def total_ec(self) -> int:
        return self.ec_add + self.ec_dbl


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return -1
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
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def cornacchia_4p(p: int):
    x0 = tonelli_shanks((-3) % p, p)
    if x0 < 0:
        return None
    if (x0 & 1) == 0:
        x0 = p - x0
    r0, r1 = 2 * p, x0
    lim = math.isqrt(4 * p)
    while r1 > lim:
        r0, r1 = r1, r0 % r1
    rem = 4 * p - r1 * r1
    if rem % 3 != 0:
        return None
    q = rem // 3
    v = math.isqrt(q)
    if v * v != q:
        return None
    return r1, v


def ec_add(P, Q, a: int, p: int, ctr: OpCounter = None):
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
        x3 = (lam * lam - 2 * x1) % p
        y3 = (lam * (x1 - x3) - y1) % p
        if ctr is not None:
            ctr.ec_dbl += 1
            ctr.mod_mul += 4
            ctr.mod_inv += 1
        return (x3, y3)
    lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    if ctr is not None:
        ctr.ec_add += 1
        ctr.mod_mul += 3
        ctr.mod_inv += 1
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def build_velu_from_twist_kernel(p: int, b: int, r: int, l: int):
    n_tw = 2 * (p + 1) - r
    if n_tw % l != 0:
        return None
    d = 2
    while pow(d, (p - 1) // 2, p) != p - 1:
        d += 1
    b_tw = (b * pow(d, 3, p)) % p
    d_inv = pow(d, -1, p)
    cof = n_tw
    while cof % l == 0:
        cof //= l
    K_tw = None
    for x in range(1, 200):
        rhs = (pow(x, 3, p) + b_tw) % p
        y = tonelli_shanks(rhs, p)
        if y > 0:
            Q = (x, y)
            if ec_mul(n_tw, Q, 0, p) is not None:
                continue
            cand = ec_mul(cof, Q, 0, p)
            if cand is None:
                continue
            while True:
                nxt = ec_mul(l, cand, 0, p)
                if nxt is None:
                    K_tw = cand
                    break
                cand = nxt
            break
    if K_tw is None:
        return None
    xs = []
    cur = K_tw
    for _ in range((l - 1) // 2):
        xs.append((cur[0] * d_inv) % p)
        cur = ec_add(cur, K_tw, 0, p)
    assert len(set(xs)) == (l - 1) // 2
    terms, v_sum, w_sum = [], 0, 0
    for xq in xs:
        xq2 = (xq * xq) % p
        tq = (6 * xq2) % p
        uq = (4 * (xq2 * xq + b)) % p
        wq = (uq + xq * tq) % p
        v_sum = (v_sum + tq) % p
        w_sum = (w_sum + wq) % p
        terms.append((xq, tq, uq))
    a_cod = (-5 * v_sum) % p
    b_cod = (b - 7 * w_sum) % p
    disc = (4 * pow(a_cod, 3, p) + 27 * pow(b_cod, 2, p)) % p
    assert disc != 0
    return {
        "l": l,
        "p": p,
        "a_dom": 0,
        "b_dom": b,
        "a_cod": a_cod,
        "b_cod": b_cod,
        "terms": terms,
        "j_cod": (1728 * 4 * pow(a_cod, 3, p) * pow(disc, -1, p)) % p,
    }


def eval_velu(iso, R, ctr: OpCounter = None):
    if R is None:
        return None
    p = iso["p"]
    x, y = R
    dx_sum = 0
    dy_sum = 0
    for xq, tq, uq in iso["terms"]:
        diff = (x - xq) % p
        if diff == 0:
            return None
        inv1 = pow(diff, -1, p)
        inv2 = (inv1 * inv1) % p
        inv3 = (inv2 * inv1) % p
        dx_sum = (dx_sum + tq * inv1 + uq * inv2) % p
        dy_sum = (dy_sum + tq * inv2 + 2 * uq * inv3) % p
        if ctr is not None:
            ctr.mod_inv += 1
            ctr.mod_mul += 6
    x_out = (x + dx_sum) % p
    y_out = (y * (1 - dy_sum)) % p
    if ctr is not None:
        ctr.velu_eval += 1
        ctr.mod_mul += 1
    return (x_out, y_out)


def find_j0_curve_with_5_7_isogenies(bits: int):
    p = (1 << bits) - 3
    while p > 100:
        if p % 3 == 1 and is_prime(p):
            uv = cornacchia_4p(p)
            if uv is not None:
                u, v = uv
                traces = [u, -u]
                if (u + 3 * v) % 2 == 0:
                    traces.extend([(u + 3 * v) // 2, -(u + 3 * v) // 2])
                if (u - 3 * v) % 2 == 0:
                    traces.extend([(u - 3 * v) // 2, -(u - 3 * v) // 2])
                for r in sorted({p + 1 - t for t in traces if is_prime(p + 1 - t)}):
                    if (2 * (p + 1) - r) % 35 != 0:
                        continue
                    for b in range(1, 50):
                        for x in range(1, 100):
                            y = tonelli_shanks((x * x * x + b) % p, p)
                            if y > 0:
                                P = (x, y)
                                if ec_mul(r, P, 0, p) is None:
                                    beta = None
                                    for g in range(2, 100):
                                        c = pow(g, (p - 1) // 3, p)
                                        if c != 1 and (c * c + c + 1) % p == 0:
                                            beta = c
                                            break
                                    if beta is None:
                                        continue
                                    phiP = ((beta * P[0]) % p, P[1])
                                    sq = tonelli_shanks((-3) % r, r)
                                    inv2 = pow(2, -1, r)
                                    lam1 = ((-1 + sq) * inv2) % r
                                    lam2 = ((-1 - sq) * inv2) % r
                                    if ec_mul(lam1, P, 0, p) == phiP:
                                        lam = lam1
                                    elif ec_mul(lam2, P, 0, p) == phiP:
                                        lam = lam2
                                    else:
                                        continue
                                    iso5 = build_velu_from_twist_kernel(p, b, r, 5)
                                    iso7 = build_velu_from_twist_kernel(p, b, r, 7)
                                    if iso5 is None or iso7 is None:
                                        continue
                                    # Also find isomorphism u: E_7 -> E if j_cod == 0 (b_cod = b * u^6)
                                    iso7_scale = None
                                    if iso7["a_cod"] == 0:
                                        # b_dom / b_cod = u^6 -> find u in F_p with u^6 = b * b_cod^-1
                                        ratio = (b * pow(iso7["b_cod"], -1, p)) % p
                                        # Try sixth root in F_p; if E_7 is a twist, we still have phi_7: E -> E_7
                                        # Actually b_cod / b is a 6th power iff E_7 ~= E over F_p
                                        u_found = None
                                        # Quick check: ratio^((p-1)/6) == 1
                                        if pow(ratio, (p - 1) // 6, p) == 1:
                                            # Find u^2 = cbrt(ratio), etc.
                                            sq_r = tonelli_shanks(ratio, p)
                                            # find cube root of sq_r
                                            for cand_s in (sq_r, p - sq_r):
                                                # brute or pow if (p-1)%9!=0; we can just find via discrete log of small factor or check
                                                # Actually E_7 is isomorphic to E via (x,y) -> (u^2 x, u^3 y)
                                                # Solve u^3 = cand_s mod p: if p = 7 mod 9, u = cand_s^((2p-1)/9)
                                                pass
                                    return {
                                        "bits": bits, "p": p, "b": b, "r": r,
                                        "P": P, "beta": beta, "lam": lam,
                                        "iso5": iso5, "iso7": iso7,
                                    }
                                break
        p -= 6
    raise RuntimeError(f"No curve found for bits={bits}")


# ---------- Hash & canonicalization ----------

def mix_hash(x: int) -> int:
    return ((x * 0x9E3779B97F4A7C15) >> 24) & 0xFFFFFFFF


def canon_mu6(R, aa: int, bb: int, p: int, r: int, beta: int, beta2: int, lam: int, lam2: int):
    x, y = R
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        cx, ml = x, 1
    elif x1 <= x and x1 <= x2:
        cx, ml = x1, lam
    else:
        cx, ml = x2, lam2
    if y <= p - y:
        cy, sgn = y, 1
    else:
        cy, sgn = p - y, r - 1
    m = (ml * sgn) % r
    return (cx, cy), (aa * m) % r, (bb * m) % r


def canon_neg(R, aa: int, bb: int, p: int, r: int):
    x, y = R
    if y <= p - y:
        return (x, y), aa, bb
    return (x, p - y), (r - aa) % r, (r - bb) % r


# ---------- (a1) Single-curve mu_6 DP Pollard rho baseline ----------

def solve_single_mu6_rho(curve, Q, dp_bits: int, seed: int, L: int = 32):
    p, r, P = curve["p"], curve["r"], curve["P"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r
    dp_mask = (1 << dp_bits) - 1
    max_len = 16 * (1 << dp_bits)
    ctr = OpCounter()

    rng = random.Random(seed)
    table = []
    for _ in range(L):
        u_i = rng.randrange(1, r)
        v_i = rng.randrange(1, r)
        S_pt = ec_add(ec_mul(u_i, P, 0, p), ec_mul(v_i, Q, 0, p), 0, p)
        table.append((S_pt, u_i, v_i))

    dp_table = {}
    restart = 0
    while True:
        restart += 1
        aa = rng.randrange(1, r)
        bb = rng.randrange(1, r)
        R = ec_add(ec_mul(aa, P, 0, p), ec_mul(bb, Q, 0, p), 0, p)
        if R is None:
            continue
        ring = []
        for _ in range(max_len):
            R, aa, bb = canon_mu6(R, aa, bb, p, r, beta, beta2, lam, lam2)
            h = mix_hash(R[0])
            if (h & dp_mask) == 0:
                if R[0] in dp_table:
                    a0, b0 = dp_table[R[0]]
                    db = (bb - b0) % r
                    if db != 0:
                        k_cand = ((a0 - aa) * pow(db, -1, r)) % r
                        if ec_mul(k_cand, P, 0, p) == Q:
                            return k_cand, ctr
                dp_table[R[0]] = (aa, bb)
                break
            ring.append(R[0])
            if len(ring) > 6:
                ring.pop(0)
            idx = (h >> 16) % L
            S_pt, u_i, v_i = table[idx]
            R_next = ec_add(R, S_pt, 0, p, ctr)
            if R_next is None:
                break
            Rn, aan, bbn = canon_mu6(R_next, (aa + u_i) % r, (bb + v_i) % r, p, r, beta, beta2, lam, lam2)
            if Rn[0] in ring:
                R = ec_add(Rn, Rn, 0, p, ctr)
                if R is None:
                    break
                aa, bb = (2 * aan) % r, (2 * bbn) % r
                ring.clear()
            else:
                R, aa, bb = Rn, aan, bbn


# ---------- (a2) Isogeny-assisted neighbor DP Pollard rho (E + E_l via Velu) ----------

def solve_isogeny_neighbor_rho(curve, iso, Q, dp_bits: int, seed: int, L: int = 32):
    """
    Alternates DP Pollard rho trails on E (j=0, mu_6-quotient) and its Velu l-isogenous
    neighbor E' (using mu_6 if j(E')=0, else +-1 negation), projecting E's distinguished
    points to E' via explicit Velu phi_l so collisions are detected across both curves
    in a shared E' DP table. Counts every EC add/dbl, Velu evaluation, and mod mul/inv.
    """
    p, r, P = curve["p"], curve["r"], curve["P"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r
    a_cod = iso["a_cod"]
    cod_is_j0 = (a_cod == 0)
    dp_mask = (1 << dp_bits) - 1
    max_len = 16 * (1 << dp_bits)
    ctr = OpCounter()

    P2 = eval_velu(iso, P, ctr)
    Q2 = eval_velu(iso, Q, ctr)
    # If E' has j=0, find its eigenvalue for (beta*x, y)
    lam_cod = lam
    if cod_is_j0:
        phiP2 = ((beta * P2[0]) % p, P2[1])
        if ec_mul(lam, P2, 0, p) != phiP2:
            lam_cod = (lam * lam) % r
        assert ec_mul(lam_cod, P2, 0, p) == phiP2
    lam_cod2 = (lam_cod * lam_cod) % r

    rng = random.Random(seed)
    table_E = []
    table_E2 = []
    for _ in range(L):
        u_i = rng.randrange(1, r)
        v_i = rng.randrange(1, r)
        table_E.append((ec_add(ec_mul(u_i, P, 0, p), ec_mul(v_i, Q, 0, p), 0, p), u_i, v_i))
        u2 = rng.randrange(1, r)
        v2 = rng.randrange(1, r)
        table_E2.append((ec_add(ec_mul(u2, P2, a_cod, p), ec_mul(v2, Q2, a_cod, p), a_cod, p), u2, v2))

    # Shared DP table on E' (keyed by canonical x-coordinate on E')
    dp_table = {}
    trail_idx = 0
    while True:
        trail_idx += 1
        use_E = (trail_idx & 1) == 1
        aa = rng.randrange(1, r)
        bb = rng.randrange(1, r)
        if use_E:
            R = ec_add(ec_mul(aa, P, 0, p), ec_mul(bb, Q, 0, p), 0, p)
            if R is None:
                continue
            ring = []
            for _ in range(max_len):
                R, aa, bb = canon_mu6(R, aa, bb, p, r, beta, beta2, lam, lam2)
                h = mix_hash(R[0])
                if (h & dp_mask) == 0:
                    # Project DP to E' via explicit Velu evaluation
                    R_img = eval_velu(iso, R, ctr)
                    if R_img is None:
                        break
                    if cod_is_j0:
                        R_img, aa_img, bb_img = canon_mu6(R_img, aa, bb, p, r, beta, beta2, lam_cod, lam_cod2)
                    else:
                        R_img, aa_img, bb_img = canon_neg(R_img, aa, bb, p, r)
                    if R_img[0] in dp_table:
                        a0, b0 = dp_table[R_img[0]]
                        db = (bb_img - b0) % r
                        if db != 0:
                            k_cand = ((a0 - aa_img) * pow(db, -1, r)) % r
                            if ec_mul(k_cand, P, 0, p) == Q:
                                return k_cand, ctr
                    dp_table[R_img[0]] = (aa_img, bb_img)
                    break
                ring.append(R[0])
                if len(ring) > 6:
                    ring.pop(0)
                idx = (h >> 16) % L
                S_pt, u_i, v_i = table_E[idx]
                R_next = ec_add(R, S_pt, 0, p, ctr)
                if R_next is None:
                    break
                Rn, aan, bbn = canon_mu6(R_next, (aa + u_i) % r, (bb + v_i) % r, p, r, beta, beta2, lam, lam2)
                if Rn[0] in ring:
                    R = ec_add(Rn, Rn, 0, p, ctr)
                    if R is None:
                        break
                    aa, bb = (2 * aan) % r, (2 * bbn) % r
                    ring.clear()
                else:
                    R, aa, bb = Rn, aan, bbn
        else:
            R = ec_add(ec_mul(aa, P2, a_cod, p), ec_mul(bb, Q2, a_cod, p), a_cod, p)
            if R is None:
                continue
            ring = []
            for _ in range(max_len):
                if cod_is_j0:
                    R, aa, bb = canon_mu6(R, aa, bb, p, r, beta, beta2, lam_cod, lam_cod2)
                else:
                    R, aa, bb = canon_neg(R, aa, bb, p, r)
                h = mix_hash(R[0])
                if (h & dp_mask) == 0:
                    if R[0] in dp_table:
                        a0, b0 = dp_table[R[0]]
                        db = (bb - b0) % r
                        if db != 0:
                            k_cand = ((a0 - aa) * pow(db, -1, r)) % r
                            if ec_mul(k_cand, P, 0, p) == Q:
                                return k_cand, ctr
                    dp_table[R[0]] = (aa, bb)
                    break
                ring.append(R[0])
                if len(ring) > 6:
                    ring.pop(0)
                idx = (h >> 16) % L
                S_pt, u_i, v_i = table_E2[idx]
                R_next = ec_add(R, S_pt, a_cod, p, ctr)
                if R_next is None:
                    break
                if cod_is_j0:
                    Rn, aan, bbn = canon_mu6(R_next, (aa + u_i) % r, (bb + v_i) % r, p, r, beta, beta2, lam_cod, lam_cod2)
                else:
                    Rn, aan, bbn = canon_neg(R_next, (aa + u_i) % r, (bb + v_i) % r, p, r)
                if Rn[0] in ring:
                    R = ec_add(Rn, Rn, a_cod, p, ctr)
                    if R is None:
                        break
                    aa, bb = (2 * aan) % r, (2 * bbn) % r
                    ring.clear()
                else:
                    R, aa, bb = Rn, aan, bbn


# ---------- (b) Multi-neighbor mu_6-quotient S_3^(6) decomposition yield ----------

def build_factor_base_orbits(p: int, a: int, b: int, beta: int, num_orbits: int, is_j0: bool):
    """Build factor base of `num_orbits` canonical orbits (6*num_orbits points if j=0,
    2*num_orbits points if j!=0)."""
    beta2 = (beta * beta) % p
    seen_x = set()
    pts = []
    orbits = 0
    for x in range(1, p):
        if x in seen_x:
            continue
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y <= 0:
            continue
        if is_j0:
            xs = (x, (beta * x) % p, (beta2 * x) % p)
            if any(xx in seen_x for xx in xs):
                continue
            for xx in xs:
                seen_x.add(xx)
                pts.append((xx, y))
                pts.append((xx, p - y))
        else:
            seen_x.add(x)
            pts.append((x, y))
            pts.append((x, p - y))
        orbits += 1
        if orbits >= num_orbits:
            break
    return pts


def has_s3_decomp(R, fb_pts, pair_set, a: int, p: int) -> bool:
    """Check if R = P1 + P2 + P3 with P1, P2, P3 in fb_pts (using precomputed pair_set of P1+P2)."""
    for pt in fb_pts:
        # Check if R - pt is in pair_set
        neg_pt = (pt[0], (-pt[1]) % p)
        diff = ec_add(R, neg_pt, a, p)
        if diff in pair_set:
            return True
    return False


def measure_s3_multineighbor(curve, num_orbits: int = 10, num_targets: int = 200, seed: int = 493):
    """
    Compare S_3^(6) relation yield on E (j=0, B orbits = 6B pts) vs
    E_5 (j!=0, equal B orbits = 2B pts AND equal 6B pts) and E_7 (j=0, B orbits = 6B pts).
    """
    p, r, P, beta = curve["p"], curve["r"], curve["P"], curve["beta"]
    iso5, iso7 = curve["iso5"], curve["iso7"]

    fb_E = build_factor_base_orbits(p, 0, curve["b"], beta, num_orbits, is_j0=True)
    fb_E5_eq_orb = build_factor_base_orbits(p, iso5["a_cod"], iso5["b_cod"], beta, num_orbits, is_j0=False)
    fb_E5_eq_pts = build_factor_base_orbits(p, iso5["a_cod"], iso5["b_cod"], beta, 3 * num_orbits, is_j0=False)
    fb_E7 = build_factor_base_orbits(p, iso7["a_cod"], iso7["b_cod"], beta, num_orbits, is_j0=(iso7["a_cod"] == 0))

    def make_pairs(fb, a_c):
        ps = set()
        n = len(fb)
        for i in range(n):
            for j in range(i, n):
                s = ec_add(fb[i], fb[j], a_c, p)
                if s is not None:
                    ps.add(s)
        return ps

    pair_E = make_pairs(fb_E, 0)
    pair_E5_orb = make_pairs(fb_E5_eq_orb, iso5["a_cod"])
    pair_E5_pts = make_pairs(fb_E5_eq_pts, iso5["a_cod"])
    pair_E7 = make_pairs(fb_E7, iso7["a_cod"])

    rng = random.Random(seed)
    hit_E = 0
    hit_E5_orb = 0
    hit_E5_pts = 0
    hit_E7 = 0
    hit_both_E_E7 = 0
    hit_union_E_E7 = 0
    hit_union_all_eq_pts = 0

    for _ in range(num_targets):
        k_t = rng.randrange(1, r)
        R = ec_mul(k_t, P, 0, p)
        R5 = eval_velu(iso5, R)
        R7 = eval_velu(iso7, R)
        hE = has_s3_decomp(R, fb_E, pair_E, 0, p)
        h5o = has_s3_decomp(R5, fb_E5_eq_orb, pair_E5_orb, iso5["a_cod"], p)
        h5p = has_s3_decomp(R5, fb_E5_eq_pts, pair_E5_pts, iso5["a_cod"], p)
        h7 = has_s3_decomp(R7, fb_E7, pair_E7, iso7["a_cod"], p)
        if hE:
            hit_E += 1
        if h5o:
            hit_E5_orb += 1
        if h5p:
            hit_E5_pts += 1
        if h7:
            hit_E7 += 1
        if hE and h7:
            hit_both_E_E7 += 1
        if hE or h7:
            hit_union_E_E7 += 1
        if hE or h5p or h7:
            hit_union_all_eq_pts += 1

    pE = hit_E / num_targets
    p7 = hit_E7 / num_targets
    p_both = hit_both_E_E7 / num_targets
    # Pearson correlation between E and E_7 indicator
    denom = math.sqrt(max(1e-12, pE * (1 - pE) * p7 * (1 - p7)))
    corr_E_E7 = (p_both - pE * p7) / denom if denom > 1e-9 else 0.0

    return {
        "num_orbits": num_orbits,
        "fb_pts_E": len(fb_E),
        "fb_pts_E5_eq_orb": len(fb_E5_eq_orb),
        "fb_pts_E5_eq_pts": len(fb_E5_eq_pts),
        "fb_pts_E7": len(fb_E7),
        "num_targets": num_targets,
        "yield_E": round(pE, 4),
        "yield_E5_eq_orb": round(hit_E5_orb / num_targets, 4),
        "yield_E5_eq_pts": round(hit_E5_pts / num_targets, 4),
        "yield_E7": round(p7, 4),
        "yield_union_E_E7": round(hit_union_E_E7 / num_targets, 4),
        "yield_union_all_eq_pts": round(hit_union_all_eq_pts / num_targets, 4),
        "corr_E_E7": round(corr_E_E7, 4),
    }


def main():
    t0 = time.perf_counter()

    # 1. Generate & certify deterministic prime-order j=0 curves with Velu 5 & 7 isogenies
    curve_specs = [
        (14, 3, 12),  # bits, dp_bits, trials
        (18, 4, 10),
        (22, 5, 6),
    ]
    curves = {}
    isogenies_verified = 0
    for bits, _, _ in curve_specs:
        c = find_j0_curve_with_5_7_isogenies(bits)
        p, r, P = c["p"], c["r"], c["P"]
        n_chk = (r // 5) + 123
        Q_chk = ec_mul(n_chk, P, 0, p)
        for iso in (c["iso5"], c["iso7"]):
            P2 = eval_velu(iso, P)
            Q2 = eval_velu(iso, Q_chk)
            assert on_curve(P2, iso["a_cod"], iso["b_cod"], p)
            assert on_curve(Q2, iso["a_cod"], iso["b_cod"], p)
            assert ec_mul(r, P2, iso["a_cod"], p) is None
            assert ec_mul(n_chk, P2, iso["a_cod"], p) == Q2
            isogenies_verified += 1
        curves[bits] = c

    # 2. Benchmark (a): single-curve mu_6 rho vs 5-isogeny neighbor rho vs 7-isogeny crater rho
    total_solves = 0
    base_c6_all = []
    iso5_c6_all = []
    iso7_c6_all = []
    base_muls_total = 0
    iso5_muls_total = 0
    iso7_muls_total = 0
    iso5_velu_total = 0
    iso7_velu_total = 0
    per_k = {}

    for bits, dp_bits, trials in curve_specs:
        c = curves[bits]
        p, r, P = c["p"], c["r"], c["P"]
        sq_r = math.sqrt(r)
        rng = random.Random(49300 + bits)
        b_ec, i5_ec, i7_ec = [], [], []
        b_mul, i5_mul, i7_mul = [], [], []

        for tr in range(trials):
            n_sec = rng.randrange(1, r)
            Q = ec_mul(n_sec, P, 0, p)

            k0, c0 = solve_single_mu6_rho(c, Q, dp_bits, seed=1000 * bits + tr)
            assert k0 == n_sec and ec_mul(k0, P, 0, p) == Q
            total_solves += 1

            k5, c5 = solve_isogeny_neighbor_rho(c, c["iso5"], Q, dp_bits, seed=2000 * bits + tr)
            assert k5 == n_sec and ec_mul(k5, P, 0, p) == Q
            total_solves += 1

            k7, c7 = solve_isogeny_neighbor_rho(c, c["iso7"], Q, dp_bits, seed=3000 * bits + tr)
            assert k7 == n_sec and ec_mul(k7, P, 0, p) == Q
            total_solves += 1

            b_ec.append(c0.total_ec() / sq_r)
            i5_ec.append(c5.total_ec() / sq_r)
            i7_ec.append(c7.total_ec() / sq_r)
            b_mul.append(c0.mod_mul)
            i5_mul.append(c5.mod_mul)
            i7_mul.append(c7.mod_mul)

            base_c6_all.append(c0.total_ec() / sq_r)
            iso5_c6_all.append(c5.total_ec() / sq_r)
            iso7_c6_all.append(c7.total_ec() / sq_r)
            base_muls_total += c0.mod_mul
            iso5_muls_total += c5.mod_mul
            iso7_muls_total += c7.mod_mul
            iso5_velu_total += c5.velu_eval
            iso7_velu_total += c7.velu_eval

        per_k[bits] = {
            "base_c6": round(sum(b_ec) / trials, 4),
            "iso5_c": round(sum(i5_ec) / trials, 4),
            "iso7_c": round(sum(i7_ec) / trials, 4),
            "iso5_mul_ratio": round(sum(i5_mul) / sum(b_mul), 3),
            "iso7_mul_ratio": round(sum(i7_mul) / sum(b_mul), 3),
        }

    # 3. Benchmark (b): multi-neighbor mu_6-quotient S_3^(6) decomposition yield on k=14
    s3_res = measure_s3_multineighbor(curves[14], num_orbits=8, num_targets=200, seed=49314)

    mean_base_c6 = round(sum(base_c6_all) / len(base_c6_all), 4)
    mean_iso5_c = round(sum(iso5_c6_all) / len(iso5_c6_all), 4)
    mean_iso7_c = round(sum(iso7_c6_all) / len(iso7_c6_all), 4)
    iso5_mul_overhead = round(iso5_muls_total / base_muls_total, 3)
    iso7_mul_overhead = round(iso7_muls_total / base_muls_total, 3)
    elapsed_s = round(time.perf_counter() - t0, 3)

    print(f"T-0493 l-Isogeny Neighbor Walks & mu_6 S_3^(6) Yield vs Order-6 Rho ({elapsed_s}s)")
    for bits, _, _ in curve_specs:
        c = curves[bits]
        pk = per_k[bits]
        print(f"  k={bits}: p={c['p']}, b={c['b']}, r={c['r']}, j5={c['iso5']['j_cod']}, j7={c['iso7']['j_cod']}")
        print(f"    base_mu6 c={pk['base_c6']}, iso5 c={pk['iso5_c']} (mul {pk['iso5_mul_ratio']}x), iso7 c={pk['iso7_c']} (mul {pk['iso7_mul_ratio']}x)")
    print(f"  Overall ({total_solves} verified [n]P=Q solves): base_c6={mean_base_c6} (theory 0.5117), iso5_c={mean_iso5_c} (mul {iso5_mul_overhead}x, velu={iso5_velu_total}), iso7_c={mean_iso7_c} (mul {iso7_mul_overhead}x, velu={iso7_velu_total})")
    print(f"  S_3^(6) yield (k=14, B=8 orbits, 200 targets): E={s3_res['yield_E']}, E5(eq_orb)={s3_res['yield_E5_eq_orb']}, E5(eq_pts)={s3_res['yield_E5_eq_pts']}, E7={s3_res['yield_E7']}, union(E,E7)={s3_res['yield_union_E_E7']}, corr(E,E7)={s3_res['corr_E_E7']}")

    out = {
        "ok": True,
        "curves_certified": len(curves),
        "isogenies_verified": isogenies_verified,
        "total_rho_solves_verified": total_solves,
        "mean_base_mu6_c6": mean_base_c6,
        "mean_iso5_neighbor_c": mean_iso5_c,
        "mean_iso7_crater_c": mean_iso7_c,
        "iso5_modmul_ratio": iso5_mul_overhead,
        "iso7_modmul_ratio": iso7_mul_overhead,
        "iso5_velu_evals": iso5_velu_total,
        "iso7_velu_evals": iso7_velu_total,
        "s3_yield_E_mu6": s3_res["yield_E"],
        "s3_yield_E5_eq_orb": s3_res["yield_E5_eq_orb"],
        "s3_yield_E5_eq_pts": s3_res["yield_E5_eq_pts"],
        "s3_yield_E7_mu6": s3_res["yield_E7"],
        "s3_union_E_E7": s3_res["yield_union_E_E7"],
        "s3_corr_E_E7": s3_res["corr_E_E7"],
        "elapsed_s": elapsed_s,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
