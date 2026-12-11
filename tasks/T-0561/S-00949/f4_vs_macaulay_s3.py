import json
import math
import random

# Exact F_p incremental Buchberger / F_4 (with Gebauer-Moller criteria and weighted grevlex)
# versus pure weighted Macaulay / XL elimination on symmetric S_3~ and G_6-quotient S_3^(6)
# over prime-order j = 0 elliptic curves y^2 = x^3 + b (p == 1 mod 3).


def mod_inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def is_prime(n):
    if n < 2:
        return False
    for d in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == d:
            return True
        if n % d == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13):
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


def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    r = pow(a, (q + 1) // 2, p)
    t = pow(a, q, p)
    m = s
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def find_cube_root_of_unity(p):
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError("no cube root")


def curve_points_j0(b, p, limit=60):
    pts = []
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            pts.append((x, y))
            if len(pts) >= limit:
                break
    return pts


# Weighted grevlex polynomial arithmetic over F_p in 2 variables (e1, e2) with weights W = (1, 2)
WEIGHTS = (1, 2)


def wdeg(m):
    return m[0] * WEIGHTS[0] + m[1] * WEIGHTS[1]


def mono_key(m):
    # Weighted grevlex: higher weighted degree first; tie-break by smaller last exponent (e2)
    return (wdeg(m), -m[1], -m[0])


def mono_div(a, b):
    return a[0] >= b[0] and a[1] >= b[1]


def mono_lcm(a, b):
    return (max(a[0], b[0]), max(a[1], b[1]))


def mono_gcd_is_one(a, b):
    return min(a[0], b[0]) == 0 and min(a[1], b[1]) == 0


def mono_mul(a, b):
    return (a[0] + b[0], a[1] + b[1])


def mono_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def poly_clean(poly, p):
    return {m: c % p for m, c in poly.items() if c % p != 0}


def poly_lm(poly):
    return max(poly.keys(), key=mono_key)


def poly_monic(poly, p, ops):
    if not poly:
        return {}
    lm = poly_lm(poly)
    lc = poly[lm]
    if lc == 1:
        return dict(poly)
    inv = mod_inv(lc, p)
    ops[0] += len(poly)
    return {m: (c * inv) % p for m, c in poly.items()}


def poly_mul_mono(poly, mono, coeff, p, ops):
    if coeff % p == 0:
        return {}
    ops[0] += len(poly)
    return {mono_mul(m, mono): (c * coeff) % p for m, c in poly.items()}


def poly_add(A, B, p):
    out = dict(A)
    for m, c in B.items():
        v = (out.get(m, 0) + c) % p
        if v:
            out[m] = v
        elif m in out:
            del out[m]
    return out


def poly_mul_uni_var(poly, var_idx, p):
    # Multiply polynomial by variable var_idx (0 for e1, 1 for e2)
    shift = (1, 0) if var_idx == 0 else (0, 1)
    return {mono_mul(m, shift): c for m, c in poly.items()}


def poly_eval_e1_e2(poly, e1, e2, p):
    acc = 0
    for (i, j), c in poly.items():
        acc = (acc + c * pow(e1, i, p) * pow(e2, j, p)) % p
    return acc


def build_symmetric_s3(x3, a, b, p):
    # S_3(x1, x2, x3) in symmetric coordinates e1 = x1 + x2 (w=1), e2 = x1*x2 (w=2):
    # (x1 - x2)^2 = e1^2 - 4*e2
    # S_3~ = (e1^2 - 4*e2)*x3^2 - 2*(e1*(e2 + a) + 2*b)*x3 + (e2 - a)^2 - 4*b*e1
    x3_2 = (x3 * x3) % p
    poly = {
        (2, 0): x3_2,
        (0, 1): (-4 * x3_2 - 2 * a) % p,
        (1, 1): (-2 * x3) % p,
        (1, 0): (-2 * a * x3 - 4 * b) % p,
        (0, 2): 1,
        (0, 0): (a * a - 4 * b * x3) % p,
    }
    return poly_clean(poly, p)


def build_fb_vanishing_univariate(xs, p):
    # F(x) = prod_{u in xs} (x - u) as list of coefficients [c0, c1, ..., cB]
    coeffs = [1]
    for u in xs:
        nxt = [0] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] = (nxt[i] - c * u) % p
            nxt[i + 1] = (nxt[i + 1] + c) % p
        coeffs = nxt
    return coeffs


def power_sums_in_e1_e2(max_deg, p, ops):
    # Compute power sums P_k = x1^k + x2^k and odd-quotients Q_k = (x1^k - x2^k)/(x1 - x2)
    # as polynomials in (e1, e2) via Newton's recurrence:
    # P_0 = 2, P_1 = e1, P_k = e1 * P_{k-1} - e2 * P_{k-2}
    # Q_0 = 0, Q_1 = 1, Q_k = e1 * Q_{k-1} - e2 * Q_{k-2}
    P = [{(0, 0): 2 % p}, {(1, 0): 1}]
    Q = [{}, {(0, 0): 1}]
    for k in range(2, max_deg + 1):
        pk = poly_add(
            poly_mul_uni_var(P[k - 1], 0, p),
            poly_mul_mono(P[k - 2], (0, 1), p - 1, p, ops),
            p,
        )
        qk = poly_add(
            poly_mul_uni_var(Q[k - 1], 0, p),
            poly_mul_mono(Q[k - 2], (0, 1), p - 1, p, ops),
            p,
        )
        P.append(pk)
        Q.append(qk)
    return P, Q


def build_symmetric_fb_system(xs, x3, a, b, p):
    # Symmetrized factor-base system in (e1, e2):
    # f1 = S_3~(e1, e2, x3) = 0  (wdeg = 4)
    # f2 = F(x1) + F(x2) = sum c_k P_k(e1, e2) = 0  (wdeg = B)
    # f3 = (F(x1) - F(x2)) / (x1 - x2) = sum c_k Q_k(e1, e2) = 0  (wdeg = B - 1)
    ops_build = [0]
    coeffs = build_fb_vanishing_univariate(xs, p)
    B = len(xs)
    P, Q = power_sums_in_e1_e2(B, p, ops_build)
    f2 = {}
    f3 = {}
    for k, ck in enumerate(coeffs):
        if ck == 0:
            continue
        f2 = poly_add(f2, poly_mul_mono(P[k], (0, 0), ck, p, ops_build), p)
        f3 = poly_add(f3, poly_mul_mono(Q[k], (0, 0), ck, p, ops_build), p)
    f1 = build_symmetric_s3(x3, a, b, p)
    return [f1, f2, f3]


def build_g6_quotient_fb_system(xs_base, x3, b, p, beta):
    # G_6-quotient S_3^(6) compression on j = 0 curves (a = 0, p == 1 mod 3):
    # Fix one x_3 representative (kills diagonal mu_3 redundancy) and form the G_6-invariant
    # factor base on u = x^3, using ratio coordinates t1 = x1/x3, t2 = x2/x3 ->
    # s1 = t1 + t2 (w=1), s2 = t1*t2 (w=2), u3 = x3^3:
    # S_3^(a=0) / x3 = u3 * (s1^2 - 4*s2 - 2*s1*s2 + s2^2) - 4*b*(s1 + 1) = 0  (monic wdeg 4, 5 terms!)
    # Combined with factor-base vanishing in ratio coordinates t = x / x3.
    inv_x3 = mod_inv(x3, p)
    u3 = pow(x3, 3, p)
    ts = [(x * inv_x3) % p for x in xs_base]
    ops_build = [0]
    coeffs = build_fb_vanishing_univariate(ts, p)
    B = len(ts)
    P, Q = power_sums_in_e1_e2(B, p, ops_build)
    f2, f3 = {}, {}
    for k, ck in enumerate(coeffs):
        if ck == 0:
            continue
        f2 = poly_add(f2, poly_mul_mono(P[k], (0, 0), ck, p, ops_build), p)
        f3 = poly_add(f3, poly_mul_mono(Q[k], (0, 0), ck, p, ops_build), p)
    f1 = poly_clean({
        (2, 0): u3,
        (0, 1): (-4 * u3) % p,
        (1, 1): (-2 * u3) % p,
        (0, 2): u3,
        (1, 0): (-4 * b) % p,
        (0, 0): (-4 * b) % p,
    }, p)
    return [f1, f2, f3]


def sparse_gauss_rref(rows, p, ops):
    # Exact sparse F_p Gaussian elimination ordered by mono_key descending
    cols = sorted({m for r in rows for m in r.keys()}, key=mono_key, reverse=True)
    pivots = {}  # lm -> monic row
    reductions = 0
    for row in rows:
        cur = dict(row)
        while cur:
            lm = poly_lm(cur)
            if lm in pivots:
                piv = pivots[lm]
                factor = cur[lm]
                reductions += 1
                ops[0] += len(piv)
                for m, c in piv.items():
                    v = (cur.get(m, 0) - factor * c) % p
                    if v:
                        cur[m] = v
                    elif m in cur:
                        del cur[m]
            else:
                pivots[lm] = poly_monic(cur, p, ops)
                break
    # Back-substitution for full RREF
    ordered_lms = sorted(pivots.keys(), key=mono_key)
    for lm in ordered_lms:
        piv = pivots[lm]
        for other_lm in list(pivots.keys()):
            if other_lm == lm:
                continue
            orow = pivots[other_lm]
            if lm in orow:
                factor = orow[lm]
                reductions += 1
                ops[0] += len(piv)
                for m, c in piv.items():
                    v = (orow.get(m, 0) - factor * c) % p
                    if v:
                        orow[m] = v
                    elif m in orow:
                        del orow[m]
    return list(pivots.values()), len(cols), reductions


def extract_linear_root(basis, p):
    # Check if reduced basis contains unique linear solution e1 - r1 = 0 and e2 - r2 = 0
    r1 = r2 = None
    for g in basis:
        lm = poly_lm(g)
        if lm == (1, 0) and set(g.keys()).issubset({(1, 0), (0, 0)}):
            r1 = (-g.get((0, 0), 0) * mod_inv(g[(1, 0)], p)) % p
        if lm == (0, 1) and set(g.keys()).issubset({(0, 1), (0, 0)}):
            r2 = (-g.get((0, 0), 0) * mod_inv(g[(0, 1)], p)) % p
    return r1, r2


def run_f4_buchberger(gens, p):
    # Incremental degree-batched F_4 / Buchberger with Gebauer-Moller product & chain criteria
    ops = [0]
    G = [poly_monic(g, p, ops) for g in gens if g]
    # Initial critical pairs
    pairs = []
    total_pairs_generated = 0
    gm_filtered = 0

    def add_pairs_gm(new_idx):
        nonlocal total_pairs_generated, gm_filtered
        lm_new = poly_lm(G[new_idx])
        candidates = []
        for i in range(new_idx):
            total_pairs_generated += 1
            lm_i = poly_lm(G[i])
            lcm = mono_lcm(lm_i, lm_new)
            candidates.append((i, new_idx, lcm, mono_gcd_is_one(lm_i, lm_new)))
        # Gebauer-Moller B_new filtering: drop pairs whose lcm is strictly divisible by another
        kept = []
        for idx_a, (i, j, lcm_a, coprime_a) in enumerate(candidates):
            if coprime_a:
                gm_filtered += 1
                continue
            redundant = False
            for idx_b, (i2, j2, lcm_b, _) in enumerate(candidates):
                if idx_a != idx_b and mono_div(lcm_a, lcm_b):
                    if lcm_a != lcm_b or idx_b < idx_a:
                        redundant = True
                        break
            if redundant:
                gm_filtered += 1
            else:
                kept.append((wdeg(lcm_a), i, j, lcm_a))
        # Chain criterion against existing pairs
        nonlocal pairs
        new_existing = []
        for (d, a, b, lcm_ab) in pairs:
            if mono_div(lcm_ab, lm_new):
                l1 = mono_lcm(poly_lm(G[a]), lm_new)
                l2 = mono_lcm(poly_lm(G[b]), lm_new)
                if l1 != lcm_ab and l2 != lcm_ab:
                    gm_filtered += 1
                    continue
            new_existing.append((d, a, b, lcm_ab))
        pairs = new_existing + kept

    for k in range(1, len(G)):
        add_pairs_gm(k)

    peak_width = 0
    total_reductions = 0
    batches = 0

    while pairs:
        min_d = min(d for (d, _, _, _) in pairs)
        batch = [x for x in pairs if x[0] == min_d]
        pairs = [x for x in pairs if x[0] != min_d]
        batches += 1

        # Build F_4 symbolic preprocessing matrix for this degree batch
        rows = []
        seen_lm = set()
        for (_, i, j, lcm) in batch:
            lm_i, lm_j = poly_lm(G[i]), poly_lm(G[j])
            m_i = mono_sub(lcm, lm_i)
            m_j = mono_sub(lcm, lm_j)
            r1 = poly_mul_mono(G[i], m_i, 1, p, ops)
            r2 = poly_mul_mono(G[j], m_j, 1, p, ops)
            rows.append(r1)
            rows.append(r2)
            seen_lm.add(lcm)

        # Symbolic preprocessing: add reducer rows for all non-leading monomials divisible by LM(G)
        queue_monos = sorted({m for r in rows for m in r.keys()}, key=mono_key, reverse=True)
        processed = set()
        while queue_monos:
            m = queue_monos.pop(0)
            if m in processed:
                continue
            processed.add(m)
            for g in G:
                lmg = poly_lm(g)
                if mono_div(m, lmg):
                    red = poly_mul_mono(g, mono_sub(m, lmg), 1, p, ops)
                    rows.append(red)
                    for nm in red.keys():
                        if nm not in processed:
                            queue_monos.append(nm)
                    break

        rref_rows, width, reds = sparse_gauss_rref(rows, p, ops)
        peak_width = max(peak_width, width)
        total_reductions += reds

        existing_lms = {poly_lm(g) for g in G}
        for r in rref_rows:
            if not r:
                continue
            lm = poly_lm(r)
            if not any(mono_div(lm, e) for e in existing_lms):
                G.append(r)
                existing_lms.add(lm)
                add_pairs_gm(len(G) - 1)

        if len(G) > 40 or batches > 40:
            break

    # Final inter-reduction to extract canonical RREF basis
    final_basis, w_fin, r_fin = sparse_gauss_rref(G, p, ops)
    peak_width = max(peak_width, w_fin)
    total_reductions += r_fin
    r1, r2 = extract_linear_root(final_basis, p)
    return {
        "peak_width": peak_width,
        "row_reductions": total_reductions,
        "fp_muls": ops[0],
        "pairs_generated": total_pairs_generated,
        "gm_filtered": gm_filtered,
        "batches": batches,
        "root": (r1, r2),
    }


def run_pure_weighted_macaulay(gens, p, max_d=None):
    # Pure weighted Macaulay / XL matrix at increasing weighted degree D until unique linear root appears
    ops = [0]
    min_d = max(wdeg(poly_lm(g)) for g in gens)
    if max_d is None:
        max_d = min_d + 6
    for D in range(min_d, max_d + 1):
        rows = []
        for g in gens:
            dg = wdeg(poly_lm(g))
            rem = D - dg
            if rem < 0:
                continue
            for j in range(rem // 2 + 1):
                for i in range(rem - 2 * j + 1):
                    rows.append(poly_mul_mono(g, (i, j), 1, p, ops))
        rref, width, reds = sparse_gauss_rref(rows, p, ops)
        r1, r2 = extract_linear_root(rref, p)
        if r1 is not None and r2 is not None:
            return {
                "d_solve": D,
                "peak_width": width,
                "row_reductions": reds,
                "fp_muls": ops[0],
                "root": (r1, r2),
            }
    return {
        "d_solve": max_d,
        "peak_width": 0,
        "row_reductions": 0,
        "fp_muls": ops[0],
        "root": (None, None),
    }


def bsgs_order_j0(b, p):
    # Compute exact group order #E(F_p) via BSGS on Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    pts = curve_points_j0(b, p, limit=6)
    if not pts:
        return None
    P = pts[0]
    lo = p + 1 - int(2 * math.isqrt(p)) - 2
    hi = p + 1 + int(2 * math.isqrt(p)) + 2
    width = hi - lo + 1
    m = math.isqrt(width) + 1
    # Baby steps: j*P for j in [0..m]
    table = {}
    cur = None
    for j in range(m + 1):
        table[cur] = j
        cur = ec_add(cur, P, 0, p)
    # Giant steps: (lo + i*m)*P
    step = ec_mul(m, P, 0, p)
    neg_step = ec_neg(step, p)
    gamma = ec_mul(lo, P, 0, p)
    candidates = []
    for i in range(m + 2):
        # We want gamma + j*P = O => -gamma = j*P
        neg_g = ec_neg(gamma, p)
        if neg_g in table:
            cand = lo + i * m + table[neg_g]
            if lo <= cand <= hi and ec_mul(cand, P, 0, p) is None:
                candidates.append(cand)
        gamma = ec_add(gamma, step, 0, p)
    # Filter candidates against all sample points
    valid = [c for c in set(candidates) if all(ec_mul(c, Q, 0, p) is None for Q in pts)]
    if len(valid) == 1:
        return valid[0]
    return None


def find_prime_order_j0_curve(bits=20):
    p = (1 << bits) + 1
    while p % 3 != 1:
        p += 1
    while True:
        if is_prime(p):
            for b in (7, 3, 5, 2, 11):
                r = bsgs_order_j0(b, p)
                if r is not None and r != p and is_prime(r):
                    return p, b, r
        p += 6


def main():
    p, b, r_exact = find_prime_order_j0_curve(bits=20)
    assert is_prime(p) and p % 3 == 1 and is_prime(r_exact)
    beta = find_cube_root_of_unity(p)
    pts = curve_points_j0(b, p, limit=60)
    assert len(pts) >= 40
    r_approx = r_exact

    # Pick fixed valid factor-base pool and target R = P1 + P2 for each B in {4..9}
    rows_out = []
    exact_s3_tilde_ok = 0
    exact_s3_g6_ok = 0

    for B in range(4, 10):
        # Distinct x-coordinates from distinct mu_3 orbits so root is unique in the factor base
        fb_pts = []
        used_u = set()
        for pt in pts:
            u = pow(pt[0], 3, p)
            if u not in used_u:
                used_u.add(u)
                fb_pts.append(pt)
            if len(fb_pts) == B:
                break
        P1, P2 = fb_pts[0], fb_pts[B - 1]
        R = ec_neg(ec_add(P1, P2, 0, p), p)
        assert R is not None
        true_e1 = (P1[0] + P2[0]) % p
        true_e2 = (P1[0] * P2[0]) % p
        xs = [pt[0] for pt in fb_pts]

        # 1. Symmetric S_3~ system
        gens_tilde = build_symmetric_fb_system(xs, R[0], 0, b, p)
        f4_tilde = run_f4_buchberger(gens_tilde, p)
        mac_tilde = run_pure_weighted_macaulay(gens_tilde, p, max_d=2 * B + 2)

        ok_t = (f4_tilde["root"] == (true_e1, true_e2)) and (mac_tilde["root"] == (true_e1, true_e2))
        if ok_t:
            exact_s3_tilde_ok += 1

        # 2. G_6-quotient S_3^(6) system in ratio coordinates t_i = x_i / x_3
        inv_x3 = mod_inv(R[0], p)
        true_s1 = ((P1[0] + P2[0]) * inv_x3) % p
        true_s2 = ((P1[0] * P2[0]) * inv_x3 * inv_x3) % p
        gens_g6 = build_g6_quotient_fb_system(xs, R[0], b, p, beta)
        f4_g6 = run_f4_buchberger(gens_g6, p)
        mac_g6 = run_pure_weighted_macaulay(gens_g6, p, max_d=2 * B + 2)

        ok_g6 = (f4_g6["root"] == (true_s1, true_s2)) and (mac_g6["root"] == (true_s1, true_s2))
        if ok_g6:
            exact_s3_g6_ok += 1

        # Calibrated order-6 Pollard rho baseline for this curve: sqrt(pi * r / (2 * 6)) * ~8 F_p muls/step
        rho_steps = math.sqrt(math.pi * r_approx / 12.0)
        rho_fp_muls = rho_steps * 8.0

        rows_out.append({
            "B": B,
            "s3_tilde_ok": ok_t,
            "s3_g6_ok": ok_g6,
            "s3_tilde_f4_width": f4_tilde["peak_width"],
            "s3_tilde_mac_width": mac_tilde["peak_width"],
            "s3_tilde_f4_ops": f4_tilde["fp_muls"],
            "s3_tilde_mac_ops": mac_tilde["fp_muls"],
            "s3_tilde_gm_filtered": f4_tilde["gm_filtered"],
            "s3_g6_f4_width": f4_g6["peak_width"],
            "s3_g6_mac_width": mac_g6["peak_width"],
            "s3_g6_f4_ops": f4_g6["fp_muls"],
            "s3_g6_mac_ops": mac_g6["fp_muls"],
            "s3_g6_gm_filtered": f4_g6["gm_filtered"],
            "width_ratio_f4_vs_mac_g6": round(f4_g6["peak_width"] / max(1, mac_g6["peak_width"]), 3),
            "ops_ratio_f4_vs_mac_g6": round(f4_g6["fp_muls"] / max(1, mac_g6["fp_muls"]), 3),
            "rho_order6_est_fp_muls": round(rho_fp_muls, 1),
        })

    out = {
        "ok": exact_s3_tilde_ok == 6 and exact_s3_g6_ok == 6,
        "curve_p": p,
        "curve_b": b,
        "b_values_tested": 6,
        "exact_s3_tilde_recovered": exact_s3_tilde_ok,
        "exact_s3_g6_recovered": exact_s3_g6_ok,
        "no_sub_sqrt_r_claim": True,
        "table": rows_out,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
