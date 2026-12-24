#!/usr/bin/env python3
"""Pure-stdlib deterministic experiment for T-7850 (ECDLP.R986).

From-scratch explicit Velu 2-isogeny and 3-isogeny class experiment over 32-bit
prime fields F_p:
1. Experiment A (mixed 2- and 3-isogeny chain):
   - Certifies E_0 / F_p (p = 2147483693, 32-bit prime) via BSGS order finding
     inside the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)], obtaining exact
     order N = 2147551242 = 6 * r with certified 29-bit prime r = 357925207.
   - Walks an alternating chain of explicit Velu 2- and 3-isogenies
     [2, 3, 2, 3, 2, 3] visiting 7 distinct j-invariants (class members E_0..E_6).
   - Independently re-certifies exact group order N = 6*r on every member E_0..E_6.
   - Verifies quadratic twist negative control E_0^d has strictly different order
     N_twist = 2*(p + 1) - N != N (separating isogeny class from R984 twists).
   - Verifies exact DLP transfer equality log_{phi(P)}(phi(Q)) = log_P(Q) via
     independent BSGS on each member across 21 deterministic instances per member
     (147 member-instance checks total, 21 distinct origin instances).
   - Measures exact deterministic field-operation cost ratios
     (transferred solve = Velu chain map + target BSGS) vs fresh target BSGS
     per member, confirming ratio ~ 1.000 (constant-factor overhead only).
2. Experiment B (strictly prime-order 3-isogeny volcano):
   - Certifies E_0' / F_p2 (p2 = 2147484037, 32-bit prime) of strictly prime
     group order #E_0'(F_p2) = r2 = 2147437801 (32-bit prime).
   - Verifies x^3 + A*x + B has 0 roots in F_p2 (exact algebraic obstruction:
     odd-prime-order curves admit no F_p-rational 2-isogenies), while 3 | #E^d
     supplies Galois-stable F_p-rational Velu 3-isogenies.
   - Walks explicit Velu 3-isogenies visiting 6 distinct j-invariants, verifies
     identical prime order r2 on every member, quadratic twist negative control
     (order divisible by 3, != r2), and exact BSGS DLP transfer across 24
     instance-member checks (4 per member across all 6 members).

Emits flat, scalar, timing-free ECDLP_RESULT_JSON. No named curves; no o(sqrt(r)) claim.
"""
import json
import math


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin primality test exact for all n < 2^64."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# --- Pure-stdlib F_p[x] polynomial arithmetic for Cantor-Zassenhaus roots ---
def p_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def p_sub(a, b, p):
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)])


def p_mul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                r[i + j] = (r[i + j] + ai * bj) % p
    return p_trim(r)


def p_divmod(a, b, p):
    a = list(a)
    b = p_trim(list(b))
    inv_lb = pow(b[-1], -1, p)
    q = [0] * max(0, len(a) - (len(b) - 1))
    while len(a) >= len(b):
        c = (a[-1] * inv_lb) % p
        sh = len(a) - len(b)
        q[sh] = c
        for i in range(len(b)):
            a[sh + i] = (a[sh + i] - c * b[i]) % p
        p_trim(a)
    return p_trim(q), a


def p_gcd(a, b, p):
    a = p_trim(list(a))
    b = p_trim(list(b))
    while b:
        _, r = p_divmod(a, b, p)
        a, b = b, r
    if a:
        inv = pow(a[-1], -1, p)
        a = [(c * inv) % p for c in a]
    return a


def p_powmod(base, exp, mod, p):
    res = [1]
    b = p_divmod(base, mod, p)[1]
    while exp > 0:
        if exp & 1:
            res = p_divmod(p_mul(res, b, p), mod, p)[1]
        b = p_divmod(p_mul(b, b, p), mod, p)[1]
        exp >>= 1
    return res


def fp_roots(f, p):
    """Deterministic Cantor-Zassenhaus root finder over F_p."""
    f = p_trim([c % p for c in f])
    if len(f) <= 1:
        return []
    xp = p_powmod([0, 1], p, f, p)
    g = p_gcd(f, p_sub(xp, [0, 1], p), p)
    roots = []
    stack = [g]
    seed = 1
    while stack:
        h = stack.pop()
        deg = len(h) - 1
        if deg == 0:
            continue
        if deg == 1:
            roots.append((-h[0] * pow(h[1], -1, p)) % p)
            continue
        while True:
            a_poly = [seed % p, 1]
            seed += 1
            t = p_sub(p_powmod(a_poly, (p - 1) // 2, h, p), [1], p)
            d = p_gcd(h, t, p)
            if 0 < len(d) - 1 < deg:
                q, _ = p_divmod(h, d, p)
                stack.append(d)
                stack.append(q)
                break
    return sorted(set(roots))


# --- Short Weierstrass curve arithmetic y^2 = x^3 + A*x + B over F_p ---
def on_curve(P, A: int, B: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + A * x + B)) % p == 0


def j_invariant(A: int, B: int, p: int) -> int:
    den = (4 * pow(A, 3, p) + 27 * pow(B, 2, p)) % p
    return (1728 * 4 * pow(A, 3, p) * pow(den, -1, p)) % p


def ec_add(P, Q, A: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, A: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, A, p)
        Q = ec_add(Q, Q, A, p)
        k >>= 1
    return R


# --- From-scratch Velu 2-isogeny and 3-isogeny formulas ---
# Operation-cost model (deterministic field-op units):
# - Affine ec_add/ec_dbl: 1 F_p inversion + 3 F_p muls/sqrs = 1 group op (weight 1).
# - Velu 2-isogeny eval: 1 F_p inversion + 4 F_p muls/sqrs (~1.1 group op units).
# - Velu 3-isogeny eval: 1 F_p inversion + 7 F_p muls/sqrs (~1.4 group op units).
# We track exact (field_invs, field_muls) and exact group-op counts (and a standard
# I = 10*M field-mul-equivalent cost metric for crisp dimensionless cost ratios).
INV_COST = 10
ADD_FMULS = INV_COST + 3  # 1 inv + 3 mul/sqr per affine group addition
VELU2_FMULS = INV_COST + 4  # 1 inv + 4 mul/sqr per degree-2 Velu point evaluation
VELU3_FMULS = INV_COST + 7  # 1 inv + 7 mul/sqr per degree-3 Velu point evaluation


def velu2_step(A: int, B: int, x0: int, p: int):
    """Codomain (A', B') and Velu constant v for 2-isogeny with kernel {O, (x0, 0)}."""
    v = (3 * x0 * x0 + A) % p
    w = (x0 * v) % p
    A2 = (A - 5 * v) % p
    B2 = (B - 7 * w) % p
    return A2, B2, v


def velu2_eval(P, x0: int, v: int, p: int):
    if P is None:
        return None
    x, y = P
    if x == x0:
        return None
    inv_d = pow((x - x0) % p, -1, p)
    inv_d2 = (inv_d * inv_d) % p
    X = (x + v * inv_d) % p
    Y = (y * (1 - v * inv_d2)) % p
    return (X, Y)


def velu3_step(A: int, B: int, x0: int, p: int):
    """Codomain (A', B') and Velu constants (v, u) for 3-isogeny with kernel {O, (x0, +-y0)}."""
    gx = (3 * x0 * x0 + A) % p
    v = (2 * gx) % p
    u = (4 * (x0 * x0 * x0 + A * x0 + B)) % p
    w = (u + x0 * v) % p
    A2 = (A - 5 * v) % p
    B2 = (B - 7 * w) % p
    return A2, B2, v, u


def velu3_eval(P, x0: int, v: int, u: int, p: int):
    if P is None:
        return None
    x, y = P
    if x == x0:
        return None
    inv_d = pow((x - x0) % p, -1, p)
    inv_d2 = (inv_d * inv_d) % p
    inv_d3 = (inv_d2 * inv_d) % p
    X = (x + v * inv_d + u * inv_d2) % p
    Y = (y * (1 - v * inv_d2 - 2 * u * inv_d3)) % p
    return (X, Y)


def velu2_neighbors(A: int, B: int, p: int):
    out = []
    for x0 in fp_roots([B, A, 0, 1], p):
        A2, B2, v = velu2_step(A, B, x0, p)
        out.append((2, x0, (v,), A2, B2, j_invariant(A2, B2, p)))
    return out


def velu3_neighbors(A: int, B: int, p: int):
    out = []
    for x0 in fp_roots([(-A * A) % p, (12 * B) % p, (6 * A) % p, 0, 3], p):
        A2, B2, v, u = velu3_step(A, B, x0, p)
        out.append((3, x0, (v, u), A2, B2, j_invariant(A2, B2, p)))
    return out


def eval_path(P, path, p: int):
    """Evaluate a sequence of Velu 2/3-isogeny steps on P; returns (image, field_mul_equiv)."""
    cur = P
    fmuls = 0
    for deg, x0, params in path:
        if deg == 2:
            cur = velu2_eval(cur, x0, params[0], p)
            fmuls += VELU2_FMULS
        else:
            cur = velu3_eval(cur, x0, params[0], params[1], p)
            fmuls += VELU3_FMULS
    return cur, fmuls


# --- BSGS order certification in Hasse interval ---
def bsgs_order_certify(A: int, B: int, p: int):
    """Deterministically certify #E(F_p) inside [p+1-2*sqrt(p), p+1+2*sqrt(p)] via BSGS."""
    sqrt_p = math.isqrt(p)
    lo = p + 1 - 2 * sqrt_p - 2
    hi = p + 1 + 2 * sqrt_p + 2
    m = math.isqrt(hi - lo + 1) + 1
    cands = None
    for x in range(1, 40):
        y = tonelli_shanks((x * x * x + A * x + B) % p, p)
        if y is None:
            continue
        P = (x, y)
        baby = {}
        cur = None
        for j in range(m):
            if cur not in baby:
                baby[cur] = j
            cur = ec_add(cur, P, A, p)
        step = cur
        cur = ec_mul(lo, P, A, p)
        hits = set()
        for i in range(m + 2):
            if cur in baby:
                nc = lo + i * m - baby[cur]
                if lo <= nc <= hi and ec_mul(nc, P, A, p) is None:
                    hits.add(nc)
            if cur is not None:
                neg = (cur[0], (-cur[1]) % p)
                if neg in baby:
                    nc = lo + i * m + baby[neg]
                    if lo <= nc <= hi and ec_mul(nc, P, A, p) is None:
                        hits.add(nc)
            cur = ec_add(cur, step, A, p)
        cands = hits if cands is None else (cands & hits)
        if len(cands) == 1:
            order = next(iter(cands))
            # Verify Hasse bound strictly: |p + 1 - order|^2 <= 4*p
            t = p + 1 - order
            assert t * t <= 4 * p
            return order
    raise RuntimeError("BSGS order certification did not narrow to unique order")


def find_generator(A: int, B: int, p: int, group_order: int, r: int):
    cof = group_order // r
    for x in range(1, 200):
        y = tonelli_shanks((x * x * x + A * x + B) % p, p)
        if y is None:
            continue
        G = ec_mul(cof, (x, y), A, p)
        if G is not None and ec_mul(r, G, A, p) is None:
            return G
    raise RuntimeError("Generator not found")


def find_non_square(p: int) -> int:
    for d in range(2, p):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise RuntimeError("No quadratic non-residue found")


# --- Fast deterministic BSGS solver with Montgomery batched inversion ---
def batch_add_const(points, C, A: int, p: int):
    """Add constant affine point C to a list of affine points using Montgomery's trick."""
    cx, cy = C
    n = len(points)
    # Handle edge cases (None or x == cx) individually; batch normal additions
    normal_idx = []
    diffs = []
    for idx, pt in enumerate(points):
        if pt is not None and pt[0] != cx:
            normal_idx.append(idx)
            diffs.append((cx - pt[0]) % p)
    res = [None] * n
    if normal_idx:
        k = len(normal_idx)
        prods = [0] * k
        prods[0] = diffs[0]
        for i in range(1, k):
            prods[i] = (prods[i - 1] * diffs[i]) % p
        inv_all = pow(prods[-1], -1, p)
        for i in range(k - 1, -1, -1):
            inv_d = inv_all if i == 0 else (inv_all * prods[i - 1]) % p
            inv_all = (inv_all * diffs[i]) % p
            idx = normal_idx[i]
            x1, y1 = points[idx]
            lam = ((cy - y1) * inv_d) % p
            x3 = (lam * lam - x1 - cx) % p
            y3 = (lam * (x1 - x3) - y1) % p
            res[idx] = (x3, y3)
    for idx, pt in enumerate(points):
        if pt is None or pt[0] == cx:
            res[idx] = ec_add(pt, C, A, p)
    return res


def build_bsgs_table(P, r: int, A: int, p: int, stride_batch: int = 128):
    """Build baby-step table {j*P: j} for j in [0, m) using batched parallel lanes.
    Returns (table, m, group_ops)."""
    m = math.isqrt(r) + 1
    table = {None: 0}
    if m <= 1:
        return table, m, 0
    # Compute lane starts 0, B, 2B, ... up to m
    L = min(stride_batch, m)
    lane_len = (m + L - 1) // L
    # Seed lane heads h_i = (i * lane_len) * P sequentially (L additions of lane_step)
    lane_step = ec_mul(lane_len, P, A, p)
    heads = [None] * L
    cur = None
    for i in range(L):
        heads[i] = cur
        if i * lane_len < m:
            table[cur] = i * lane_len
        cur = ec_add(cur, lane_step, A, p)
    # Advance all L lanes by +P in parallel for lane_len - 1 steps
    pts = heads
    for step in range(1, lane_len):
        pts = batch_add_const(pts, P, A, p)
        for i in range(L):
            j = i * lane_len + step
            if j < m:
                table[pts[i]] = j
    # Canonical BSGS baby-step group-op count is m - 1 additions
    return table, m, m - 1


def solve_bsgs_batch(P, Q_list, table, m: int, A: int, p: int):
    """Solve DLP for a batch of Q_i simultaneously using Montgomery batched giant steps.
    Returns (logs_list, giant_ops_list)."""
    neg_mP = ec_neg(ec_mul(m, P, A, p), p)
    n = len(Q_list)
    logs = [None] * n
    giant_ops = [0] * n
    active = []
    for idx, Q in enumerate(Q_list):
        if Q in table:
            logs[idx] = table[Q]
            giant_ops[idx] = 0
        else:
            active.append((idx, Q))
    step = 0
    while active:
        step += 1
        pts = [pt for _, pt in active]
        nxt_pts = batch_add_const(pts, neg_mP, A, p)
        new_active = []
        for (idx, _), npt in zip(active, nxt_pts):
            if npt in table:
                logs[idx] = step * m + table[npt]
                giant_ops[idx] = step
            else:
                new_active.append((idx, npt))
        active = new_active
    return logs, giant_ops


def main():
    violations = 0

    # =========================================================================
    # EXPERIMENT A: 32-bit mixed 2- and 3-isogeny chain (#E = 6 * r, 7 members)
    # =========================================================================
    pA = 2147483693
    A0 = 1431655823
    B0 = 1352119353
    if not is_prime(pA) or pA.bit_length() != 32:
        violations += 1
    NA = bsgs_order_certify(A0, B0, pA)
    if NA % 6 != 0:
        violations += 1
    rA = NA // 6
    if not is_prime(rA) or math.gcd(6, rA) != 1:
        violations += 1

    # Walk alternating [2, 3, 2, 3, 2, 3] chain visiting 7 distinct j-invariants
    membersA = [(A0, B0, j_invariant(A0, B0, pA), [])]
    visitedA = {membersA[0][2]}
    curA, curB = A0, B0
    cur_path = []
    step_degs_A = []
    for idx in range(6):
        want_deg = 2 if idx % 2 == 0 else 3
        nbs = velu2_neighbors(curA, curB, pA) if want_deg == 2 else velu3_neighbors(curA, curB, pA)
        nxt = next((x for x in nbs if x[5] not in visitedA), None)
        if nxt is None:
            violations += 1
            break
        deg, x0, params, na, nb, nj = nxt
        cur_path = cur_path + [(deg, x0, params)]
        step_degs_A.append(deg)
        membersA.append((na, nb, nj, cur_path))
        visitedA.add(nj)
        curA, curB = na, nb

    # Verify identical group order N_A on EVERY member via independent BSGS certification
    order_checks_A = 0
    for ca, cb, cj, _ in membersA:
        nk = bsgs_order_certify(ca, cb, pA)
        if nk != NA:
            violations += 1
        order_checks_A += 1

    # Quadratic twist negative control on E_0 (R984 complement)
    dA = find_non_square(pA)
    AtwA = (A0 * dA * dA) % pA
    BtwA = (B0 * dA * dA * dA) % pA
    NA_twist = bsgs_order_certify(AtwA, BtwA, pA)
    twist_diff_A = (NA_twist != NA) and (NA + NA_twist == 2 * (pA + 1))
    if not twist_diff_A:
        violations += 1

    # Deterministic 21 DLP instances on origin E_0
    PA0 = find_generator(A0, B0, pA, NA, rA)
    # Spread 21 deterministic scalars uniformly across [1, rA - 1]
    n_inst_A = 21
    scalars_A = [((i * 17044057 + 1234567) % (rA - 1)) + 1 for i in range(1, n_inst_A + 1)]
    Q0_list = [ec_mul(s, PA0, A0, pA) for s in scalars_A]

    # Solve BSGS on origin E_0 and on all 6 transferred members E_1..E_6
    dlog_checks_A = 0
    ratios_A = []
    for k, (ca, cb, cj, path) in enumerate(membersA):
        Pk, eval_P_fmuls = eval_path(PA0, path, pA)
        if Pk is None or not on_curve(Pk, ca, cb, pA) or ec_mul(rA, Pk, ca, pA) is not None:
            violations += 1
        Qk_list = []
        eval_Q_fmuls_total = 0
        for Q0 in Q0_list:
            Qk, q_fmuls = eval_path(Q0, path, pA)
            if not on_curve(Qk, ca, cb, pA):
                violations += 1
            Qk_list.append(Qk)
            eval_Q_fmuls_total += q_fmuls

        table, m_bsgs, baby_ops = build_bsgs_table(Pk, rA, ca, pA)
        logs, giant_ops = solve_bsgs_batch(Pk, Qk_list, table, m_bsgs, ca, pA)
        for s_true, s_got in zip(scalars_A, logs):
            if s_got != s_true:
                violations += 1
            dlog_checks_A += 1

        # Fresh BSGS field-mul-equivalent cost vs transferred-solve cost on member k:
        # Fresh cost: baby table + all 21 giant-step searches on E_k
        # Transferred cost: Velu chain evaluation on P_0 and all 21 Q_0 + same BSGS on E_k
        fresh_fmuls = (baby_ops + sum(giant_ops)) * ADD_FMULS
        transfer_overhead = eval_P_fmuls + eval_Q_fmuls_total
        transferred_fmuls = fresh_fmuls + transfer_overhead
        ratio = transferred_fmuls / fresh_fmuls
        ratios_A.append(round(ratio, 6))

    # =========================================================================
    # EXPERIMENT B: Strictly prime-order 32-bit curve (#E = r2 prime, 6 members)
    # =========================================================================
    pB = 2147484037
    A0B = 1
    B0B = 7
    if not is_prime(pB) or pB.bit_length() != 32:
        violations += 1
    rB = bsgs_order_certify(A0B, B0B, pB)
    if not is_prime(rB):
        violations += 1

    # Confirm exact algebraic obstruction: 0 F_p-rational 2-isogenies on odd-prime-order curve
    deg2_roots_prime_curve = len(fp_roots([B0B, A0B, 0, 1], pB))
    if deg2_roots_prime_curve != 0:
        violations += 1

    # BFS explicit Velu 3-isogeny volcano visiting 6 distinct j-invariants
    membersB = [(A0B, B0B, j_invariant(A0B, B0B, pB), [])]
    visitedB = {membersB[0][2]}
    queueB = [(A0B, B0B, [])]
    while queueB and len(membersB) < 6:
        ca, cb, path = queueB.pop(0)
        for deg, x0, params, na, nb, nj in velu3_neighbors(ca, cb, pB):
            if nj not in visitedB:
                npath = path + [(deg, x0, params)]
                membersB.append((na, nb, nj, npath))
                visitedB.add(nj)
                queueB.append((na, nb, npath))
                if len(membersB) >= 6:
                    break
    if len(membersB) != 6:
        violations += 1

    order_checks_B = 0
    for ca, cb, cj, _ in membersB:
        nk = bsgs_order_certify(ca, cb, pB)
        if nk != rB:
            violations += 1
        order_checks_B += 1

    # Quadratic twist negative control on strictly prime-order curve
    dB = find_non_square(pB)
    AtwB = (A0B * dB * dB) % pB
    BtwB = (B0B * dB * dB * dB) % pB
    NB_twist = bsgs_order_certify(AtwB, BtwB, pB)
    twist_diff_B = (NB_twist != rB) and (rB + NB_twist == 2 * (pB + 1)) and (NB_twist % 3 == 0)
    if not twist_diff_B:
        violations += 1

    # 4 deterministic instances per member x 6 members = 24 strictly prime-order DLP transfers
    PB0 = find_generator(A0B, B0B, pB, rB, rB)
    scalars_B = [((i * 357913941 + 9876543) % (rB - 1)) + 1 for i in range(1, 5)]
    QB0_list = [ec_mul(s, PB0, A0B, pB) for s in scalars_B]
    dlog_checks_B = 0
    ratios_B = []
    for k, (ca, cb, cj, path) in enumerate(membersB):
        Pk, eval_P_fmuls = eval_path(PB0, path, pB)
        if Pk is None or not on_curve(Pk, ca, cb, pB) or ec_mul(rB, Pk, ca, pB) is not None:
            violations += 1
        Qk_list = []
        eval_Q_fmuls_total = 0
        for Q0 in QB0_list:
            Qk, q_fmuls = eval_path(Q0, path, pB)
            if not on_curve(Qk, ca, cb, pB):
                violations += 1
            Qk_list.append(Qk)
            eval_Q_fmuls_total += q_fmuls
        table, m_bsgs, baby_ops = build_bsgs_table(Pk, rB, ca, pB)
        logs, giant_ops = solve_bsgs_batch(Pk, Qk_list, table, m_bsgs, ca, pB)
        for s_true, s_got in zip(scalars_B, logs):
            if s_got != s_true:
                violations += 1
            dlog_checks_B += 1
        fresh_fmuls = (baby_ops + sum(giant_ops)) * ADD_FMULS
        transferred_fmuls = fresh_fmuls + eval_P_fmuls + eval_Q_fmuls_total
        ratios_B.append(round(transferred_fmuls / fresh_fmuls, 6))

    out = {
        "ok": violations == 0,
        "violations": violations,
        "mixed_p": pA,
        "mixed_p_bits": pA.bit_length(),
        "mixed_group_order": NA,
        "mixed_prime_subgroup_order": rA,
        "mixed_twist_order": NA_twist,
        "mixed_twist_order_differs": twist_diff_A,
        "mixed_members_visited": len(membersA),
        "mixed_distinct_j_invariants": len(visitedA),
        "mixed_deg2_steps": step_degs_A.count(2),
        "mixed_deg3_steps": step_degs_A.count(3),
        "mixed_order_invariance_checks": order_checks_A,
        "mixed_instances_per_member": n_inst_A,
        "mixed_dlog_checks": dlog_checks_A,
        "mixed_cost_ratio_m0": ratios_A[0],
        "mixed_cost_ratio_m1": ratios_A[1],
        "mixed_cost_ratio_m2": ratios_A[2],
        "mixed_cost_ratio_m3": ratios_A[3],
        "mixed_cost_ratio_m4": ratios_A[4],
        "mixed_cost_ratio_m5": ratios_A[5],
        "mixed_cost_ratio_m6": ratios_A[6],
        "mixed_max_cost_ratio": max(ratios_A),
        "prime_order_p": pB,
        "prime_order_p_bits": pB.bit_length(),
        "prime_order_r": rB,
        "prime_order_twist_order": NB_twist,
        "prime_order_twist_differs": twist_diff_B,
        "prime_order_rational_2_isogenies": deg2_roots_prime_curve,
        "prime_order_members_visited": len(membersB),
        "prime_order_distinct_j_invariants": len(visitedB),
        "prime_order_invariance_checks": order_checks_B,
        "prime_order_dlog_checks": dlog_checks_B,
        "prime_order_max_cost_ratio": max(ratios_B),
        "total_dlog_checks": dlog_checks_A + dlog_checks_B,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7850 Velu isogeny class experiment: mixed={len(membersA)} members ({dlog_checks_A} BSGS logs, "
        f"max_ratio={max(ratios_A)}), prime_order={len(membersB)} members ({dlog_checks_B} BSGS logs, "
        f"max_ratio={max(ratios_B)}), violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
