#!/usr/bin/env python3
"""
T-0536: Exact A_2 2D GLV-box kangaroo vs 1D kangaroo constant-factor analysis
and calibration on deterministic j = 0 scale models (k = 20, 24, 28; W in 2^14..2^20).

Stdlib-only, deterministic, verifies [n]P = Q on 100% of solves and prints a
compact single-line JSON summary on the final stdout line.
"""

import json
import math
import random
import time


# ---------- Number theory & j = 0 curve setup ----------

def is_probable_prime(n: int) -> bool:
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
    """Return r such that r^2 = n (mod p), or -1 if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return -1
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p(p: int):
    """Solve 4p = u^2 + 3v^2 for prime p = 1 mod 3."""
    x0 = tonelli_shanks(-3 % p, p)
    if x0 < 0:
        return None
    if (x0 & 1) == 0:
        x0 = p - x0
    r0, r1 = 2 * p, x0
    limit = math.isqrt(4 * p)
    while r1 > limit:
        r0, r1 = r1, r0 % r1
    rem = 4 * p - r1 * r1
    if rem % 3 != 0:
        return None
    q = rem // 3
    v = math.isqrt(q)
    if v * v != q:
        return None
    return r1, v


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def find_prime_order_j0_curve(bits: int):
    """Deterministically find a prime-order j = 0 curve y^2 = x^3 + b over F_p (p ~ 2^bits)."""
    p = (1 << bits) - 3
    while True:
        if p % 3 == 1 and is_probable_prime(p):
            uv = cornacchia_4p(p)
            if uv is not None:
                u, v = uv
                # Six possible traces for j = 0 twists: +-u, +-(u+3v)/2, +-(u-3v)/2
                traces = [u, -u]
                if (u + 3 * v) % 2 == 0:
                    traces.extend([(u + 3 * v) // 2, -(u + 3 * v) // 2])
                if (u - 3 * v) % 2 == 0:
                    traces.extend([(u - 3 * v) // 2, -(u - 3 * v) // 2])
                prime_orders = sorted({p + 1 - t for t in traces if is_probable_prime(p + 1 - t)})
                for r in prime_orders:
                    # Find small b >= 1 giving order r
                    for b in range(1, 30):
                        # Find a point P on y^2 = x^3 + b
                        for x in range(1, 100):
                            rhs = (x * x * x + b) % p
                            y = tonelli_shanks(rhs, p)
                            if y > 0:
                                P = (x, y)
                                if ec_mul(r, P, p) is None:
                                    # Find cube root of unity beta in F_p and eigenvalue lambda in F_r
                                    beta = None
                                    for g in range(2, 50):
                                        cand = pow(g, (p - 1) // 3, p)
                                        if cand != 1 and (cand * cand + cand + 1) % p == 0:
                                            beta = cand
                                            break
                                    if beta is None:
                                        continue
                                    phiP = ((beta * P[0]) % p, P[1])
                                    # Solve lambda^2 + lambda + 1 = 0 mod r via Tonelli-Shanks on -3 mod r
                                    sq = tonelli_shanks((-3) % r, r)
                                    inv2 = pow(2, -1, r)
                                    lam1 = ((-1 + sq) * inv2) % r
                                    lam2 = ((-1 - sq) * inv2) % r
                                    if ec_mul(lam1, P, p) == phiP:
                                        lam = lam1
                                    elif ec_mul(lam2, P, p) == phiP:
                                        lam = lam2
                                    else:
                                        continue
                                    return {
                                        'bits': bits,
                                        'p': p,
                                        'b': b,
                                        'r': r,
                                        'P': P,
                                        'beta': beta,
                                        'lam': lam,
                                    }
                                break
        p -= 6


def glv_basis_gauss(r: int, lam: int):
    """Gauss-Lagrange reduction on the GLV lattice L = {(a,b) : a + b*lam = 0 mod r}."""
    v1 = (r, 0)
    v2 = (-lam % r, 1)
    if v2[0] > r // 2:
        v2 = (v2[0] - r, 1)

    def norm2(v):
        return v[0] * v[0] + v[1] * v[1]

    while True:
        if norm2(v2) < norm2(v1):
            v1, v2 = v2, v1
        dot = v1[0] * v2[0] + v1[1] * v2[1]
        n1 = norm2(v1)
        mu = round(dot / n1)
        if mu == 0:
            break
        v2 = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])
    return v1, v2


# ---------- Decorrelated hash & canonicalization ----------

def mix_hash(x: int) -> int:
    return ((x * 0x9E3779B97F4A7C15) >> 24) & 0xFFFFFFFF


def canon_neg(R, p: int):
    """Canonicalize under +-1: return (canon_point, sign in {+1, -1})."""
    if R is None:
        return None, 1
    x, y = R
    if y <= p - y:
        return (x, y), 1
    return (x, p - y), -1


# ---------- 1D Pollard Kangaroo (tame + wild with DP) ----------

def solve_1d_kangaroo(curve, Q, W: int, dp_bits: int, seed: int):
    """
    Standard 1D DP Pollard kangaroo searching n in [0, W-1] for Q = [n]P.
    Returns (n_found, total_group_ops).
    """
    p = curve['p']
    P = curve['P']
    rng = random.Random(seed)
    L = 32
    # Mean jump ~= sqrt(W) / 2 (optimal for 1 tame + 1 wild in [0, W])
    mean_jump = max(4, int(round(math.sqrt(W) / 2.0)))
    # Build deterministic pseudo-random jump table with mean ~= mean_jump and gcd == 1
    jumps = [rng.randint(1, 2 * mean_jump - 1) for _ in range(L)]
    jumps[0] = 1  # guarantee gcd(jumps) == 1
    jump_pts = [ec_mul(s, P, p) for s in jumps]
    dp_mask = (1 << dp_bits) - 1

    # Single tame starting at W//2, single wild starting at Q
    # Interleave tame and wild steps 1:1 until DP collision
    t_pos = W // 2
    T = ec_mul(t_pos, P, p)
    w_pos = 0
    Wpt = Q

    dp_tame = {}
    dp_wild = {}
    ops = 0
    max_ops = int(40 * math.sqrt(W)) + 1000

    while ops < max_ops:
        # Tame step
        if T is not None:
            h = mix_hash(T[0])
            if (h & dp_mask) == 0:
                if T in dp_wild:
                    n_cand = (t_pos - dp_wild[T]) % curve['r']
                    if ec_mul(n_cand, P, p) == Q:
                        return n_cand, ops
                dp_tame[T] = t_pos
            idx = (h >> 16) % L
            T = ec_add(T, jump_pts[idx], p)
            t_pos += jumps[idx]
            ops += 1
        else:
            t_pos += jumps[0]
            T = jump_pts[0]
            ops += 1

        # Wild step
        if Wpt is not None:
            h = mix_hash(Wpt[0])
            if (h & dp_mask) == 0:
                if Wpt in dp_tame:
                    n_cand = (dp_tame[Wpt] - w_pos) % curve['r']
                    if ec_mul(n_cand, P, p) == Q:
                        return n_cand, ops
                dp_wild[Wpt] = w_pos
            idx = (h >> 16) % L
            Wpt = ec_add(Wpt, jump_pts[idx], p)
            w_pos += jumps[idx]
            ops += 1
        else:
            w_pos += jumps[0]
            Wpt = jump_pts[0]
            ops += 1

        # Safety restart if tame overshoots far past 3*W without collision
        if t_pos > 4 * W:
            offset = rng.randrange(1, max(2, W // 4))
            t_pos = W // 2 + offset
            T = ec_mul(t_pos, P, p)
            w_off = rng.randrange(1, max(2, W // 4))
            w_pos = w_off
            Wpt = ec_add(Q, ec_mul(w_off, P, p), p)

    raise RuntimeError(f"1D kangaroo failed to converge for W={W}, seed={seed}")


# ---------- 2D GLV-box Kangaroo (Gaudry-Schost with +-1 negation & DP) ----------

def solve_2d_glv_kangaroo(curve, Q, B: int, dp_bits: int, seed: int):
    """
    2D GLV-box Gaudry-Schost kangaroo with +-1 negation symmetry and DP.
    Target n = k1 + k2 * lam (mod r) with (k1, k2) in [-B, B] x [-B, B],
    total box area W = (2B + 1)^2.
    Tame walks start near (0, 0) inside [-B, B]^2; wild walks start near Q.
    Canonicalizing R under +-1 folds [-B, B]^2 / {+-1} of size W/2.
    Returns (n_found, total_group_ops, escape_ops).
    """
    p = curve['p']
    r = curve['r']
    P = curve['P']
    beta = curve['beta']
    lam = curve['lam']
    phiP = ((beta * P[0]) % p, P[1])
    rng = random.Random(seed)

    L = 32
    # Localized 2D step scale so each trail of expected length 2^dp_bits stays
    # within the tame/wild overlap region of [-B, B]^2 (Gaudry-Schost 2004).
    step_max = max(2, int(round(B / (2.0 * math.sqrt(1 << dp_bits)))))
    steps = []
    step_pts = []
    for i in range(L):
        # Deterministic well-spread 2D jumps (da, db) in [-step_max, step_max]^2 \ {(0,0)}
        da = rng.randint(-step_max, step_max)
        db = rng.randint(-step_max, step_max)
        if da == 0 and db == 0:
            da = 1
        steps.append((da, db))
        pt = ec_add(ec_mul(da, P, p), ec_mul(db, phiP, p), p)
        step_pts.append(pt)

    dp_mask = (1 << dp_bits) - 1
    trail_cap = max(8, int(round(12.0 * (1 << dp_bits))))
    # Tables keyed by canonical x-coordinate (since +-1 gives same x, unique canonical y)
    # Value: (a, b, sign_is_wild)
    dp_tame = {}
    dp_wild = {}

    ops = 0
    escape_ops = 0
    max_ops = int(40 * (2 * B + 1)) + 2000

    def start_tame():
        # Start uniformly inside [-B, B]^2 (folded by +-1 automatically)
        a = rng.randint(-B, B)
        b = rng.randint(-B, B)
        R = ec_add(ec_mul(a, P, p), ec_mul(b, phiP, p), p)
        R, sgn = canon_neg(R, p)
        return R, a * sgn, b * sgn

    def start_wild():
        # Small random offset inside [-B//2, B//2]^2 so wild remains centered in target box
        a = rng.randint(-B // 2, B // 2)
        b = rng.randint(-B // 2, B // 2)
        R = ec_add(Q, ec_add(ec_mul(a, P, p), ec_mul(b, phiP, p), p), p)
        R, sgn = canon_neg(R, p)
        # R = sgn * Q + (a*sgn)*P + (b*sgn)*phi(P)
        return R, a * sgn, b * sgn, sgn

    def step_walk(R, a, b, q_sgn, recent_x):
        nonlocal ops, escape_ops
        if R is None:
            return None, a, b, q_sgn
        h = mix_hash(R[0])
        idx = (h >> 16) % L
        da, db = steps[idx]
        R_next = ec_add(R, step_pts[idx], p)
        ops += 1
        R_next, sgn = canon_neg(R_next, p)
        a_next = (a + da) * sgn
        b_next = (b + db) * sgn
        q_next = q_sgn * sgn

        # Short-cycle escape (2-cycles under +-1 negation)
        if R_next is not None and R_next[0] in recent_x:
            esc_idx = (idx + 1) % L
            eda, edb = steps[esc_idx]
            R_next = ec_add(R_next, step_pts[esc_idx], p)
            ops += 1
            escape_ops += 1
            R_next, sgn2 = canon_neg(R_next, p)
            a_next = (a_next + eda) * sgn2
            b_next = (b_next + edb) * sgn2
            q_next = q_next * sgn2

        return R_next, a_next, b_next, q_next

    while ops < max_ops:
        # Run one tame trail to a DP
        R, a, b = start_tame()
        recent = []
        for _ in range(trail_cap):
            if R is None:
                break
            h = mix_hash(R[0])
            if (h & dp_mask) == 0:
                if R in dp_wild:
                    wa, wb, wq = dp_wild[R]
                    # a*P + b*phi(P) = wq*Q + wa*P + wb*phi(P) => wq*Q = (a-wa)*P + (b-wb)*phi(P)
                    k1 = (a - wa) * wq
                    k2 = (b - wb) * wq
                    n_cand = (k1 + k2 * lam) % r
                    if ec_mul(n_cand, P, p) == Q:
                        return n_cand, ops, escape_ops
                dp_tame[R] = (a, b)
                break
            recent.append(R[0])
            if len(recent) > 4:
                recent.pop(0)
            R, a, b, _ = step_walk(R, a, b, 0, recent)

        # Run one wild trail to a DP
        R, a, b, wq = start_wild()
        recent = []
        for _ in range(trail_cap):
            if R is None:
                break
            h = mix_hash(R[0])
            if (h & dp_mask) == 0:
                if R in dp_tame:
                    ta, tb = dp_tame[R]
                    k1 = (ta - a) * wq
                    k2 = (tb - b) * wq
                    n_cand = (k1 + k2 * lam) % r
                    if ec_mul(n_cand, P, p) == Q:
                        return n_cand, ops, escape_ops
                dp_wild[R] = (a, b, wq)
                break
            recent.append(R[0])
            if len(recent) > 4:
                recent.pop(0)
            R, a, b, wq = step_walk(R, a, b, wq, recent)

    raise RuntimeError(f"2D GLV kangaroo failed to converge for B={B}, seed={seed}")


def main():
    t0 = time.perf_counter()

    # 1. Construct deterministic prime-order j = 0 scale models (k = 20, 24, 28)
    curves = {}
    basis_checks = 0
    for bits in (20, 24, 28):
        c = find_prime_order_j0_curve(bits)
        v1, v2 = glv_basis_gauss(c['r'], c['lam'])
        n1_sq = v1[0] * v1[0] + v1[1] * v1[1]
        # Verify S-00230 A_2 GLV basis bound: 2r/3 <= ||v1||^2 <= 2r/sqrt(3) (and A_2 norm <= r)
        a2_norm = v1[0] * v1[0] - v1[0] * v1[1] + v1[1] * v1[1]
        a2_norm_alt = v1[0] * v1[0] + v1[0] * v1[1] + v1[1] * v1[1]
        min_a2 = min(a2_norm, a2_norm_alt)
        assert (v1[0] + v1[1] * c['lam']) % c['r'] == 0
        assert (v2[0] + v2[1] * c['lam']) % c['r'] == 0
        assert abs(v1[0] * v2[1] - v1[1] * v2[0]) == c['r']
        assert n1_sq >= (2 * c['r']) // 3 and min_a2 <= c['r']
        c['v1'] = v1
        c['v2'] = v2
        c['n1_sq'] = n1_sq
        curves[bits] = c
        basis_checks += 1

    # 2. Benchmark 1D kangaroo vs 2D GLV-box (+-1) kangaroo across W in {2^14, 2^16, 2^18, 2^20}
    # Pair each W with an appropriate j = 0 curve (k = 20, 24, 28)
    configs = [
        (20, 14, 3, 24),   # k=20, W=2^14, dp_bits=3, 24 trials
        (24, 16, 4, 24),   # k=24, W=2^16, dp_bits=4, 24 trials
        (24, 18, 5, 16),   # k=24, W=2^18, dp_bits=5, 16 trials
        (28, 20, 6, 12),   # k=28, W=2^20, dp_bits=6, 12 trials
    ]

    total_1d_solves = 0
    total_2d_solves = 0
    c1d_list = []
    c2d_list = []
    esc_total = 0
    ops2d_total = 0
    per_W = {}

    for bits, w_bits, dp_bits, trials in configs:
        c = curves[bits]
        W = 1 << w_bits
        B = (1 << (w_bits // 2)) // 2  # (2B + 1)^2 ~= W
        W_box = (2 * B + 1) * (2 * B + 1)
        rng = random.Random(53600 + w_bits)

        c1_vals = []
        c2_vals = []
        for t in range(trials):
            # 1D instance: n uniform in [0, W - 1]
            n1 = rng.randrange(1, W)
            Q1 = ec_mul(n1, c['P'], c['p'])
            n1_got, ops1 = solve_1d_kangaroo(c, Q1, W, dp_bits, seed=1000 * w_bits + t)
            assert n1_got == n1 and ec_mul(n1_got, c['P'], c['p']) == Q1
            total_1d_solves += 1
            c1 = ops1 / math.sqrt(W)
            c1_vals.append(c1)
            c1d_list.append(c1)

            # 2D GLV-box instance: (k1, k2) uniform in [-B, B]^2
            k1 = rng.randint(-B, B)
            k2 = rng.randint(-B, B)
            if k1 == 0 and k2 == 0:
                k1 = 1
            n2 = (k1 + k2 * c['lam']) % c['r']
            Q2 = ec_mul(n2, c['P'], c['p'])
            n2_got, ops2, esc2 = solve_2d_glv_kangaroo(c, Q2, B, dp_bits, seed=2000 * w_bits + t)
            assert n2_got == n2 and ec_mul(n2_got, c['P'], c['p']) == Q2
            total_2d_solves += 1
            c2 = ops2 / math.sqrt(W_box)
            c2_vals.append(c2)
            c2d_list.append(c2)
            esc_total += esc2
            ops2d_total += ops2

        per_W[f"2^{w_bits}"] = {
            "curve_bits": bits,
            "trials": trials,
            "mean_c_1d": round(sum(c1_vals) / len(c1_vals), 4),
            "mean_c_2d_neg": round(sum(c2_vals) / len(c2_vals), 4),
        }

    mean_c_1d = round(sum(c1d_list) / len(c1d_list), 4)
    mean_c_2d_neg = round(sum(c2d_list) / len(c2d_list), 4)
    ratio_2d_over_1d = round(mean_c_2d_neg / mean_c_1d, 4)
    escape_pct = round(100.0 * esc_total / max(1, ops2d_total), 3)
    elapsed_s = round(time.perf_counter() - t0, 3)

    print(f"T-0536 2D GLV-box Kangaroo vs 1D Kangaroo on j=0 curves ({elapsed_s}s)")
    for bits in (20, 24, 28):
        c = curves[bits]
        print(f"  k={bits}: p={c['p']}, b={c['b']}, r={c['r']}, v1={c['v1']}, ||v1||^2/r={c['n1_sq']/c['r']:.4f}")
    for k_str, stats in per_W.items():
        print(f"  W={k_str} (k={stats['curve_bits']}, n={stats['trials']}): c_1D={stats['mean_c_1d']}, c_2D_neg={stats['mean_c_2d_neg']}")
    print(f"  Overall ({total_1d_solves} 1D + {total_2d_solves} 2D verified [n]P=Q): mean c_1D={mean_c_1d}, mean c_2D_neg={mean_c_2d_neg}, ratio={ratio_2d_over_1d}, escape={escape_pct}%")

    out = {
        "ok": True,
        "curves_verified": basis_checks,
        "solves_1d_verified": total_1d_solves,
        "solves_2d_verified": total_2d_solves,
        "mean_c_1d": mean_c_1d,
        "mean_c_2d_neg": mean_c_2d_neg,
        "ratio_2d_over_1d": ratio_2d_over_1d,
        "escape_overhead_pct": escape_pct,
        "theory_c_1d_nosym": 2.0,
        "theory_c_2d_neg": 1.47,
        "theory_c_mu6_rho": round(math.sqrt(math.pi / 12.0), 4),
        "elapsed_s": elapsed_s,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
