#!/usr/bin/env python3
"""
T-0474: 2D GLV-lattice Gaudry-Schost / Kangaroo search calibration vs
order-6 automorphism Pollard rho on prime-order j = 0 CM scale models (24, 32, 40 bits).

Deterministic, stdlib-only Python 3.
Generates prime-order j = 0 curves with exact GLV basis certification (|det| = r,
exact Gauss conditions), verifies 100% of recovered discrete logs via [n]P = Q in both
full-box uniform-n and bounded GLV sub-box regimes, and reports group operations,
DP memory, and variance vs calibrated order-6 Pollard rho.
"""
import json
import math
import random
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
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


def tonelli_shanks(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p_3(p: int):
    r0 = tonelli_shanks(-3, p)
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    c = math.isqrt((4 * p - b * b) // 3)
    return b, c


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
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def gauss_reduce_glv(r: int, lam: int):
    """Compute and certify exact Gauss-reduced 2D GLV plus-kernel basis {v1, v2}."""
    v1 = (r, 0)
    v2 = (-lam % r, 1)
    def norm2(v): return v[0] * v[0] + v[1] * v[1]
    def dot(u, v): return u[0] * v[0] + u[1] * v[1]
    while True:
        if norm2(v2) < norm2(v1):
            v1, v2 = v2, v1
        n1 = norm2(v1)
        d = dot(v1, v2)
        # Round d / n1 to nearest integer
        mu = (2 * d + n1) // (2 * n1)
        if mu == 0:
            break
        v2 = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])
    # Certify S-00536 conditions:
    assert (v1[0] + v1[1] * lam) % r == 0
    assert (v2[0] + v2[1] * lam) % r == 0
    det = v1[0] * v2[1] - v1[1] * v2[0]
    assert abs(det) == r
    assert norm2(v1) <= norm2(v2)
    assert 2 * abs(dot(v1, v2)) <= norm2(v1)
    assert 3 * (norm2(v1) ** 2) <= 4 * (r ** 2)
    return v1, v2


def find_j0_curve(k: int):
    c = 1 if ((1 << k) - 1) % 2 == 1 else 2
    while True:
        p = (1 << k) - c
        if p % 3 == 1 and is_prime(p):
            A, B = cornacchia_4p_3(p)
            cands = set()
            for sa in (A, -A):
                cands.add(p + 1 - sa)
                for sb in (B, -B):
                    t2 = sa + 3 * sb
                    if t2 % 2 == 0:
                        cands.add(p + 1 - t2 // 2)
            prime_cands = [r for r in sorted(cands) if r > 3 and (r - 1) % 6 == 0 and is_prime(r)]
            if prime_cands:
                for b in range(2, 500):
                    if pow(b, (p - 1) // 2, p) == 1 or pow(b, (p - 1) // 3, p) == 1:
                        continue
                    P = None
                    for x in range(1, 500):
                        y = tonelli_shanks((x * x * x + b) % p, p)
                        if y is not None and y != 0:
                            P = (x, y)
                            break
                    if P is None:
                        continue
                    hits = [r for r in prime_cands if ec_mul(r, P, p) is None]
                    if len(hits) == 1:
                        r = hits[0]
                        g = 2
                        while pow(g, (p - 1) // 3, p) == 1:
                            g += 1
                        beta = pow(g, (p - 1) // 3, p)
                        sq = tonelli_shanks(-3, r)
                        i2 = pow(2, -1, r)
                        lam = None
                        for lc in (((-1 + sq) * i2) % r, ((-1 - sq) * i2) % r):
                            if ec_mul(lc, P, p) == ((beta * P[0]) % p, P[1]):
                                lam = lc
                                break
                        assert lam is not None
                        v1, v2 = gauss_reduce_glv(r, lam)
                        phiP = ((beta * P[0]) % p, P[1])
                        return dict(k=k, p=p, c=c, b=b, r=r, P=P, phiP=phiP, beta=beta, lam=lam, v1=v1, v2=v2)
        c += 2


def solve_order6_rho(curve, n_true: int, rng: random.Random, batch_w: int = 32):
    """Calibrated batched order-6 Pollard rho returning (ops, dp_count)."""
    p, r, P, beta, lam = curve["p"], curve["r"], curve["P"], curve["beta"], curve["lam"]
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    Q = ec_mul(n_true, P, p)
    table_l = 32
    steps = []
    for _ in range(table_l):
        sa, sb = rng.randrange(1, r), rng.randrange(1, r)
        steps.append((ec_add(ec_mul(sa, P, p), ec_mul(sb, Q, p), p), sa, sb))

    def canon6(pt, a, bq):
        x, y = pt
        x1, x2 = (beta * x) % p, (beta2 * x) % p
        if x <= x1 and x <= x2:
            bx, f = x, 1
        elif x1 <= x2:
            bx, f = x1, lam
        else:
            bx, f = x2, lam2
        ny = (p - y) if y else 0
        if y <= ny:
            by, s = y, 1
        else:
            by, s = ny, -1
        if f != 1 or s != 1:
            fs = (f * s) % r
            a, bq = (a * fs) % r, (bq * fs) % r
        return (bx, by), a, bq

    dp_bits = max(2, int(round(math.log2(math.sqrt(r)) / 2)) - 1)
    dp_mask = (1 << dp_bits) - 1
    max_tlen = 16 * (dp_mask + 1)

    def spawn():
        while True:
            ta, tb = rng.randrange(1, r), rng.randrange(1, r)
            pt = ec_add(ec_mul(ta, P, p), ec_mul(tb, Q, p), p)
            if pt is not None:
                return canon6(pt, ta, tb)

    pts, a_arr, b_arr, tlen, hist = [], [], [], [], []
    for _ in range(batch_w):
        pt, ta, tb = spawn()
        pts.append(pt); a_arr.append(ta); b_arr.append(tb); tlen.append(0); hist.append([pt[0], -1, -1])

    dp = {}
    ops = 0
    while True:
        normal, special, dxs = [], [], []
        for w in range(batch_w):
            x1 = pts[w][0]
            j = (x1 * 0x9E3779B9) % table_l
            sx = steps[j][0][0]
            if x1 == sx:
                special.append((w, j))
            else:
                normal.append((w, j))
                dxs.append((sx - x1) % p)
        m = len(normal)
        if m > 0:
            pref = [0] * m
            acc = 1
            for i in range(m):
                acc = (acc * dxs[i]) % p
                pref[i] = acc
            inv_acc = pow(acc, -1, p)
            ops += m
            for i in range(m - 1, -1, -1):
                inv_dx = (inv_acc * pref[i - 1]) % p if i > 0 else inv_acc
                inv_acc = (inv_acc * dxs[i]) % p
                w, j = normal[i]
                x1, y1 = pts[w]
                (sx, sy), sa, sb = steps[j]
                le = ((sy - y1) * inv_dx) % p
                x3 = (le * le - x1 - sx) % p
                y3 = (le * (x1 - x3) - y1) % p
                pts[w], a_arr[w], b_arr[w] = canon6((x3, y3), (a_arr[w] + sa) % r, (b_arr[w] + sb) % r)
                tlen[w] += 1
        for w, j in special:
            Spt, sa, sb = steps[j]
            npt = ec_add(pts[w], Spt, p)
            ops += 1
            if npt is None:
                pts[w], a_arr[w], b_arr[w] = spawn(); tlen[w] = 0; hist[w] = [pts[w][0], -1, -1]
            else:
                pts[w], a_arr[w], b_arr[w] = canon6(npt, (a_arr[w] + sa) % r, (b_arr[w] + sb) % r)
                tlen[w] += 1
        for w in range(batch_w):
            pt = pts[w]; cx = pt[0]
            if cx == hist[w][0] or cx == hist[w][1] or cx == hist[w][2]:
                ej = ((cx * 0x9E3779B9) + 1) % table_l
                Spt, sa, sb = steps[ej]
                npt = ec_add(pt, Spt, p); ops += 1
                if npt is None:
                    pts[w], a_arr[w], b_arr[w] = spawn(); tlen[w] = 0; hist[w] = [pts[w][0], -1, -1]
                else:
                    pts[w], a_arr[w], b_arr[w] = canon6(npt, (a_arr[w] + sa) % r, (b_arr[w] + sb) % r)
                    hist[w] = [pts[w][0], -1, -1]
                continue
            hist[w][2], hist[w][1], hist[w][0] = hist[w][1], hist[w][0], cx
            if (cx & dp_mask) == 0:
                if pt in dp:
                    a0, b0 = dp[pt]
                    db = (b0 - b_arr[w]) % r
                    if db != 0:
                        cand = ((a_arr[w] - a0) * pow(db, -1, r)) % r
                        assert cand == n_true and ec_mul(cand, P, p) == Q
                        return ops, len(dp)
                    pts[w], a_arr[w], b_arr[w] = spawn(); tlen[w] = 0; hist[w] = [pts[w][0], -1, -1]
                else:
                    dp[pt] = (a_arr[w], b_arr[w]); tlen[w] = 0
            elif tlen[w] >= max_tlen:
                pts[w], a_arr[w], b_arr[w] = spawn(); tlen[w] = 0; hist[w] = [pts[w][0], -1, -1]


def solve_glv_2d_kangaroo(curve, k1_true: int, k2_true: int, B1: int, B2: int, rng: random.Random, batch_w: int = 32):
    """
    2D GLV-lattice Gaudry-Schost / Kangaroo search on [-B1, B1] x [-B2, B2]
    with Montgomery batch inversion and distinguished points.
    Returns (ops, dp_count).
    """
    p, r, P, phiP, lam = curve["p"], curve["r"], curve["P"], curve["phiP"], curve["lam"]
    n_true = (k1_true + k2_true * lam) % r
    Q = ec_mul(n_true, P, p)

    # 2D area A = (2*B1 + 1)*(2*B2 + 1)
    area = (2 * B1 + 1) * (2 * B2 + 1)
    sqrt_a = max(4.0, math.sqrt(area))
    dp_bits = max(2, int(round(math.log2(sqrt_a) / 2)) - 1)
    dp_mask = (1 << dp_bits) - 1
    max_tlen = 16 * (dp_mask + 1)

    # Zero-mean small 2D steps so walks diffuse across [-B1, B1] x [-B2, B2]
    table_l = 32
    s1_max = max(1, int(round(B1 / max(4.0, (sqrt_a ** 0.5) * 0.6))))
    s2_max = max(1, int(round(B2 / max(4.0, (sqrt_a ** 0.5) * 0.6))))
    steps = []
    for _ in range(table_l):
        d1 = rng.randint(-s1_max, s1_max)
        d2 = rng.randint(-s2_max, s2_max)
        if d1 == 0 and d2 == 0:
            d1 = 1
        Spt = ec_add(ec_mul(d1, P, p), ec_mul(d2, phiP, p), p)
        while Spt is None:
            d1 = rng.randint(-s1_max, s1_max)
            d2 = rng.randint(-s2_max, s2_max)
            Spt = ec_add(ec_mul(d1, P, p), ec_mul(d2, phiP, p), p)
        steps.append((Spt, d1, d2))

    # Tame starts in [-B1, B1] x [-B2, B2]; Wild starts at Q + [-B1//2, B1//2] x [-B2//2, B2//2]
    half1 = max(1, B1 // 2)
    half2 = max(1, B2 // 2)

    def spawn(is_wild: bool):
        while True:
            if is_wild:
                c1 = rng.randint(-half1, half1)
                c2 = rng.randint(-half2, half2)
                pt = ec_add(Q, ec_add(ec_mul(c1, P, p), ec_mul(c2, phiP, p), p), p)
            else:
                c1 = rng.randint(-B1, B1)
                c2 = rng.randint(-B2, B2)
                pt = ec_add(ec_mul(c1, P, p), ec_mul(c2, phiP, p), p)
            if pt is not None:
                return pt, c1, c2

    # Half tame, half wild lanes
    is_wild = [i >= batch_w // 2 for i in range(batch_w)]
    pts, c1_arr, c2_arr, tlen = [], [], [], []
    for w in range(batch_w):
        pt, c1, c2 = spawn(is_wild[w])
        pts.append(pt); c1_arr.append(c1); c2_arr.append(c2); tlen.append(0)

    dp_tame = {}
    dp_wild = {}
    ops = 0

    while True:
        normal, special, dxs = [], [], []
        for w in range(batch_w):
            x1 = pts[w][0]
            j = (x1 * 0x9E3779B9) % table_l
            sx = steps[j][0][0]
            if x1 == sx:
                special.append((w, j))
            else:
                normal.append((w, j))
                dxs.append((sx - x1) % p)
        m = len(normal)
        if m > 0:
            pref = [0] * m
            acc = 1
            for i in range(m):
                acc = (acc * dxs[i]) % p
                pref[i] = acc
            inv_acc = pow(acc, -1, p)
            ops += m
            for i in range(m - 1, -1, -1):
                inv_dx = (inv_acc * pref[i - 1]) % p if i > 0 else inv_acc
                inv_acc = (inv_acc * dxs[i]) % p
                w, j = normal[i]
                x1, y1 = pts[w]
                (sx, sy), d1, d2 = steps[j]
                le = ((sy - y1) * inv_dx) % p
                x3 = (le * le - x1 - sx) % p
                y3 = (le * (x1 - x3) - y1) % p
                pts[w] = (x3, y3)
                c1_arr[w] += d1
                c2_arr[w] += d2
                tlen[w] += 1
        for w, j in special:
            Spt, d1, d2 = steps[j]
            npt = ec_add(pts[w], Spt, p)
            ops += 1
            if npt is None:
                pts[w], c1_arr[w], c2_arr[w] = spawn(is_wild[w]); tlen[w] = 0
            else:
                pts[w] = npt; c1_arr[w] += d1; c2_arr[w] += d2; tlen[w] += 1
        for w in range(batch_w):
            pt = pts[w]
            if (pt[0] & dp_mask) == 0:
                if is_wild[w]:
                    if pt in dp_tame:
                        t1, t2 = dp_tame[pt]
                        k1_rec = t1 - c1_arr[w]
                        k2_rec = t2 - c2_arr[w]
                        n_rec = (k1_rec + k2_rec * lam) % r
                        if ec_mul(n_rec, P, p) == Q:
                            assert n_rec == n_true
                            return ops, len(dp_tame) + len(dp_wild)
                    dp_wild[pt] = (c1_arr[w], c2_arr[w])
                    tlen[w] = 0
                else:
                    if pt in dp_wild:
                        w1, w2 = dp_wild[pt]
                        k1_rec = c1_arr[w] - w1
                        k2_rec = c2_arr[w] - w2
                        n_rec = (k1_rec + k2_rec * lam) % r
                        if ec_mul(n_rec, P, p) == Q:
                            assert n_rec == n_true
                            return ops, len(dp_tame) + len(dp_wild)
                    dp_tame[pt] = (c1_arr[w], c2_arr[w])
                    tlen[w] = 0
            elif tlen[w] >= max_tlen:
                pts[w], c1_arr[w], c2_arr[w] = spawn(is_wild[w]); tlen[w] = 0


def mean_std(vals):
    m = sum(vals) / len(vals)
    v = sum((x - m) ** 2 for x in vals) / len(vals)
    return round(m, 1), round(math.sqrt(v), 1)


def main():
    t0 = time.time()
    curves = {k: find_j0_curve(k) for k in (24, 32, 40)}
    total_solves = 0
    full_rows = []
    subbox_rows = []

    # 1. Full-box uniform-n regime: k = 24 (6 trials), k = 32 (4 trials), k = 40 (2 trials for rho, 2 for 2D GLV)
    for k, trials in ((24, 6), (32, 4), (40, 2)):
        c = curves[k]
        rng = random.Random(47400 + k)
        v1, v2 = c["v1"], c["v2"]
        B1 = (abs(v1[0]) + abs(v2[0]) + 1) // 2
        B2 = (abs(v1[1]) + abs(v2[1]) + 1) // 2
        rho_ops, rho_dps, gs_ops, gs_dps = [], [], [], []
        for _ in range(trials):
            # Sample uniform n via Babai box or directly
            k1 = rng.randint(-B1, B1)
            k2 = rng.randint(-B2, B2)
            n_true = (k1 + k2 * c["lam"]) % c["r"]
            if n_true == 0:
                k1 += 1; n_true = (k1 + k2 * c["lam"]) % c["r"]
            ro, rd = solve_order6_rho(c, n_true, rng)
            go, gd = solve_glv_2d_kangaroo(c, k1, k2, B1, B2, rng)
            rho_ops.append(ro); rho_dps.append(rd)
            gs_ops.append(go); gs_dps.append(gd)
            total_solves += 2
        rm, rs = mean_std(rho_ops)
        gm, gs = mean_std(gs_ops)
        sr = math.sqrt(c["r"])
        row = {
            "k": k, "r": c["r"], "trials": trials,
            "rho6_mean_ops": rm, "rho6_std_ops": rs, "rho6_c": round(rm / sr, 4),
            "rho6_mean_dps": round(sum(rho_dps) / trials, 1),
            "glv2d_mean_ops": gm, "glv2d_std_ops": gs, "glv2d_c": round(gm / sr, 4),
            "glv2d_mean_dps": round(sum(gs_dps) / trials, 1),
            "overhead_ratio_glv_over_rho6": round(gm / rm, 3),
        }
        full_rows.append(row)
        print(
            f"  FULL k={k}: rho6={rm:.0f} (c={row['rho6_c']:.3f}, DPs={row['rho6_mean_dps']:.0f}) "
            f"vs glv2d={gm:.0f} (c={row['glv2d_c']:.3f}, DPs={row['glv2d_mean_dps']:.0f}) "
            f"ratio={row['overhead_ratio_glv_over_rho6']:.2f}x"
        )

    # 2. Bounded GLV sub-box regime: alpha1 = alpha2 = a/2 (sum = alpha_sum < 1)
    # Test crossover at k = 32 across alpha_sum in {0.60, 0.75, 0.85}, plus k = 40 at alpha_sum in {0.60, 0.70}
    subbox_configs = [
        (24, 0.70, 6),
        (32, 0.60, 6),
        (32, 0.75, 4),
        (32, 0.85, 4),
        (40, 0.60, 4),
        (40, 0.70, 3),
    ]
    for k, asum, trials in subbox_configs:
        c = curves[k]
        rng = random.Random(47450 + k * 100 + int(asum * 100))
        B = max(8, int(round(c["r"] ** (asum / 2.0))))
        gs_ops, gs_dps = [], []
        for _ in range(trials):
            k1 = rng.randint(-B, B)
            k2 = rng.randint(-B, B)
            if k1 == 0 and k2 == 0:
                k1 = 1
            go, gd = solve_glv_2d_kangaroo(c, k1, k2, B, B, rng)
            gs_ops.append(go); gs_dps.append(gd)
            total_solves += 1
        gm, gs = mean_std(gs_ops)
        rho6_pred = round(math.sqrt(math.pi * c["r"] / 12.0), 1)
        box_sqrt = math.sqrt((2 * B + 1) ** 2)
        speedup = round(rho6_pred / gm, 2)
        row = {
            "k": k, "alpha_sum": asum, "B": B, "trials": trials,
            "glv2d_mean_ops": gm, "glv2d_std_ops": gs,
            "glv2d_over_sqrt_area": round(gm / box_sqrt, 3),
            "glv2d_mean_dps": round(sum(gs_dps) / trials, 1),
            "rho6_baseline_ops": rho6_pred,
            "speedup_vs_rho6": speedup,
        }
        subbox_rows.append(row)
        print(
            f"  SUBBOX k={k} alpha_sum={asum:.2f} (B={B}): glv2d={gm:.0f} (ops/sqrt(A)={row['glv2d_over_sqrt_area']:.2f}) "
            f"vs rho6_base={rho6_pred:.0f} -> speedup={speedup:.2f}x"
        )

    elapsed = round(time.time() - t0, 3)
    summary = {
        "ok": True,
        "curves_certified": 3,
        "bit_sizes": [24, 32, 40],
        "total_verified_solves": total_solves,
        "full_k24_ratio": full_rows[0]["overhead_ratio_glv_over_rho6"],
        "full_k32_ratio": full_rows[1]["overhead_ratio_glv_over_rho6"],
        "full_k40_ratio": full_rows[2]["overhead_ratio_glv_over_rho6"],
        "subbox_k32_a060_speedup": subbox_rows[1]["speedup_vs_rho6"],
        "subbox_k32_a075_speedup": subbox_rows[2]["speedup_vs_rho6"],
        "subbox_k32_a085_speedup": subbox_rows[3]["speedup_vs_rho6"],
        "subbox_k40_a060_speedup": subbox_rows[4]["speedup_vs_rho6"],
        "subbox_k40_a070_speedup": subbox_rows[5]["speedup_vs_rho6"],
        "elapsed_s": elapsed,
    }
    print(f"Total verified solves: {total_solves} in {elapsed}s")
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
