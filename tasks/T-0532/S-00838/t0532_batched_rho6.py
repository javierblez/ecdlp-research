#!/usr/bin/env python3
"""
T-0532: Full-cost Montgomery-batched order-6 distinguished-point Pollard rho
calibration on prime-order j = 0 pseudo-Mersenne scale models (k = 24, 28, 32, 36).

Deterministic, stdlib-only Python 3.
Counts every EC addition, doubling, field multiplication, inversion, precomputation,
trail start, fruitless 2-/3-cycle escape, and final [n]P = Q verification.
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
    """Find (A, B) with A^2 + 3*B^2 = 4*p using Cornacchia's algorithm."""
    r0 = tonelli_shanks(-3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0  # ensure r0 is odd so r0^2 = -3 mod 4p
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    c2 = rem // 3
    c = math.isqrt(c2)
    assert c * c == c2
    return b, c


def ec_add_raw(P, Q, p: int, stats=None, bucket="walk"):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            if stats is not None:
                stats[f"{bucket}_ec_adds"] += 1
            return None
        inv = pow((2 * y1) % p, -1, p)
        lam = (3 * x1 * x1 * inv) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        if stats is not None:
            stats[f"{bucket}_ec_dbls"] += 1
            stats[f"{bucket}_field_muls"] += 4  # x1^2, 3*x1^2*inv, lam^2, lam*(x1-x3)
            stats[f"{bucket}_field_invs"] += 1
        return (x3, y3)
    inv = pow((x2 - x1) % p, -1, p)
    lam = ((y2 - y1) * inv) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    if stats is not None:
        stats[f"{bucket}_ec_adds"] += 1
        stats[f"{bucket}_field_muls"] += 3  # (y2-y1)*inv, lam^2, lam*(x1-x3)
        stats[f"{bucket}_field_invs"] += 1
    return (x3, y3)


def ec_mul_counted(k: int, P, p: int, stats=None, bucket="precomp"):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_raw(R, Q, p, stats, bucket)
        k >>= 1
        if k > 0:
            Q = ec_add_raw(Q, Q, p, stats, bucket)
    return R


def find_j0_curve(k: int):
    """Deterministically find smallest c >= 1, b >= 2 with p = 2^k - c prime (1 mod 3), #E = r prime."""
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
                # Find smallest b >= 2 that is non-square and non-cube mod p
                for b in range(2, 500):
                    if pow(b, (p - 1) // 2, p) == 1:
                        continue
                    if pow(b, (p - 1) // 3, p) == 1:
                        continue
                    # Find first affine point (x, y)
                    P = None
                    for x in range(1, 500):
                        rhs = (x * x * x + b) % p
                        y = tonelli_shanks(rhs, p)
                        if y is not None and y != 0:
                            P = (x, y)
                            break
                    if P is None:
                        continue
                    hits = [r for r in prime_cands if ec_mul_counted(r, P, p) is None]
                    if len(hits) == 1:
                        r = hits[0]
                        assert abs(r - (p + 1)) <= 2 * math.isqrt(p)
                        # Find primitive cube root beta mod p and matching lambda mod r
                        g = 2
                        while pow(g, (p - 1) // 3, p) == 1:
                            g += 1
                        beta = pow(g, (p - 1) // 3, p)
                        sq = tonelli_shanks(-3, r)
                        i2 = pow(2, -1, r)
                        lam = None
                        for lcand in (((-1 + sq) * i2) % r, ((-1 - sq) * i2) % r):
                            if ec_mul_counted(lcand, P, p) == ((beta * P[0]) % p, P[1]):
                                lam = lcand
                                break
                        assert lam is not None and (lam * lam + lam + 1) % r == 0
                        return dict(k=k, p=p, c=c, b=b, r=r, P=P, beta=beta, lam=lam)
        c += 2


def new_stats():
    return {
        "precomp_ec_adds": 0, "precomp_ec_dbls": 0,
        "precomp_field_muls": 0, "precomp_field_invs": 0,
        "walk_ec_adds": 0, "walk_ec_dbls": 0,
        "walk_field_muls": 0, "walk_field_invs": 0,
        "walk_batch_invs": 0,
        "escape_count": 0, "escape_ec_ops": 0,
        "verify_ec_adds": 0, "verify_ec_dbls": 0,
        "verify_field_muls": 0, "verify_field_invs": 0,
    }


def canon6(pt, a: int, bq: int, p: int, r: int, beta: int, beta2: int, lam: int, lam2: int, stats):
    """Canonicalize point under mu_6 = {+-1, +-phi, +-phi^2}, counting the 2 field muls."""
    x, y = pt
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    stats["walk_field_muls"] += 2
    if x <= x1 and x <= x2:
        bx, f = x, 1
    elif x1 <= x2:
        bx, f = x1, lam
    else:
        bx, f = x2, lam2
    neg_y = (p - y) if y else 0
    if y <= neg_y:
        by, s = y, 1
    else:
        by, s = neg_y, -1
    if f != 1 or s != 1:
        fs = (f * s) % r
        a = (a * fs) % r
        bq = (bq * fs) % r
    return (bx, by), a, bq


def solve_batched_rho6(curve, n_true: int, rng: random.Random, batch_w: int = 32, table_l: int = 32):
    p = curve["p"]
    r = curve["r"]
    P = curve["P"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r

    # Target point Q = [n_true]P (problem input; not counted in solver work)
    Q = ec_mul_counted(n_true, P, p)
    stats = new_stats()

    # 1. Precomputation: step table of size L = 32
    steps = []
    for _ in range(table_l):
        sa = rng.randrange(1, r)
        sb = rng.randrange(1, r)
        sP = ec_mul_counted(sa, P, p, stats, "precomp")
        sQ = ec_mul_counted(sb, Q, p, stats, "precomp")
        Spt = ec_add_raw(sP, sQ, p, stats, "precomp")
        steps.append((Spt, sa, sb))

    # 2. Initialize W parallel trails
    dp_bits = max(2, int(round(math.log2(math.sqrt(r)) / 2)) - 1)
    dp_mask = (1 << dp_bits) - 1
    max_trail_len = 16 * (dp_mask + 1)

    pts = []
    a_arr = []
    b_arr = []
    tlen = []
    # Track last 3 canonical x-coords per trail for immediate 2-/3-cycle detection
    hist = []

    def spawn_trail(bucket="precomp"):
        ta = rng.randrange(1, r)
        tb = rng.randrange(1, r)
        tP = ec_mul_counted(ta, P, p, stats, bucket)
        tQ = ec_mul_counted(tb, Q, p, stats, bucket)
        pt = ec_add_raw(tP, tQ, p, stats, bucket)
        while pt is None:
            ta = rng.randrange(1, r)
            tb = rng.randrange(1, r)
            tP = ec_mul_counted(ta, P, p, stats, bucket)
            tQ = ec_mul_counted(tb, Q, p, stats, bucket)
            pt = ec_add_raw(tP, tQ, p, stats, bucket)
        pt, ta, tb = canon6(pt, ta, tb, p, r, beta, beta2, lam, lam2, stats)
        return pt, ta, tb

    for _ in range(batch_w):
        pt, ta, tb = spawn_trail()
        pts.append(pt)
        a_arr.append(ta)
        b_arr.append(tb)
        tlen.append(0)
        hist.append([pt[0], -1, -1])

    dp_table = {}
    recovered = None

    while recovered is None:
        # Select step for each trail; if last step hit a 2-/3-cycle, apply deterministic escape offset
        idx_list = []
        dx_list = []
        special = []  # indices where x1 == x2 (fallback to individual add/dbl)
        normal = []

        for w in range(batch_w):
            x1, y1 = pts[w]
            j = (x1 * 0x9E3779B9) % table_l
            Spt, sa, sb = steps[j]
            if x1 == Spt[0]:
                special.append((w, j))
            else:
                normal.append((w, j))
                dx_list.append((Spt[0] - x1) % p)

        # Montgomery batch inversion for all normal additions
        m = len(normal)
        if m > 0:
            pref = [0] * m
            acc = 1
            for i in range(m):
                acc = (acc * dx_list[i]) % p
                pref[i] = acc
            inv_acc = pow(acc, -1, p)
            stats["walk_batch_invs"] += 1
            stats["walk_field_invs"] += 1
            # 3*(m-1) muls for Montgomery trick + 3*m muls for affine EC additions
            stats["walk_field_muls"] += 3 * max(0, m - 1) + 3 * m
            stats["walk_ec_adds"] += m

            for i in range(m - 1, -1, -1):
                inv_dx = (inv_acc * pref[i - 1]) % p if i > 0 else inv_acc
                inv_acc = (inv_acc * dx_list[i]) % p
                w, j = normal[i]
                x1, y1 = pts[w]
                (sx, sy), sa, sb = steps[j]
                lam_ec = ((sy - y1) * inv_dx) % p
                x3 = (lam_ec * lam_ec - x1 - sx) % p
                y3 = (lam_ec * (x1 - x3) - y1) % p
                na = (a_arr[w] + sa) % r
                nb = (b_arr[w] + sb) % r
                npt, na, nb = canon6((x3, y3), na, nb, p, r, beta, beta2, lam, lam2, stats)
                pts[w], a_arr[w], b_arr[w] = npt, na, nb
                tlen[w] += 1

        # Handle special x1 == sx cases individually
        for w, j in special:
            Spt, sa, sb = steps[j]
            npt = ec_add_raw(pts[w], Spt, p, stats, "walk")
            if npt is None:
                pts[w], a_arr[w], b_arr[w] = spawn_trail("walk")
                tlen[w] = 0
                hist[w] = [pts[w][0], -1, -1]
                stats["escape_count"] += 1
            else:
                na = (a_arr[w] + sa) % r
                nb = (b_arr[w] + sb) % r
                npt, na, nb = canon6(npt, na, nb, p, r, beta, beta2, lam, lam2, stats)
                pts[w], a_arr[w], b_arr[w] = npt, na, nb
                tlen[w] += 1

        # Check DPs and fruitless 2-/3-cycles
        for w in range(batch_w):
            pt = pts[w]
            cx = pt[0]
            # Immediate 2-cycle or 3-cycle detection
            if cx == hist[w][0] or cx == hist[w][1] or cx == hist[w][2]:
                # Deterministic escape: add S_{(cx + 1) % L}
                ej = ((cx * 0x9E3779B9) + 1) % table_l
                Spt, sa, sb = steps[ej]
                npt = ec_add_raw(pt, Spt, p, stats, "walk")
                stats["escape_count"] += 1
                stats["escape_ec_ops"] += 1
                if npt is None:
                    pts[w], a_arr[w], b_arr[w] = spawn_trail("walk")
                    tlen[w] = 0
                    hist[w] = [pts[w][0], -1, -1]
                else:
                    na = (a_arr[w] + sa) % r
                    nb = (b_arr[w] + sb) % r
                    npt, na, nb = canon6(npt, na, nb, p, r, beta, beta2, lam, lam2, stats)
                    pts[w], a_arr[w], b_arr[w] = npt, na, nb
                    hist[w] = [npt[0], -1, -1]
                continue

            hist[w][2] = hist[w][1]
            hist[w][1] = hist[w][0]
            hist[w][0] = cx

            if (cx & dp_mask) == 0:
                if pt in dp_table:
                    a0, b0 = dp_table[pt]
                    db = (b0 - b_arr[w]) % r
                    if db != 0:
                        cand = ((a_arr[w] - a0) * pow(db, -1, r)) % r
                        # Verify [cand]P == Q (counted in verify bucket!)
                        chk = ec_mul_counted(cand, P, p, stats, "verify")
                        assert chk == Q and cand == n_true
                        recovered = cand
                        break
                    else:
                        # Self-collision / fruitless hit: restart trail
                        pts[w], a_arr[w], b_arr[w] = spawn_trail("walk")
                        tlen[w] = 0
                        hist[w] = [pts[w][0], -1, -1]
                        stats["escape_count"] += 1
                else:
                    dp_table[pt] = (a_arr[w], b_arr[w])
                    tlen[w] = 0
            elif tlen[w] >= max_trail_len:
                pts[w], a_arr[w], b_arr[w] = spawn_trail("walk")
                tlen[w] = 0
                hist[w] = [pts[w][0], -1, -1]
                stats["escape_count"] += 1

    return recovered, stats


def ols_slope(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main():
    t0 = time.time()
    schedule = [(24, 10), (28, 8), (32, 6), (36, 4)]
    rows = []
    total_solves = 0
    total_verified = 0

    for k, trials in schedule:
        curve = find_j0_curve(k)
        rng = random.Random(53200 + k)
        walk_ops_list = []
        full_ops_list = []
        precomp_ops_list = []
        escape_list = []
        batch_inv_list = []
        fmul_list = []

        for _ in range(trials):
            n_true = rng.randrange(1, curve["r"])
            rec, st = solve_batched_rho6(curve, n_true, rng, batch_w=32, table_l=32)
            assert rec == n_true
            total_solves += 1
            total_verified += 1
            pre_ec = st["precomp_ec_adds"] + st["precomp_ec_dbls"]
            walk_ec = st["walk_ec_adds"] + st["walk_ec_dbls"]
            ver_ec = st["verify_ec_adds"] + st["verify_ec_dbls"]
            full_ec = pre_ec + walk_ec + ver_ec
            walk_ops_list.append(walk_ec)
            full_ops_list.append(full_ec)
            precomp_ops_list.append(pre_ec)
            escape_list.append(st["escape_count"])
            batch_inv_list.append(st["walk_batch_invs"])
            fmul_list.append(st["precomp_field_muls"] + st["walk_field_muls"] + st["verify_field_muls"])

        sr = math.sqrt(curve["r"])
        mw = sum(walk_ops_list) / trials
        mf = sum(full_ops_list) / trials
        mp = sum(precomp_ops_list) / trials
        row = {
            "k": k, "p": curve["p"], "c": curve["c"], "b": curve["b"], "r": curve["r"],
            "trials": trials,
            "mean_walk_ec_ops": round(mw, 2),
            "mean_full_ec_ops": round(mf, 2),
            "mean_precomp_ec_ops": round(mp, 2),
            "walk_c6": round(mw / sr, 4),
            "full_c6": round(mf / sr, 4),
            "precomp_share": round(mp / mf, 4),
            "mean_escapes": round(sum(escape_list) / trials, 2),
            "mean_batch_invs": round(sum(batch_inv_list) / trials, 2),
            "mean_total_fmuls": round(sum(fmul_list) / trials, 1),
        }
        rows.append(row)
        print(
            f"  k={k:2d} p=2^{k}-{curve['c']} b={curve['b']} r={curve['r']} ({trials} solves): "
            f"walk_c6={row['walk_c6']:.4f} full_c6={row['full_c6']:.4f} "
            f"precomp_share={row['precomp_share']:.4f} escapes={row['mean_escapes']:.1f}"
        )

    xs = [math.log2(row["r"]) for row in rows]
    walk_slope = round(ols_slope(xs, [math.log2(row["mean_walk_ec_ops"]) for row in rows]), 4)
    full_slope = round(ols_slope(xs, [math.log2(row["mean_full_ec_ops"]) for row in rows]), 4)
    precomp_monotone_dec = all(
        rows[i]["precomp_share"] > rows[i + 1]["precomp_share"] for i in range(len(rows) - 1)
    )
    elapsed = round(time.time() - t0, 3)
    print(f"OLS slope walk_only={walk_slope:.4f}, full_cost={full_slope:.4f} (theory 0.5000, c6=0.5117), elapsed={elapsed}s")

    summary = {
        "ok": True,
        "bit_sizes_tested": [row["k"] for row in rows],
        "total_solves": total_solves,
        "all_verified": total_verified == total_solves,
        "walk_ols_slope": walk_slope,
        "full_ols_slope": full_slope,
        "k24_walk_c6": rows[0]["walk_c6"],
        "k24_full_c6": rows[0]["full_c6"],
        "k32_walk_c6": rows[2]["walk_c6"],
        "k32_full_c6": rows[2]["full_c6"],
        "k36_walk_c6": rows[3]["walk_c6"],
        "k36_full_c6": rows[3]["full_c6"],
        "k24_precomp_share": rows[0]["precomp_share"],
        "k36_precomp_share": rows[3]["precomp_share"],
        "precomp_share_monotone_decreasing": precomp_monotone_dec,
        "elapsed_s": elapsed,
    }
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
