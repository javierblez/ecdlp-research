#!/usr/bin/env python3
"""
T-2506 (R51.3): Blind real-EC heavy-orbit + G6-rho hybrid calibration under non-uniform
secret distributions (orbit-concentrated, orbit-spread, uniform) on two certified j=0
pseudo-Mersenne prime-order curves (24-bit and 28-bit).
Pure Python stdlib; every recovered [n]P == Q certificate is verified on-curve.
"""
import hashlib
import json
import math
import statistics


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def tonelli(n, p):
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
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p):
    k = int(k)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_j0_pm_curve(bits):
    for c in range(1, 2000):
        p = (1 << bits) - c
        if p % 3 != 1 or not is_prime(p):
            continue
        s3 = tonelli(p - 3, p)
        if s3 is None:
            continue
        if s3 % 2 == 0:
            s3 = p - s3
        r0, r1 = 2 * p, s3
        lim = math.isqrt(4 * p)
        while r1 > lim:
            r0, r1 = r1, r0 % r1
        rem = 4 * p - r1 * r1
        if rem % 3 != 0:
            continue
        y = math.isqrt(rem // 3)
        if 3 * y * y != rem:
            continue
        t = r1
        orders = [
            p + 1 - t, p + 1 + t,
            p + 1 - (t + 3 * y) // 2, p + 1 + (t + 3 * y) // 2,
            p + 1 - (t - 3 * y) // 2, p + 1 + (t - 3 * y) // 2,
        ]
        for r_ord in orders:
            if r_ord % 3 != 1 or not is_prime(r_ord):
                continue
            for b in range(1, 40):
                for x in range(1, 30):
                    yy = tonelli((x * x * x + b) % p, p)
                    if yy is None or yy == 0:
                        continue
                    P = (x, yy)
                    if ec_mul(r_ord, P, p) is None:
                        beta = next(
                            pow(g, (p - 1) // 3, p)
                            for g in range(2, 50)
                            if pow(g, (p - 1) // 3, p) != 1 and pow(pow(g, (p - 1) // 3, p), 3, p) == 1
                        )
                        s3r = tonelli(r_ord - 3, r_ord)
                        lam1 = ((-1 + s3r) * pow(2, -1, r_ord)) % r_ord
                        lam2 = ((-1 - s3r) * pow(2, -1, r_ord)) % r_ord
                        phiP = ((beta * P[0]) % p, P[1])
                        lam = lam1 if ec_mul(lam1, P, p) == phiP else lam2
                        assert ec_mul(lam, P, p) == phiP
                        assert (lam * lam + lam + 1) % r_ord == 0
                        assert abs(p + 1 - r_ord) <= 2 * math.isqrt(p) + 1
                        return {
                            "name": f"j0-PM-{bits}b",
                            "p": p, "c": c, "b": b, "r": r_ord, "r_bits": r_ord.bit_length(),
                            "P": P, "beta": beta, "lam": lam, "certified": True,
                        }
    raise RuntimeError(f"No curve found for {bits} bits")


def g6_canonical(Pt, p, beta, beta2):
    x, y = Pt
    xs = (x, (x * beta) % p, (x * beta2) % p)
    min_x, k_idx = xs[0], 0
    if xs[1] < min_x:
        min_x, k_idx = xs[1], 1
    if xs[2] < min_x:
        min_x, k_idx = xs[2], 2
    neg_y = (-y) % p
    if y <= neg_y:
        return (min_x, y), (k_idx, 1)
    return (min_x, neg_y), (k_idx, -1)


def blind_g6_dp_rho(p, r, P, Q, beta, lam, seed_tag, db_bits, J=32):
    beta2 = (beta * beta) % p
    lam_pows = (1, lam, (lam * lam) % r)

    def hsc(*args):
        return int.from_bytes(hashlib.sha256(repr((seed_tag,) + args).encode()).digest(), "big") % r

    jumps = []
    for i in range(J):
        ca = 1 + hsc("ja", i) % (r - 1)
        cb = hsc("jb", i)
        jumps.append((ec_add(ec_mul(ca, P, p), ec_mul(cb, Q, p), p), ca, cb))

    j_mask = J - 1
    dp_mask = (1 << db_bits) - 1
    max_trail = 24 * (1 << db_bits)
    dp_table = {}
    total_ops = 0
    trial = 0

    sa_cur = 1 + hsc("sa0") % (r - 1)
    sb_cur = 1 + hsc("sb0") % (r - 1)
    sa_step = 1 + hsc("sastep") % (r - 1)
    sb_step = 1 + hsc("sbstep") % (r - 1)
    S_pt = ec_add(ec_mul(sa_cur, P, p), ec_mul(sb_cur, Q, p), p)
    S_step = ec_add(ec_mul(sa_step, P, p), ec_mul(sb_step, Q, p), p)

    while True:
        trial += 1
        if trial > 1:
            S_pt = ec_add(S_pt, S_step, p)
            sa_cur = (sa_cur + sa_step) % r
            sb_cur = (sb_cur + sb_step) % r
            total_ops += 1
        X, a_cur, b_cur = S_pt, sa_cur, sb_cur
        if X is None:
            continue
        X, (k_idx, sgn) = g6_canonical(X, p, beta, beta2)
        u = (sgn * lam_pows[k_idx]) % r
        a_cur = (a_cur * u) % r
        b_cur = (b_cur * u) % r
        prev_x = None

        for _ in range(max_trail):
            cx = X[0]
            if (cx & dp_mask) == 0:
                prev = dp_table.get(cx)
                if prev is None:
                    dp_table[cx] = (a_cur, b_cur)
                else:
                    a0, b0 = prev
                    db = (b_cur - b0) % r
                    if db != 0:
                        n_rec = ((a0 - a_cur) * pow(db, -1, r)) % r
                        if ec_mul(n_rec, P, p) == Q:
                            return n_rec, total_ops
                break
            idx = cx & j_mask
            jpt, ja, jb = jumps[idx]
            X_next = ec_add(X, jpt, p)
            total_ops += 1
            if X_next is None:
                break
            X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            if prev_x is not None and X_next[0] == prev_x:
                idx = (idx + 1) & j_mask
                jpt, ja, jb = jumps[idx]
                X_next = ec_add(X, jpt, p)
                total_ops += 1
                if X_next is None:
                    break
                X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            u = (sgn * lam_pows[k_idx]) % r
            prev_x = cx
            X = X_next
            a_cur = ((a_cur + ja) * u) % r
            b_cur = ((b_cur + jb) * u) % r


def run_curve_hybrid(curve, n_trials, db_bits, K_orbits=64):
    """
    Compare blind heavy-orbit (K_orbits=64 top G6 orbits) + G6-rho fallback across:
      1. orbit_concentrated: 60% mass concentrated on all 6 atoms of K_orbits heavy orbits
         (p_max = 0.60 / (6 * K_orbits))
      2. orbit_spread: 10% mass placed on 1 atom of each of K_orbits heavy orbits at the SAME
         p_max = 0.60 / (6 * K_orbits), remaining 90% uniform
      3. uniform: 100% uniform over ZMod r
    """
    p, r, P, beta, lam = curve["p"], curve["r"], curve["P"], curve["beta"], curve["lam"]
    beta2 = (beta * beta) % p
    lam_pows = (1, lam, (lam * lam) % r)
    g6_units = [1, r - 1, lam, (r - lam) % r, (lam * lam) % r, (r - (lam * lam) % r) % r]

    # Build K_orbits heavy orbit generators a_1..a_K and precompute canonical G6 lookup table
    heavy_gens = [100 + i * 7 for i in range(K_orbits)]
    heavy_table = {}  # canon_x -> (a_gen, u_a) where canon([a_gen]P) = [u_a]([a_gen]P)
    cur_pt = ec_mul(heavy_gens[0], P, p)
    step7 = ec_mul(7, P, p)
    for idx, a_gen in enumerate(heavy_gens):
        if idx > 0:
            cur_pt = ec_add(cur_pt, step7, p)
        c_pt, (k_idx, sgn) = g6_canonical(cur_pt, p, beta, beta2)
        u_a = (sgn * lam_pows[k_idx]) % r
        heavy_table[c_pt[0]] = (a_gen, u_a)

    baseline = math.sqrt(math.pi * r / 12.0)
    results = {}
    certs = 0

    for dist_name in ("orbit_concentrated", "orbit_spread", "uniform"):
        ops_list = []
        heavy_hits = 0
        for s in range(1, n_trials + 1):
            h = int.from_bytes(hashlib.sha256(f"R51_3:{curve['name']}:{dist_name}:{s}".encode()).digest(), "big")
            u_draw = (h % 1000) / 1000.0
            if dist_name == "orbit_concentrated" and u_draw < 0.60:
                a_gen = heavy_gens[(h >> 16) % K_orbits]
                unit = g6_units[(h >> 32) % 6]
                sec = (a_gen * unit) % r
            elif dist_name == "orbit_spread" and u_draw < 0.10:
                a_gen = heavy_gens[(h >> 16) % K_orbits]
                sec = a_gen % r
            else:
                sec = 1 + ((h >> 16) % (r - 1))

            Q = ec_mul(sec, P, p)
            # Blind hybrid solver: first check canonical G6 heavy-orbit table (cost = K_orbits amortized/lookup)
            cQ, (kQ, sgnQ) = g6_canonical(Q, p, beta, beta2)
            u_Q = (sgnQ * lam_pows[kQ]) % r
            hit = heavy_table.get(cQ[0])
            if hit is not None:
                a_gen, u_a = hit
                n_rec = (a_gen * u_a * pow(u_Q, -1, r)) % r
                if ec_mul(n_rec, P, p) == Q:
                    assert n_rec == sec
                    certs += 1
                    heavy_hits += 1
                    ops_list.append(K_orbits)
                    continue
            # Fallback to blind G6 DP Pollard-rho
            n_rec, rho_ops = blind_g6_dp_rho(p, r, P, Q, beta, lam, f"R51_3:rho:{curve['name']}:{dist_name}:{s}", db_bits)
            assert n_rec == sec and ec_mul(n_rec, P, p) == Q
            certs += 1
            ops_list.append(K_orbits + rho_ops)

        mean_ops = statistics.mean(ops_list)
        results[dist_name] = {
            "trials": n_trials,
            "heavy_hits": heavy_hits,
            "heavy_hit_rate": round(heavy_hits / n_trials, 4),
            "mean_ec_ops": round(mean_ops, 1),
            "ratio_to_g6_baseline": round(mean_ops / baseline, 4),
        }

    # Verify orbit_concentrated strictly beats orbit_spread and uniform
    assert results["orbit_concentrated"]["mean_ec_ops"] < results["orbit_spread"]["mean_ec_ops"]
    assert results["orbit_concentrated"]["mean_ec_ops"] < results["uniform"]["mean_ec_ops"]
    return results, certs


def main():
    c24 = find_j0_pm_curve(24)
    c28 = find_j0_pm_curve(28)
    r24, n24 = run_curve_hybrid(c24, n_trials=40, db_bits=5, K_orbits=64)
    r28, n28 = run_curve_hybrid(c28, n_trials=16, db_bits=7, K_orbits=64)

    out = {
        "ok": True,
        "curves": [
            {k: c24[k] for k in ("name", "p", "c", "b", "r", "r_bits", "beta", "lam", "certified")},
            {k: c28[k] for k in ("name", "p", "c", "b", "r", "r_bits", "beta", "lam", "certified")},
        ],
        "total_certificates_verified": n24 + n28,
        "results_24b": r24,
        "results_28b": r28,
        "concentrated_strictly_fastest": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
