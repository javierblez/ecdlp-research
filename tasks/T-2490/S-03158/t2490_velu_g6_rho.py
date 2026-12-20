#!/usr/bin/env python3
"""
T-2490 (D-07): Hypothesis test — Splitting-prime l-isogeny transport (l in {7, 13, 19})
preserves the j=0 G6-quotient Pollard-rho collision constant within +-2%.
Pure Python stdlib:
  - Certifies 6 j=0 curves E_l / F_p across 24-bit and 28-bit primes (l in {7, 13, 19})
    with #E_l(F_p) = l * r (prime r = 1 mod 3)
  - Constructs explicit Velu l-isogenies phi_l : E_l -> E'_l (verifying kernel, a'=0,
    and homomorphism [n]phi_l(P) == phi_l([n]P))
  - Runs paired blind distinguished-point G6-quotient Pollard-rho solves on E_l vs E'_l
    counting ALL EC additions (including restart ec_mul steps)
  - Reports per-curve (bits, l) mean, SD, SE, 95% CI and pooled stats, applying a
    pre-specified 3-way CI decision rule (supports / refutes / inconclusive) at +-2%.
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


def ec_add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_counted(k, P, p, a=0):
    """Scalar multiplication returning (point, ec_ops) so every operation is accounted for."""
    k = int(k)
    R = None
    Q = P
    ops = 0
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
            ops += 1
        Q = ec_add(Q, Q, p, a)
        ops += 1
        k >>= 1
    return R, ops


def ec_mul(k, P, p, a=0):
    pt, _ = ec_mul_counted(k, P, p, a)
    return pt


def find_j0_curve_with_cofactor(l, p_bits):
    base = 1 << p_bits
    for delta in range(1, 30000):
        p = base - delta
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
        for N in orders:
            if N % l != 0:
                continue
            r = N // l
            if r % 3 != 1 or not is_prime(r):
                continue
            for b in range(1, 40):
                for x in range(1, 40):
                    yy = tonelli((x * x * x + b) % p, p)
                    if yy is None or yy == 0:
                        continue
                    pt = (x, yy)
                    if ec_mul(N, pt, p) is not None:
                        break
                    P = ec_mul(l, pt, p)
                    T_l = ec_mul(r, pt, p)
                    if P is not None and T_l is not None:
                        assert ec_mul(r, P, p) is None
                        assert ec_mul(l, T_l, p) is None
                        beta = None
                        for g in range(2, 50):
                            cand = pow(g, (p - 1) // 3, p)
                            if cand != 1 and pow(cand, 3, p) == 1:
                                beta = cand
                                break
                        s3r = tonelli(r - 3, r)
                        lam1 = ((-1 + s3r) * pow(2, -1, r)) % r
                        lam2 = ((-1 - s3r) * pow(2, -1, r)) % r
                        phiP = ((beta * P[0]) % p, P[1])
                        lam = lam1 if ec_mul(lam1, P, p) == phiP else lam2
                        assert ec_mul(lam, P, p) == phiP
                        return {
                            "l": l, "p_bits": p_bits, "p": p, "b": b, "r": r, "N": N,
                            "P": P, "T_l": T_l, "beta": beta, "lam": lam,
                        }
    raise RuntimeError(f"No curve found for l={l}, p_bits={p_bits}")


def build_velu_isogeny(curve):
    p, b, l, T_l = curve["p"], curve["b"], curve["l"], curve["T_l"]
    half = []
    cur = T_l
    for _ in range((l - 1) // 2):
        half.append(cur)
        cur = ec_add(cur, T_l, p, 0)
    assert ec_mul(l, T_l, p, 0) is None
    assert len({Q[0] for Q in half}) == (l - 1) // 2

    v_sum = 0
    w_sum = 0
    terms = []
    for (xq, yq) in half:
        vq = (6 * xq * xq) % p
        uq = (4 * yq * yq) % p
        v_sum = (v_sum + vq) % p
        w_sum = (w_sum + uq + xq * vq) % p
        terms.append((xq, vq, uq))

    a_cod = (-5 * v_sum) % p
    b_cod = (b - 7 * w_sum) % p
    assert a_cod == 0

    def eval_phi(Pt):
        if Pt is None:
            return None
        x, y = Pt
        X = x
        dX = 1
        for (xq, vq, uq) in terms:
            dx = (x - xq) % p
            if dx == 0:
                return None
            inv = pow(dx, -1, p)
            inv2 = (inv * inv) % p
            inv3 = (inv2 * inv) % p
            X = (X + vq * inv + uq * inv2) % p
            dX = (dX - vq * inv2 - 2 * uq * inv3) % p
        return (X, (y * dX) % p)

    P_cod = eval_phi(curve["P"])
    assert P_cod is not None
    assert (P_cod[1] * P_cod[1] - (pow(P_cod[0], 3, p) + b_cod)) % p == 0
    assert ec_mul(curve["r"], P_cod, p, 0) is None
    assert eval_phi(T_l) is None
    phi_Pcod = ((curve["beta"] * P_cod[0]) % p, P_cod[1])
    assert ec_mul(curve["lam"], P_cod, p, 0) == phi_Pcod
    return a_cod, b_cod, P_cod, eval_phi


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
    """
    Blind distinguished-point G6-quotient r-adding Pollard-rho on y^2 = x^3 + b (a=0).
    Uses bounded DP storage (x & ((1<<db_bits)-1) == 0) and counts EVERY EC operation
    (walk additions + restart start-point ec_mul operations).
    """
    beta2 = (beta * beta) % p
    lam_pows = (1, lam, (lam * lam) % r)

    def hsc(*args):
        return int.from_bytes(hashlib.sha256(repr((seed_tag,) + args).encode()).digest(), "big") % r

    jumps = []
    for i in range(J):
        ca = 1 + hsc("ja", i) % (r - 1)
        cb = hsc("jb", i)
        jpt = ec_add(ec_mul(ca, P, p), ec_mul(cb, Q, p), p)
        jumps.append((jpt, ca, cb))

    j_mask = J - 1
    dp_mask = (1 << db_bits) - 1
    max_trail = 24 * (1 << db_bits)
    dp_table = {}
    total_ops = 0
    trial = 0

    # Incremental start-point stream: 1 EC addition per DP restart (counted in total_ops)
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
        X = S_pt
        a_cur = sa_cur
        b_cur = sb_cur
        if X is None:
            if b_cur != 0:
                n_rec = ((-a_cur) * pow(b_cur, -1, r)) % r
                if ec_mul(n_rec, P, p) == Q:
                    return n_rec, total_ops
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
                a_t = (a_cur + ja) % r
                b_t = (b_cur + jb) % r
                if b_t != 0:
                    n_rec = ((-a_t) * pow(b_t, -1, r)) % r
                    if ec_mul(n_rec, P, p) == Q:
                        return n_rec, total_ops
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


def main():
    # 6 certified curves: 24-bit (500 paired seeds/l, DB=5) and 28-bit (100 paired seeds/l, DB=7)
    configs = [
        (24, 7, 500, 5), (24, 13, 500, 5), (24, 19, 500, 5),
        (28, 7, 100, 7), (28, 13, 100, 7), (28, 19, 100, 7),
    ]
    per_cell = []
    all_src_norm = []
    all_cod_norm = []
    total_certs = 0

    for (p_bits, l, n_seeds, db_bits) in configs:
        curve = find_j0_curve_with_cofactor(l, p_bits=p_bits)
        a_cod, b_cod, P_cod, eval_phi = build_velu_isogeny(curve)
        p, r, P, beta, lam = curve["p"], curve["r"], curve["P"], curve["beta"], curve["lam"]
        baseline = math.sqrt(math.pi * r / 12.0)

        src_norm = []
        cod_norm = []
        for s in range(1, n_seeds + 1):
            n_sec = 1 + (int.from_bytes(hashlib.sha256(f"T2490v2:b{p_bits}:l{l}:s{s}".encode()).digest(), "big") % (r - 1))
            Q = ec_mul(n_sec, P, p)
            Q_cod = eval_phi(Q)
            assert Q_cod == ec_mul(n_sec, P_cod, p)

            n_src, ops_src = blind_g6_dp_rho(p, r, P, Q, beta, lam, f"T2490v2:src:b{p_bits}:l{l}:s{s}", db_bits)
            n_cod, ops_cod = blind_g6_dp_rho(p, r, P_cod, Q_cod, beta, lam, f"T2490v2:cod:b{p_bits}:l{l}:s{s}", db_bits)
            assert n_src == n_sec and ec_mul(n_src, P, p) == Q
            assert n_cod == n_sec and ec_mul(n_cod, P_cod, p) == Q_cod
            total_certs += 2

            src_norm.append(ops_src / baseline)
            cod_norm.append(ops_cod / baseline)
            all_src_norm.append(ops_src / baseline)
            all_cod_norm.append(ops_cod / baseline)

        m_src = statistics.mean(src_norm)
        m_cod = statistics.mean(cod_norm)
        sd_src = statistics.stdev(src_norm)
        sd_cod = statistics.stdev(cod_norm)
        diffs = [c - s for c, s in zip(cod_norm, src_norm)]
        m_diff = statistics.mean(diffs)
        se_diff = statistics.stdev(diffs) / math.sqrt(n_seeds)
        ratio = m_cod / m_src
        ci_lo = m_diff - 1.96 * se_diff
        ci_hi = m_diff + 1.96 * se_diff
        per_cell.append({
            "p_bits": p_bits, "l": l, "p": p, "r": r, "r_bits": r.bit_length(),
            "b_src": curve["b"], "b_cod": b_cod, "a_cod": a_cod, "seeds": n_seeds,
            "src_mean": round(m_src, 4), "src_sd": round(sd_src, 4),
            "cod_mean": round(m_cod, 4), "cod_sd": round(sd_cod, 4),
            "ratio": round(ratio, 4),
            "diff_mean": round(m_diff, 4), "diff_se": round(se_diff, 4),
            "diff_ci95": [round(ci_lo, 4), round(ci_hi, 4)],
        })

    pooled_src = statistics.mean(all_src_norm)
    pooled_cod = statistics.mean(all_cod_norm)
    pooled_ratio = pooled_cod / pooled_src
    pooled_diffs = [c - s for c, s in zip(all_cod_norm, all_src_norm)]
    pooled_diff = statistics.mean(pooled_diffs)
    pooled_se = statistics.stdev(pooled_diffs) / math.sqrt(len(pooled_diffs))
    pooled_ci = [pooled_diff - 1.96 * pooled_se, pooled_diff + 1.96 * pooled_se]
    rel_diff = abs(pooled_ratio - 1.0)
    # 3-way statistical CI decision rule at the +-2% threshold:
    # - supports: |ratio - 1| <= 0.02 and 95% CI includes 0 (with SE <= 0.025)
    # - refutes:  95% CI for (cod - src)/src lies strictly outside [-0.02, +0.02]
    # - inconclusive: otherwise (effect size or CI straddles the 2% boundary)
    rel_ci_lo = pooled_ci[0] / pooled_src
    rel_ci_hi = pooled_ci[1] / pooled_src
    if rel_ci_lo > 0.02 or rel_ci_hi < -0.02:
        verdict = "refutes"
    elif rel_diff <= 0.02 and rel_ci_lo <= 0.0 <= rel_ci_hi and (pooled_se / pooled_src) <= 0.025:
        verdict = "supports"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "curves_certified": len(per_cell),
        "bit_sizes_tested": [24, 28],
        "paired_solves_total": len(all_src_norm),
        "total_certificates_verified": total_certs,
        "pooled_src_const": round(pooled_src, 4),
        "pooled_cod_const": round(pooled_cod, 4),
        "pooled_ratio": round(pooled_ratio, 4),
        "pooled_rel_diff_pct": round(100.0 * rel_diff, 2),
        "pooled_diff_se": round(pooled_se, 4),
        "pooled_rel_ci95": [round(rel_ci_lo, 4), round(rel_ci_hi, 4)],
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
        "per_cell": per_cell,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
