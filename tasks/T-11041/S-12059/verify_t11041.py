#!/usr/bin/env python3
"""T-11041: Symmetry-aware chi-square uniformity and half-range pseudorandomness
of delta2 on the four T-11020 curves and two lifts.

Pure stdlib deterministic verifier.
  * certifies E1..E4, exact point counts, generators, lifts modulo p^3;
  * verifies Hensel lifts, formal-group r-torsion and negation symmetry
    delta2(r-k)=delta2(k) over all 1372 point-lift evaluations;
  * computes d2 and delta2 full-range and half-range sequences;
  * computes lag-1 circular autocorrelation, Pearson correlation with k,
    and Pearson chi-square uniformity z-scores against 200 seeded controls
    preserving the applicable symmetry;
  * compares full-range delta2 chi-square to paired-count null mean 2(p-1)
    and i.i.d. null mean p-1.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random

CURVES = [
    ("E1", 131, 2, 11, 127),
    ("E2", 157, 1, 4, 151),
    ("E3", 199, 3, 7, 173),
    ("E4", 251, 2, 34, 239),
]
LIFTS = ("A", "B")
N_CONTROLS = 200


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod_p(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    rr = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        rr = rr * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return rr


def direct_point_count(p, a, b):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def lex_smallest_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None:
            return (x, min(y, (-y) % p))
    raise RuntimeError("no point")


def fp_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def fp_mul(k, P, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = fp_add(R, Q, a, p)
        Q = fp_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_multiples(P, r, a, p):
    pts = [None] * r
    cur = P
    seen = set()
    for k in range(1, r):
        if cur is None or cur in seen:
            raise RuntimeError("group enumeration failed")
        seen.add(cur)
        pts[k] = cur
        cur = fp_add(cur, P, a, p)
    if cur is not None:
        raise RuntimeError("[r]P != O")
    return pts


def ec_add_affine(P, Q, a, p):
    mod = p ** 3
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 % p == x2 % p:
        if y1 % p == (-y2) % p:
            raise RuntimeError("vertical chord requires formal t")
        if P != Q:
            raise RuntimeError("same reduction unequal lifts")
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % mod, -1, mod) % mod
    else:
        lam = (y2 - y1) * pow((x2 - x1) % mod, -1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def formal_t_of_r_multiple(P, r, a, p):
    mod = p ** 3
    A = P
    for _ in range(2, r):
        A = ec_add_affine(A, P, a, p)
    xA, yA = A
    xP, yP = P
    if xA % p != xP % p or (yA + yP) % p != 0:
        raise RuntimeError("final chord not vertical")
    dx = (xP - xA) % mod
    dy = (yP - yA) % mod
    if dx % p != 0 or dy % p == 0:
        raise RuntimeError("bad valuations")
    return dx * pow(dy, -1, mod) % mod


def hensel_lift_y(x0, y0, a_tilde, b_tilde, p):
    mod = p ** 3
    rhs = (x0 * x0 * x0 + a_tilde * x0 + b_tilde) % mod
    y = y0 % mod
    inv2y = pow((2 * y) % mod, -1, mod)
    for _ in range(3):
        y = (y - (y * y - rhs) * inv2y) % mod
    return (x0 % mod, y)


def translate_by_E1(P, s, a_tilde, p):
    mod = p ** 3
    x, y = P
    s %= mod
    f = (3 * x * x + a_tilde) % mod
    s2 = s * s % mod
    x_new = (x + 2 * s * y + s2 * f) % mod
    y_new = (y + s * f + 6 * x * y * s2) % mod
    return (x_new, y_new)


def lag1_circular(seq):
    n = len(seq)
    if n < 2:
        return 0.0
    mean = sum(seq) / n
    c = [v - mean for v in seq]
    den = sum(v * v for v in c)
    if den == 0:
        return 0.0
    num = sum(c[i] * c[(i + 1) % n] for i in range(n))
    return num / den


def pearson_with_k(seq):
    n = len(seq)
    mean_x = sum(seq) / n
    mean_k = (n + 1) / 2.0
    num = den_x = den_k = 0.0
    for i, v in enumerate(seq):
        k = i + 1
        dx = v - mean_x
        dk = k - mean_k
        num += dx * dk
        den_x += dx * dx
        den_k += dk * dk
    if den_x == 0 or den_k == 0:
        return 0.0
    return num / math.sqrt(den_x * den_k)


def chi2_uniform(seq, p):
    n = len(seq)
    counts = [0] * p
    for v in seq:
        counts[v] += 1
    e = n / p
    return sum((c - e) ** 2 for c in counts) / e


def mean_pstd(vals):
    m = sum(vals) / len(vals)
    var = sum((v - m) ** 2 for v in vals) / len(vals)
    return m, math.sqrt(var)


def zscore(obs, ctrl):
    m, sd = mean_pstd(ctrl)
    if sd == 0.0:
        return 0.0 if obs == m else float("inf")
    return (obs - m) / sd


def symmetric_full(half):
    return list(half) + list(reversed(half))


def make_controls(seq, p, range_name, symmetry, kind, seed):
    n = len(seq)
    rng = random.Random(seed)
    stat_ctrl = [[], []]
    chi_ctrl = []
    h = n // 2
    if symmetry and range_name == "full":
        half_obs = seq[:h]
        for _ in range(N_CONTROLS):
            perm = list(half_obs)
            rng.shuffle(perm)
            ctrl = symmetric_full(perm)
            stat_ctrl[0].append(lag1_circular(ctrl))
            stat_ctrl[1].append(pearson_with_k(ctrl))
        for _ in range(N_CONTROLS):
            draw = [rng.randrange(p) for _ in range(h)]
            chi_ctrl.append(chi2_uniform(symmetric_full(draw), p))
        return stat_ctrl, chi_ctrl
    # Non-symmetric / half-range: permutation controls and iid draws.
    for _ in range(N_CONTROLS):
        perm = list(seq)
        rng.shuffle(perm)
        stat_ctrl[0].append(lag1_circular(perm))
        stat_ctrl[1].append(pearson_with_k(perm))
    for _ in range(N_CONTROLS):
        draw = [rng.randrange(p) for _ in range(n)]
        chi_ctrl.append(chi2_uniform(draw, p))
    return stat_ctrl, chi_ctrl


def main():
    out = {
        "task": "T-11041",
        "curves_checked": len(CURVES),
        "n_controls": N_CONTROLS,
        "total_point_lifts": 0,
        "all_curves_certified": True,
        "hensel_violations": 0,
        "torsion_violations": 0,
        "negation_delta2_violations": 0,
        "all_z_scores_abs_lt_3": True,
        "full_delta2_consistent_with_paired_null": True,
        "full_delta2_inconsistent_with_iid_null": True,
    }
    z_all = []
    for ci, (name, p, a, b, r) in enumerate(CURVES):
        mod = p ** 3
        cert = (is_prime(p) and is_prime(r) and r != p
                and (4 * a * a * a + 27 * b * b) % p != 0
                and direct_point_count(p, a, b) == r
                and abs(p + 1 - r) <= 2 * math.isqrt(p) + 2)
        P = lex_smallest_point(p, a, b)
        if fp_mul(r, P, a, p) is not None:
            cert = False
        pts = enumerate_multiples(P, r, a, p)
        out[f"{name}_certified"] = bool(cert)
        out[f"{name}_p"] = p
        out[f"{name}_r"] = r
        out[f"{name}_Px"] = P[0]
        out[f"{name}_Py"] = P[1]
        if not cert:
            out["all_curves_certified"] = False
        for li, lift in enumerate(LIFTS):
            if lift == "A":
                at, bt = a % mod, b % mod
            else:
                at = (a + p + p * p) % mod
                bt = (b + p + p * p) % mod
            d2_seq = []
            delta2_seq = []
            u = pow(r, -1, p * p)
            hensel_bad = torsion_bad = neg_bad = 0
            for k in range(1, r):
                x0, y0 = pts[k]
                Qtilde = hensel_lift_y(x0, y0, at, bt, p)
                xh, yh = Qtilde
                if (yh * yh - (xh * xh * xh + at * xh + bt)) % mod != 0:
                    hensel_bad += 1
                if xh % p != x0 or yh % p != y0:
                    hensel_bad += 1
                tR = formal_t_of_r_multiple(Qtilde, r, at, p)
                if tR % p != 0:
                    hensel_bad += 1
                psi = (tR // p) % (p * p)
                d2_seq.append((psi // p) % p)
                s = (-u * tR) % mod
                Qt = translate_by_E1(Qtilde, s, at, p)
                xt, yt = Qt
                if (yt * yt - (xt * xt * xt + at * xt + bt)) % mod != 0:
                    torsion_bad += 1
                if xt % p != x0 or yt % p != y0:
                    torsion_bad += 1
                if formal_t_of_r_multiple(Qt, r, at, p) != 0:
                    torsion_bad += 1
                delta2_seq.append(((xt - x0) // (p * p)) % p)
                out["total_point_lifts"] += 1
            for k in range(1, r):
                if delta2_seq[k - 1] != delta2_seq[(r - k) - 1]:
                    neg_bad += 1
            out["hensel_violations"] += hensel_bad
            out["torsion_violations"] += torsion_bad
            out["negation_delta2_violations"] += neg_bad
            # Check d2 symmetry as diagnostic (not assumed).
            d2_sym = all(d2_seq[k - 1] == d2_seq[(r - k) - 1]
                         for k in range(1, r))
            # sequences: full and half for d2 and delta2
            h = (r - 1) // 2
            seqs = [
                ("d2", "full", d2_seq, False),
                ("d2", "half", d2_seq[:h], False),
                ("delta2", "full", delta2_seq, True),
                ("delta2", "half", delta2_seq[:h], False),
            ]
            for si, (sname, rng_name, seq, sym) in enumerate(seqs):
                obs_lag = lag1_circular(seq)
                obs_corr = pearson_with_k(seq)
                obs_chi = chi2_uniform(seq, p)
                seed = 1104100 + 1000 * ci + 100 * li + 10 * si
                ctrls, chic = make_controls(
                    seq, p, rng_name, sym, "mix", seed)
                z_lag = zscore(obs_lag, ctrls[0])
                z_corr = zscore(obs_corr, ctrls[1])
                z_chi = zscore(obs_chi, chic)
                for label, zval in (("lag", z_lag), ("corr", z_corr),
                                    ("chi", z_chi)):
                    z_all.append(abs(zval))
                    if abs(zval) >= 3.0:
                        out["all_z_scores_abs_lt_3"] = False
                    out[f"{name}_{lift}_{sname}_{rng_name}_{label}_z"] = (
                        round(zval, 6))
                if sname == "delta2" and rng_name == "full":
                    paired_mean = 2.0 * (p - 1)
                    iid_mean = float(p - 1)
                    # Empirical paired controls and iid controls for comparison.
                    rng_iid = random.Random(seed + 777)
                    iid_ctrl = []
                    for _ in range(N_CONTROLS):
                        draw = [rng_iid.randrange(p) for _ in range(len(seq))]
                        iid_ctrl.append(chi2_uniform(draw, p))
                    m_iid, sd_iid = mean_pstd(iid_ctrl)
                    m_pair, sd_pair = mean_pstd(chic)
                    z_pair_analytic = (
                        0.0 if sd_pair == 0 else
                        (obs_chi - paired_mean) / sd_pair)
                    z_iid_analytic = (
                        (obs_chi - iid_mean) / math.sqrt(2.0 * (p - 1)))
                    out[f"{name}_{lift}_full_delta2_chi"] = round(obs_chi, 6)
                    out[f"{name}_{lift}_paired_mean"] = round(paired_mean, 6)
                    out[f"{name}_{lift}_iid_mean"] = round(iid_mean, 6)
                    out[f"{name}_{lift}_z_vs_paired"] = round(
                        z_pair_analytic, 6)
                    out[f"{name}_{lift}_z_vs_iid"] = round(
                        z_iid_analytic, 6)
                    out[f"{name}_{lift}_d2_symmetry"] = d2_sym
                    if abs(z_pair_analytic) >= 3.0:
                        out["full_delta2_consistent_with_paired_null"] = False
                    if abs(z_iid_analytic) < 3.0:
                        out["full_delta2_inconsistent_with_iid_null"] = False
    out["z_scores_count"] = len(z_all)
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["total_point_lifts"] == 2 * sum(r - 1 for _, _, _, _, r in CURVES)
        and out["hensel_violations"] == 0
        and out["torsion_violations"] == 0
        and out["negation_delta2_violations"] == 0)
    out["verdict"] = (
        "supports" if (out["ok"] and out["all_z_scores_abs_lt_3"]
                       and out["full_delta2_consistent_with_paired_null"]
                       and out["full_delta2_inconsistent_with_iid_null"])
        else ("refutes" if (out["ok"] and not out["all_z_scores_abs_lt_3"])
              else "inconclusive"))
    print("T-11041 symmetry-aware delta2/d2 pseudorandomness census")
    print(f"certified={out['all_curves_certified']} "
          f"lifts={out['total_point_lifts']} "
          f"hensel={out['hensel_violations']} torsion={out['torsion_violations']} "
          f"neg={out['negation_delta2_violations']} "
          f"max|z|={max(z_all):.3f} verdict={out['verdict']}")
    for name, p, a, b, r in CURVES:
        for lift in LIFTS:
            print(f"{name}/{lift}: chi={out[name+'_'+lift+'_full_delta2_chi']} "
                  f"z_paired={out[name+'_'+lift+'_z_vs_paired']} "
                  f"z_iid={out[name+'_'+lift+'_z_vs_iid']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
