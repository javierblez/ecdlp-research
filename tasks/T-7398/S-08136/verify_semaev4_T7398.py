#!/usr/bin/env python3
# T-7398: homogeneous 4-summand Semaev relation census on small-x factor bases (F={x in [0,B)}),
# N4_corr=8*C(M,4)/p; 12 generic + 12 j=0 prime-order curves; stdlib only; prints ECDLP_RESULT_JSON last.
import json
import math
import random
import sys
import time
BITS = [16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18]
TARGET = 120.0
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True
def sqrt_mod(n, p):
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
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r
def eneg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)
def eadd(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)
def emul(k, P, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = eadd(R, Q, a, p)
        Q = eadd(Q, Q, a, p)
        k >>= 1
    return R
def oncurve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0
def ptx(x, a, b, p):
    rhs = (x * x % p * x + a * x + b) % p
    y = sqrt_mod(rhs, p)
    if y is None:
        return None
    return (x, y)
def bsgs_prime(P, a, p):
    s = math.isqrt(p)
    L = max(1, p + 1 - 2 * s - 2)
    U = p + 1 + 2 * s + 2
    W = U - L
    S = math.isqrt(W) + 1
    baby = {}
    cur = None
    for j in range(S):
        if cur not in baby:
            baby[cur] = j
        cur = eadd(cur, P, a, p)
    step = cur
    A = emul(L, P, a, p)
    for i in range(W // S + 2):
        j = baby.get(eneg(A, p))
        if j is not None:
            m = L + i * S + j
            if L <= m <= U and is_prime(m) and m != p and emul(m, P, a, p) is None:
                return m
        A = eadd(A, step, a, p)
    return None
def gen_generic(seed=50501):
    rng = random.Random(seed)
    out = []
    for tb in BITS:
        while True:
            p = rng.randrange(1 << (tb - 1), 1 << tb) | 1
            if not is_prime(p):
                continue
            a = rng.randrange(p)
            b = rng.randrange(p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            P = None
            for _ in range(400):
                P = ptx(rng.randrange(p), a, b, p)
                if P is not None and P[1] != 0:
                    break
            if P is None:
                continue
            r = bsgs_prime(P, a, p)
            if r is None:
                continue
            assert is_prime(r) and oncurve(P, a, b, p) and emul(r, P, a, p) is None and (r - (p + 1)) ** 2 <= 4 * p
            out.append({"bits": tb, "p": p, "a": a, "b": b, "r": r, "P": P})
            break
    return out
def gen_j0(seed=50502):
    rng = random.Random(seed)
    out = []
    for tb in BITS:
        while True:
            p = rng.randrange(1 << (tb - 1), 1 << tb) | 1
            if not is_prime(p) or p % 3 != 1:
                continue
            b = rng.randrange(1, p)
            P = None
            for _ in range(400):
                P = ptx(rng.randrange(p), 0, b, p)
                if P is not None and P[1] != 0:
                    break
            if P is None:
                continue
            r = bsgs_prime(P, 0, p)
            if r is None:
                continue
            assert is_prime(r) and oncurve(P, 0, b, p) and emul(r, P, 0, p) is None and (r - (p + 1)) ** 2 <= 4 * p
            out.append({"bits": tb, "p": p, "a": 0, "b": b, "r": r, "P": P})
            break
    return out
def choose_B4(p, a, b):
    """Choose B (F = {x in [0,B)}, one canonical point per +-x class) minimising
    |N4_corr - 120| where N4_corr = 8 * C(M,4) / p (ties: smaller B)."""
    pts = []
    best = None
    for B in range(1, 2000):
        x = B - 1
        P = ptx(x, a, b, p)
        if P is not None and P[1] != 0:
            pts.append(P)
        M = len(pts)
        if M >= 4:
            c4 = M * (M - 1) * (M - 2) * (M - 3) // 24
            N4 = 8.0 * c4 / p
            diff = abs(N4 - TARGET)
            if best is None or diff < best[0]:
                best = (diff, B, M, c4, N4, pts[:])
            if N4 > 135.0:
                break
    _, B, M, c4, N4, pts = best
    assert len(pts) == M and all(0 <= P[0] < B and oncurve(P, a, b, p) for P in pts)
    return {"B": B, "M": M, "C_M_4": c4, "N4_corr": N4, "pts": pts}
def mitm_pairs(pts, a, p, four_signs):
    """O(M^2) signed pair-sum table; returns dict key->list[(i,j)]."""
    M = len(pts)
    table = {}
    for i in range(M):
        Pi = pts[i]
        nPi = eneg(Pi, p)
        for j in range(i + 1, M):
            Pj = pts[j]
            nPj = eneg(Pj, p)
            if four_signs:
                sums = [eadd(Pi, Pj, a, p), eadd(Pi, nPj, a, p),
                        eadd(nPi, Pj, a, p), eadd(nPi, nPj, a, p)]
            else:
                sums = [eadd(Pi, Pj, a, p), eadd(Pi, nPj, a, p)]
            for S in sums:
                key = (S[0], S[1])
                table.setdefault(key, []).append((i, j))
    return table
def collect_quadruples(table, p, check_same=False):
    """Match disjoint pair sums equal (check_same) or opposite (always).
    Operating on the 2-sign table {Pi+Pj, Pi-Pj} with both equal-sum and
    opposite-sum lookups is the factor-2-style lookup; it must find every relation."""
    quads = set()
    matches = 0
    for key, entries in table.items():
        negkey = (key[0], (-key[1]) % p)   # inverse point: (x, -y)
        other = table.get(negkey)
        if other:
            for i, j in entries:
                for k, l in other:
                    if len({i, j, k, l}) != 4:
                        continue
                    matches += 1
                    quads.add(tuple(sorted((i, j, k, l))))
        if check_same and len(entries) > 1:
            for a in range(len(entries)):
                i, j = entries[a]
                for b in range(a + 1, len(entries)):
                    k, l = entries[b]
                    if len({i, j, k, l}) != 4:
                        continue
                    matches += 1
                    quads.add(tuple(sorted((i, j, k, l))))
    return quads, matches
def verify_quad(quad, pts, a, p):
    """Verify all 8 sign patterns up to global sign; return (valid_patterns, pair_cancel)."""
    P = [pts[t] for t in quad]
    valid = 0
    for s1 in (1, -1):
        A = P[0] if s1 == 1 else eneg(P[0], p)
        for s2 in (1, -1):
            Bp = P[1] if s2 == 1 else eneg(P[1], p)
            for s3 in (1, -1):
                Cp = P[2] if s3 == 1 else eneg(P[2], p)
                S = eadd(eadd(eadd(A, Bp, a, p), Cp, a, p), P[3], a, p)
                if S is None:
                    valid += 1
    return valid
def has_trivial_cancellation(quad, pts, p):
    """A proper repeated/opposite pair P_i = +-P_j would be trivial cancellation;
    excluded by distinct x-classes, checked explicitly."""
    xs = [pts[t][0] for t in quad]
    return len(set(xs)) != 4
def run_cell(family, ci, cv):
    p, a, b, r = cv["p"], cv["a"], cv["b"], cv["r"]
    assert is_prime(r) and emul(r, cv["P"], a, p) is None and (r - (p + 1)) ** 2 <= 4 * p
    info = choose_B4(p, a, b)
    pts, B, M, c4, N4 = info["pts"], info["B"], info["M"], info["C_M_4"], info["N4_corr"]
    table4 = mitm_pairs(pts, a, p, True)
    quads4, matches4 = collect_quadruples(table4, p)
    table2 = mitm_pairs(pts, a, p, False)
    quads2, matches2 = collect_quadruples(table2, p, check_same=True)
    factor2_missed = len(quads4 - quads2)
    assert factor2_missed == 0, (p, factor2_missed)
    assert quads4 == quads2
    failed_exact = 0
    trivial_cancel = 0
    pattern_hist = {}
    repeat_x = 0
    for quad in quads4:
        if has_trivial_cancellation(quad, pts, p):
            repeat_x += 1
            trivial_cancel += 1
            continue
        vp = verify_quad(quad, pts, a, p)
        if vp == 0:
            failed_exact += 1
        pattern_hist[vp] = pattern_hist.get(vp, 0) + 1
    obs = len(quads4)
    row = {
        "family": family, "curve_index": ci, "p_bits": cv["bits"], "p": p, "a": a, "b": b, "r": r,
        "B": B, "M": M, "C_M_4": c4, "N4_corr": round(N4, 6), "observed": obs,
        "ratio": round(obs / N4, 6), "z": round((obs - N4) / math.sqrt(N4), 6),
        "failed_exact": failed_exact, "trivial_inverse_cancellations": trivial_cancel,
        "repeated_x_class_relations": repeat_x, "factor2_missed": factor2_missed,
        "sign_pattern_histogram": {str(k): v for k, v in sorted(pattern_hist.items())},
        "pair_sum_table_entries": len(table4), "mitm_matches_full": matches4,
        "mitm_matches_factor2": matches2,
        "r_prime_certified": True, "rP_is_O": True, "r_in_hasse": True,
    }
    return row, {"obs": obs, "N4": N4, "failed": failed_exact,
                 "trivial": trivial_cancel, "factor2_missed": factor2_missed,
                 "vsign_ok": obs - failed_exact}
def pooled(rows, ids):
    obs = sum(rows[i]["observed"] for i in ids)
    n4 = sum(rows[i]["N4_corr"] for i in ids)
    ratio = obs / n4
    z = (obs - n4) / math.sqrt(n4)
    return {"observed": obs, "N4_corr_sum": round(n4, 6), "ratio": round(ratio, 6),
            "z": round(z, 6), "cells": len(ids),
            "failed_exact": sum(rows[i]["failed_exact"] for i in ids),
            "trivial_inverse_cancellations": sum(rows[i]["trivial_inverse_cancellations"] for i in ids),
            "factor2_missed": sum(rows[i]["factor2_missed"] for i in ids)}
def main():
    t0 = time.time()
    generic = gen_generic(50501)
    j0 = gen_j0(50502)
    rows = []
    g_ids = []
    j_ids = []
    for ci, cv in enumerate(generic):
        row, _ = run_cell("generic", ci, cv)
        rows.append(row)
        g_ids.append(len(rows) - 1)
    for ci, cv in enumerate(j0):
        row, _ = run_cell("j0", ci, cv)
        rows.append(row)
        j_ids.append(len(rows) - 1)
    pg = pooled(rows, g_ids)
    pj = pooled(rows, j_ids)
    failed_exact = pg["failed_exact"] + pj["failed_exact"]
    trivial_total = pg["trivial_inverse_cancellations"] + pj["trivial_inverse_cancellations"]
    factor2_missed_total = pg["factor2_missed"] + pj["factor2_missed"]
    all_checks = failed_exact == 0 and trivial_total == 0 and factor2_missed_total == 0
    ratios = [pg["ratio"], pj["ratio"]]
    zs = [pg["z"], pj["z"]]
    within = all(0.85 <= rr <= 1.15 for rr in ratios)
    refute = any(((rr < 0.75 or rr > 1.25) and abs(zz) > 3.0) for rr, zz in zip(ratios, zs))
    if within and all_checks:
        verdict = "supports"
    elif refute:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    elapsed = round(time.time() - t0, 3)
    out = {
        "ok": all_checks and len(generic) == 12 and len(j0) == 12,
        "task": "T-7398",
        "seed_generic": 50501, "seed_j0": 50502,
        "curves_generic": 12, "curves_j0": 12,
        "p_bits": BITS,
        "formula": "N4_corr = 8*C(M,4)/p; F={x in [0,B)}, one canonical point per +-x class",
        "pooled_generic": pg, "pooled_j0": pj,
        "pooled_observed_generic": pg["observed"], "pooled_N4_corr_generic": pg["N4_corr_sum"],
        "pooled_ratio_generic": pg["ratio"], "pooled_z_generic": pg["z"],
        "pooled_observed_j0": pj["observed"], "pooled_N4_corr_j0": pj["N4_corr_sum"],
        "pooled_ratio_j0": pj["ratio"], "pooled_z_j0": pj["z"],
        "failed_exact": failed_exact,
        "trivial_inverse_cancellations": trivial_total,
        "repeated_x_class_relations": sum(r["repeated_x_class_relations"] for r in rows),
        "factor2_missed": factor2_missed_total,
        "all_checks_pass": all_checks,
        "relations_verified": sum(r["observed"] for r in rows),
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
        "rows": rows,
    }
    print("generic curves: %d, j0 curves: %d, cells: %d, elapsed %.2f s" % (len(generic), len(j0), len(rows), elapsed))
    print("pooled generic: obs=%d N4_corr=%.3f ratio=%.4f z=%.2f" % (pg["observed"], pg["N4_corr_sum"], pg["ratio"], pg["z"]))
    print("pooled j0     : obs=%d N4_corr=%.3f ratio=%.4f z=%.2f" % (pj["observed"], pj["N4_corr_sum"], pj["ratio"], pj["z"]))
    print("failed_exact=%d trivial_inverse_cancellations=%d factor2_missed=%d relations_verified=%d verdict=%s" % (
        failed_exact, trivial_total, factor2_missed_total, out["relations_verified"], verdict))
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":"), sort_keys=True), flush=True)
    return 0
if __name__ == "__main__":
    sys.exit(main())
