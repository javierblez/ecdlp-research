#!/usr/bin/env python3
# T-7384: corrected m=3 Semaev relation-density census: 12 generic curves (left/centered/right x-intervals)
# + 12 j=0 CM curves (left), B tuned to N_corr~120; stdlib only; prints ECDLP_RESULT_JSON on the last line.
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
    """Find a prime group order r in the Hasse interval with [r]P = O by BSGS."""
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
def gen_generic(seed=40401):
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
def gen_j0(seed=40402):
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
def interval_bounds(kind, B, p):
    if kind == "left":
        return 0, B
    if kind == "centered":
        lo = p // 2 - B // 2
        return lo, lo + B
    if kind == "right":
        return p - B, p
    raise ValueError(kind)
def choose_interval(p, a, b, kind):
    """Choose B so N_corr = C(M,2)*(2B/p)/3 is nearest TARGET (tie: smaller B)."""
    pts = {}
    best = None
    prev_lo = prev_hi = None
    for B in range(1, 4000):
        lo, hi = interval_bounds(kind, B, p)
        if prev_lo is None:
            new_xs = range(lo, hi)
        else:
            if hi == prev_hi + 1 and lo == prev_lo:
                new_xs = [hi - 1]
            elif lo == prev_lo - 1 and hi == prev_hi:
                new_xs = [lo]
            else:
                new_xs = range(lo, hi)
        for x in new_xs:
            if x in pts or not (0 <= x < p):
                continue
            P = ptx(x, a, b, p)
            if P is not None and P[1] != 0:
                pts[x] = P
        prev_lo, prev_hi = lo, hi
        M = len(pts)
        Ncorr = M * (M - 1) / 2.0 * (2.0 * B / p) / 3.0
        Nold = M * (M - 1) / 2.0 * (2.0 * M / p) / 3.0
        diff = abs(Ncorr - TARGET)
        if best is None or diff < best[0]:
            best = (diff, B, M, lo, hi, Ncorr, Nold, list(pts.values()))
        if Ncorr > 135.0:
            break
    _, B, M, lo, hi, Ncorr, Nold, points = best
    assert hi - lo == B and len(points) == M
    return {"B": B, "lo": lo, "hi": hi, "M": M, "N_corr": Ncorr, "N_old": Nold, "pts": points}
def find_relations(pts, lo, hi, a, p):
    M = len(pts)
    seen = set()
    pair_hits = 0
    for i in range(M):
        x1, y1 = pts[i]
        for j in range(i + 1, M):
            x2, y2 = pts[j]
            invdx = pow((x2 - x1) % p, -1, p)
            lp = (y2 - y1) * invdx % p
            xp = (lp * lp - x1 - x2) % p
            lm = (-y2 - y1) * invdx % p
            xm = (lm * lm - x1 - x2) % p
            if lo <= xp < hi:
                seen.add(tuple(sorted((x1, x2, xp))))
                pair_hits += 1
            if lo <= xm < hi:
                seen.add(tuple(sorted((x1, x2, xm))))
                pair_hits += 1
    return seen, pair_hits
def f3(x1, x2, x3, a, b, p):
    return ((x1 - x2) ** 2 * x3 * x3
            - 2 * (((x1 * x2 + a) * (x1 + x2)) + 2 * b) * x3
            + (x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p
def verify_triple(triple, xmap, a, b, p):
    x1, x2, x3 = triple
    P1, P2, P3 = xmap[x1], xmap[x2], xmap[x3]
    f3ok = (f3(x1, x2, x3, a, b, p) == 0)
    exact = False
    for s1, s2, s3 in ((1, 1, 1), (1, -1, 1), (-1, 1, 1), (-1, -1, 1)):
        A = P1 if s1 == 1 else eneg(P1, p)
        Bp = P2 if s2 == 1 else eneg(P2, p)
        Cp = P3 if s3 == 1 else eneg(P3, p)
        if eadd(eadd(A, Bp, a, p), Cp, a, p) is None:
            exact = True
            break
    return exact, f3ok
def run_cell(family, kind, ci, cv):
    p, a, b, r = cv["p"], cv["a"], cv["b"], cv["r"]
    assert is_prime(r) and emul(r, cv["P"], a, p) is None and (r - (p + 1)) ** 2 <= 4 * p
    info = choose_interval(p, a, b, kind)
    pts, B, M, lo, hi = info["pts"], info["B"], info["M"], info["lo"], info["hi"]
    assert all(lo <= P[0] < hi and oncurve(P, a, b, p) for P in pts)
    xmap = {P[0]: P for P in pts}
    assert len(xmap) == M
    seen, pair_hits = find_relations(pts, lo, hi, a, p)
    failed_exact = failed_f3 = 0
    for tr in seen:
        ex, f3ok = verify_triple(tr, xmap, a, b, p)
        if not ex:
            failed_exact += 1
        if not f3ok:
            failed_f3 += 1
    obs = len(seen)
    Ncorr, Nold = info["N_corr"], info["N_old"]
    row = {
        "family": family, "interval": kind, "curve_index": ci, "p_bits": cv["bits"], "p": p,
        "a": a, "b": b, "r": r, "B": B, "lo": lo, "hi": hi, "M": M,
        "N_corr": round(Ncorr, 6), "N_old_literal": round(Nold, 6), "observed": obs,
        "ratio_corr": round(obs / Ncorr, 6), "ratio_old_literal": round(obs / Nold, 6),
        "z_corr": round((obs - Ncorr) / math.sqrt(Ncorr), 6),
        "pair_hits": pair_hits, "verified_exact": obs - failed_exact,
        "failed_exact": failed_exact, "failed_f3": failed_f3,
        "r_prime_certified": True, "rP_is_O": True, "r_in_hasse": True,
    }
    return row, {"obs": obs, "Ncorr": Ncorr, "Nold": Nold, "failed_exact": failed_exact,
                 "failed_f3": failed_f3, "hits": pair_hits}
def pooled(group_rows, acc):
    obs = sum(acc[r]["obs"] for r in group_rows)
    ncorr = sum(acc[r]["Ncorr"] for r in group_rows)
    nold = sum(acc[r]["Nold"] for r in group_rows)
    ratio = obs / ncorr
    z = (obs - ncorr) / math.sqrt(ncorr)
    return {"observed": obs, "N_corr_sum": round(ncorr, 6), "ratio_corr": round(ratio, 6),
            "N_old_literal_sum": round(nold, 6), "ratio_old_literal": round(obs / nold, 6),
            "z_corr": round(z, 6), "cells": len(group_rows)}
def main():
    t0 = time.time()
    generic = gen_generic(40401)
    j0 = gen_j0(40402)
    rows = []
    acc = {}
    group_ids = {"generic": {"left": [], "centered": [], "right": []}, "j0": {"left": []}}
    for ci, cv in enumerate(generic):
        for kind in ("left", "centered", "right"):
            row, a = run_cell("generic", kind, ci, cv)
            rid = len(rows)
            rows.append(row)
            acc[rid] = a
            group_ids["generic"][kind].append(rid)
    for ci, cv in enumerate(j0):
        row, a = run_cell("j0", "left", ci, cv)
        rid = len(rows)
        rows.append(row)
        acc[rid] = a
        group_ids["j0"]["left"].append(rid)
    pooled_out = {}
    for fam, kinds in group_ids.items():
        for kind, ids in kinds.items():
            pooled_out[fam + "_" + kind] = pooled(ids, acc)
    failed_exact = sum(r["failed_exact"] for r in rows)
    failed_f3 = sum(r["failed_f3"] for r in rows)
    all_checks = failed_exact == 0 and failed_f3 == 0
    ratios = [pooled_out[k]["ratio_corr"] for k in ("generic_left", "generic_centered", "generic_right", "j0_left")]
    zs = [pooled_out[k]["z_corr"] for k in ("generic_left", "generic_centered", "generic_right", "j0_left")]
    within_support = all(0.85 <= rr <= 1.15 for rr in ratios)
    refute_trigger = any(((rr < 0.75 or rr > 1.25) and abs(zz) > 3.0) for rr, zz in zip(ratios, zs))
    if within_support and all_checks:
        verdict = "supports"
    elif refute_trigger:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    elapsed = round(time.time() - t0, 3)
    out = {
        "ok": all_checks and len(generic) == 12 and len(j0) == 12,
        "task": "T-7384",
        "seed_generic": 40401, "seed_j0": 40402,
        "curves_generic": 12, "curves_j0": 12,
        "p_bits": BITS,
        "ratio_formula": "N_corr=C(M,2)*(2B/p)/3; N_old_literal=C(M,2)*(2M/p)/3",
        "pooled": pooled_out,
        "pooled_observed_generic_left": pooled_out["generic_left"]["observed"],
        "pooled_N_corr_generic_left": pooled_out["generic_left"]["N_corr_sum"],
        "pooled_ratio_generic_left": pooled_out["generic_left"]["ratio_corr"],
        "pooled_observed_generic_centered": pooled_out["generic_centered"]["observed"],
        "pooled_N_corr_generic_centered": pooled_out["generic_centered"]["N_corr_sum"],
        "pooled_ratio_generic_centered": pooled_out["generic_centered"]["ratio_corr"],
        "pooled_observed_generic_right": pooled_out["generic_right"]["observed"],
        "pooled_N_corr_generic_right": pooled_out["generic_right"]["N_corr_sum"],
        "pooled_ratio_generic_right": pooled_out["generic_right"]["ratio_corr"],
        "pooled_observed_j0_left": pooled_out["j0_left"]["observed"],
        "pooled_N_corr_j0_left": pooled_out["j0_left"]["N_corr_sum"],
        "pooled_ratio_j0_left": pooled_out["j0_left"]["ratio_corr"],
        "pooled_z_generic_left": pooled_out["generic_left"]["z_corr"],
        "pooled_z_generic_centered": pooled_out["generic_centered"]["z_corr"],
        "pooled_z_generic_right": pooled_out["generic_right"]["z_corr"],
        "pooled_z_j0_left": pooled_out["j0_left"]["z_corr"],
        "pooled_old_ratio_generic_left": pooled_out["generic_left"]["ratio_old_literal"],
        "pooled_old_ratio_generic_centered": pooled_out["generic_centered"]["ratio_old_literal"],
        "pooled_old_ratio_generic_right": pooled_out["generic_right"]["ratio_old_literal"],
        "pooled_old_ratio_j0_left": pooled_out["j0_left"]["ratio_old_literal"],
        "failed_exact": failed_exact, "failed_f3": failed_f3,
        "relations_verified": sum(r["observed"] for r in rows),
        "all_checks_pass": all_checks,
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
        "rows": rows,
    }
    print("generic curves: %d, j0 curves: %d, cells: %d, elapsed %.2f s" % (len(generic), len(j0), len(rows), elapsed))
    for fam in ("generic_left", "generic_centered", "generic_right", "j0_left"):
        p_ = pooled_out[fam]
        print("%-18s obs=%d N_corr=%.3f ratio=%.4f z=%.2f old_ratio=%.4f" % (
            fam, p_["observed"], p_["N_corr_sum"], p_["ratio_corr"], p_["z_corr"], p_["ratio_old_literal"]))
    print("failed_exact=%d failed_f3=%d relations_verified=%d verdict=%s" % (
        failed_exact, failed_f3, out["relations_verified"], verdict))
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":"), sort_keys=True), flush=True)
    return 0
if __name__ == "__main__":
    sys.exit(main())
