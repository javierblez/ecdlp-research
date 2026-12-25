#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9378 (D-01):
Teske r-adding Pollard-rho walk overhead for k in {4, 8, 16, 32} branches
across 5 certified prime-order short-Weierstrass curves with p in [2^18, 2^20]
(40 independent trials per curve per k = 200 trials per k = 800 verified solves)."""

import json
import math
import random
import sys
import time

SEED = 9378
N_CURVES = 5
TRIALS_PER_CURVE = 40
K_BRANCHES = (4, 8, 16, 32)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    # Intentionally NO k %= r so [r]P = O and [n]P = Q are genuinely verified.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, a, p)
        acc = ec_add(acc, acc, a, p)
        k >>= 1
    return res


def shanks_mestre_order(a: int, b: int, p: int, rng: random.Random) -> int:
    bound = 2 * math.isqrt(p)
    lo = p + 1 - bound
    hi = p + 1 + bound
    span = hi - lo + 1
    m = math.isqrt(span) + 1
    cands = None
    for _ in range(30):
        P = None
        while P is None:
            x = rng.randrange(0, p)
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
        baby = {}
        cur = None
        for j in range(m):
            baby.setdefault(ec_neg(cur, p), []).append(j)
            cur = ec_add(cur, P, a, p)
        step = cur
        giant = ec_mul(lo, P, a, p)
        hits = set()
        steps = (span + m - 1) // m + 1
        for i in range(steps):
            if giant in baby:
                for j in baby[giant]:
                    N = lo + i * m + j
                    if lo <= N <= hi:
                        hits.add(N)
            giant = ec_add(giant, step, a, p)
        cands = hits if cands is None else (cands & hits)
        if len(cands) == 1:
            return next(iter(cands))
    raise RuntimeError(f"Order failed for p={p}, a={a}, b={b}")


def find_5_prime_order_curves(rng: random.Random):
    lo, hi = 1 << 18, 1 << 20
    step = (hi - lo) // (N_CURVES + 1)
    curves = []
    used_p = set()
    for idx in range(N_CURVES):
        p = (lo + (idx + 1) * step) | 1
        while True:
            if p not in used_p and is_prime(p):
                found = None
                for a in range(1, 20):
                    for b in range(1, 20):
                        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
                        if disc == 0:
                            continue
                        j = (1728 * 4 * pow(a, 3, p) * pow(disc, -1, p)) % p
                        if j in (0, 1728 % p):
                            continue
                        r = shanks_mestre_order(a, b, p, rng)
                        if is_prime(r) and r != p:
                            G = None
                            for x in range(1, 200):
                                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                                if y is not None and y != 0:
                                    G = (x, y)
                                    break
                            assert G is not None
                            assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                            assert ec_mul(r, G, a, p) is None
                            assert ec_mul(r - 1, G, a, p) == ec_neg(G, p)
                            found = {"p": p, "a": a, "b": b, "r": r, "G": G}
                            break
                    if found is not None:
                        break
                if found is not None:
                    used_p.add(p)
                    curves.append(found)
                    break
            p += 2
    return curves


def run_teske_trial(G, Q, r: int, a: int, p: int, k_br: int, rng: random.Random):
    """Run one deterministic Teske k-adding walk (steps R_j = [a_j]G + [b_j]Q,
    partition x mod k_br). Simultaneously measure:
      - T_coll: exact first-collision walk step count (mu + lam)
      - T_brent: O(1)-memory Brent cycle-detection total group ops on the SAME walk
    and verify both recover the exact discrete log n."""
    # Precompute k_br random steps R_j = [a_j]G + [b_j]Q
    steps_tab = []
    for _ in range(k_br):
        aj = rng.randrange(1, r)
        bj = rng.randrange(1, r)
        R = ec_add(ec_mul(aj, G, a, p), ec_mul(bj, Q, a, p), a, p)
        while R is None:
            aj = rng.randrange(1, r)
            bj = rng.randrange(1, r)
            R = ec_add(ec_mul(aj, G, a, p), ec_mul(bj, Q, a, p), a, p)
        steps_tab.append((R[0], R[1], aj, bj))

    t_coll_total = 0
    t_brent_total = 0

    for _attempt in range(32):
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        X0 = ec_add(ec_mul(a0, G, a, p), ec_mul(b0, Q, a, p), a, p)
        while X0 is None:
            a0 = rng.randrange(1, r)
            b0 = rng.randrange(1, r)
            X0 = ec_add(ec_mul(a0, G, a, p), ec_mul(b0, Q, a, p), a, p)

        # Single-pass walk: track BOTH exact first-collision (seen dict) AND Brent tortoise/hare!
        seen = {(X0[0], X0[1]): (a0, b0)}
        tx, ty, ta, tb = X0[0], X0[1], a0, b0
        hx, hy, ha, hb = tx, ty, ta, tb
        power = 1
        lam_len = 0
        ops = 0
        first_coll_ops = None
        n_first = None
        hit_degenerate = False

        while True:
            if power == lam_len:
                tx, ty, ta, tb = hx, hy, ha, hb
                power <<= 1
                lam_len = 0

            rx, ry, aj, bj = steps_tab[hx % k_br]
            ops += 1
            if hx == rx:
                if (hy + ry) % p == 0:
                    hit_degenerate = True
                    break
                s = ((3 * hx * hx + a) * pow((2 * hy) % p, -1, p)) % p
            else:
                s = ((ry - hy) * pow((rx - hx) % p, -1, p)) % p
            nx = (s * s - hx - rx) % p
            ny = (s * (hx - nx) - hy) % p
            hx, hy = nx, ny
            ha = (ha + aj) % r
            hb = (hb + bj) % r
            lam_len += 1

            # Record exact first collision (mu + lam) once
            if first_coll_ops is None:
                key = (hx, hy)
                prev = seen.get(key)
                if prev is not None:
                    pa, pb = prev
                    db = (pb - hb) % r
                    if db == 0:
                        hit_degenerate = True
                        break
                    first_coll_ops = ops
                    n_first = ((ha - pa) * pow(db, -1, r)) % r
                else:
                    seen[key] = (ha, hb)

            # Check Brent O(1)-memory cycle detection
            if hx == tx and hy == ty:
                db = (tb - hb) % r
                if db == 0:
                    hit_degenerate = True
                    break
                n_brent = ((ha - ta) * pow(db, -1, r)) % r
                if n_first is not None and n_brent == n_first:
                    return n_brent, t_coll_total + first_coll_ops, t_brent_total + ops
                hit_degenerate = True
                break

        if hit_degenerate:
            t_coll_total += first_coll_ops if first_coll_ops is not None else ops
            t_brent_total += ops

    raise RuntimeError(f"Teske k={k_br} exceeded restart budget")


def mean_and_se(vals):
    n = len(vals)
    m = sum(vals) / n
    var = sum((v - m) ** 2 for v in vals) / (n - 1)
    return m, math.sqrt(var / n)


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = find_5_prime_order_curves(rng)
    violations = 0

    norm_coll = {k: [] for k in K_BRANCHES}
    norm_brent = {k: [] for k in K_BRANCHES}

    for cv in curves:
        p, a, b, r, G = cv["p"], cv["a"], cv["b"], cv["r"], cv["G"]
        birthday = math.sqrt(math.pi * r / 2.0)

        for k_br in K_BRANCHES:
            for _ in range(TRIALS_PER_CURVE):
                n = rng.randrange(1, r)
                Q = ec_mul(n, G, a, p)
                n_rec, t_coll, t_brent = run_teske_trial(G, Q, r, a, p, k_br, rng)
                if n_rec != n or ec_mul(n_rec, G, a, p) != Q:
                    violations += 1
                norm_coll[k_br].append(t_coll / birthday)
                norm_brent[k_br].append(t_brent / birthday)

    summary_k = {}
    for k_br in K_BRANCHES:
        mc, sec = mean_and_se(norm_coll[k_br])
        mb, seb = mean_and_se(norm_brent[k_br])
        theo = 1.0 / math.sqrt(1.0 - 1.0 / k_br)
        rel_err = abs(mc - theo) / theo
        summary_k[k_br] = {
            "mean_coll": mc,
            "se_coll": sec,
            "mean_brent": mb,
            "se_brent": seb,
            "theo": theo,
            "rel_err": rel_err,
        }
        print(
            f"[k={k_br:2d}] T_coll/B={mc:.4f}+-{sec:.4f} (theo={theo:.4f}, err={100*rel_err:.2f}%) "
            f"| T_brent/B={mb:.4f}+-{seb:.4f}",
            file=sys.stderr,
        )

    m4 = summary_k[4]["mean_coll"]
    m8 = summary_k[8]["mean_coll"]
    m16 = summary_k[16]["mean_coll"]
    m32 = summary_k[32]["mean_coll"]

    monotone = (m4 > m8 > m16 > m32)
    within_5pct_ge16 = (summary_k[16]["rel_err"] <= 0.05) and (summary_k[32]["rel_err"] <= 0.05)
    above_one = min(m4, m8, m16, m32) > 1.0
    supports = monotone and within_5pct_ge16 and above_one

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9378_teske_overhead.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "trials_per_curve_per_k": TRIALS_PER_CURVE,
        "trials_per_k": N_CURVES * TRIALS_PER_CURVE,
        "total_solves_verified": N_CURVES * TRIALS_PER_CURVE * len(K_BRANCHES),
        "mean_coll_ratio_k4": round(m4, 4),
        "se_coll_ratio_k4": round(summary_k[4]["se_coll"], 4),
        "theo_k4": round(summary_k[4]["theo"], 4),
        "mean_coll_ratio_k8": round(m8, 4),
        "se_coll_ratio_k8": round(summary_k[8]["se_coll"], 4),
        "theo_k8": round(summary_k[8]["theo"], 4),
        "mean_coll_ratio_k16": round(m16, 4),
        "se_coll_ratio_k16": round(summary_k[16]["se_coll"], 4),
        "theo_k16": round(summary_k[16]["theo"], 4),
        "rel_err_k16": round(summary_k[16]["rel_err"], 4),
        "mean_coll_ratio_k32": round(m32, 4),
        "se_coll_ratio_k32": round(summary_k[32]["se_coll"], 4),
        "theo_k32": round(summary_k[32]["theo"], 4),
        "rel_err_k32": round(summary_k[32]["rel_err"], 4),
        "mean_brent_ratio_k4": round(summary_k[4]["mean_brent"], 4),
        "mean_brent_ratio_k8": round(summary_k[8]["mean_brent"], 4),
        "mean_brent_ratio_k16": round(summary_k[16]["mean_brent"], 4),
        "mean_brent_ratio_k32": round(summary_k[32]["mean_brent"], 4),
        "monotone_decreasing": monotone,
        "within_5pct_for_k_ge_16": within_5pct_ge16,
        "strictly_above_1": above_one,
        "hypothesis_supported": supports,
        "verdict": "supports" if supports else "refutes",
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
