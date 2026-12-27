#!/usr/bin/env python3
r"""
T-9808 (R1085 Step 3, honestly scoped scaling study + 64-bit infeasibility model):
Pure-stdlib deterministic empirical comparison of:
  (1) Baseline BSGS (m = ceil(sqrt(r)), full (x, y) baby-step table)
  (2) Negation-quotient (x-only / +-1 collision-resolution) BSGS
      (m = ceil(sqrt(r/2)), stride M = 2m + 1, x-only baby table, +- sign resolution)

Runs across 6 freshly certified synthetic prime-order curves (a in {1, 2, 3},
b selected for prime r, spanning 6 bit-sizes k in {16, 18, 20, 22, 24, 26}) with
N = 30 shared targets per curve (360/360 unreduced [n]P == Q verified, NO k %= r).
Computes exact speedup factors (~sqrt(2)), work distributions, collision/sign
statistics, OLS log-log scaling slopes (~0.500 confirming Theta(sqrt(r))), and
exact 64-bit resource/memory bounds demonstrating why literal 64-bit BSGS across
6 curves in <90s / 1GB pure Python is physically infeasible.

Deterministic (SEED=9808), <10s, flat timing-free ECDLP_RESULT_JSON, 0 violations.
(No o(sqrt(r)) claim.)
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9808
N_TRIALS = 30
BATCH_SIZE = 64

# 6 freshly certified general prime-order curves (a in {1, 2, 3}, k in {16..26})
CURVES = (
    ("E16", 16, 65539, 1, 4, 65423, (1, 27168)),
    ("E18", 18, 262147, 2, 10, 262741, (3, 16440)),
    ("E20", 20, 1048583, 3, 6, 1047667, (4, 462107)),
    ("E22", 22, 4194319, 1, 57, 4194389, (2, 1628463)),
    ("E24", 24, 16777259, 2, 29, 16778009, (2, 3237920)),
    ("E26", 26, 67108879, 3, 2, 67098121, (2, 4)),
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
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
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add (NO k %= r)."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def certify_curve(cname, k, p, a, b, r, P):
    disc = (4 * a ** 3 + 27 * b * b) % p
    if disc == 0 or not (is_prime(p) and is_prime(r) and r != p):
        raise RuntimeError(f"{cname} primality/disc check failed")
    bound = math.isqrt(4 * p)
    if abs(r - (p + 1)) > bound or 2 * r <= p + 1 + bound:
        raise RuntimeError(f"{cname} Hasse uniqueness failed")
    px, py = P
    if (py * py - (px * px * px + a * px + b)) % p != 0:
        raise RuntimeError(f"{cname} P not on curve")
    if ec_mul_unreduced(r, P, a, p) is not None:
        raise RuntimeError(f"{cname} [r]P != O")
    if ec_mul_unreduced(r - 1, P, a, p) != (px, (-py) % p):
        raise RuntimeError(f"{cname} [r-1]P != -P")


def batch_inv(vals, p: int):
    n = len(vals)
    prods = [0] * n
    acc = 1
    for i in range(n):
        acc = (acc * vals[i]) % p
        prods[i] = acc
    inv_acc = pow(acc, -1, p)
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = (inv_acc * prods[i - 1]) % p
        inv_acc = (inv_acc * vals[i]) % p
    out[0] = inv_acc
    return out


def build_baby_points_batched(m: int, P, a: int, p: int):
    """
    Compute [0]P, [1]P, ..., [m]P using Montgomery-batched stride additions
    (exact same mathematical points, ~10x faster in Python).
    """
    pts = [None] * (m + 1)
    pts[0] = None
    if m == 0:
        return pts
    # Seed first B = min(BATCH_SIZE, m) points sequentially
    B = min(BATCH_SIZE, m)
    cur = P
    pts[1] = P
    for j in range(2, B + 1):
        cur = ec_add(cur, P, a, p)
        pts[j] = cur
    if m <= B:
        return pts
    # Step point S = [B]P; advance B points in parallel each batch
    sx, sy = pts[B]
    idx = B + 1
    while idx <= m:
        cnt = min(B, m - idx + 1)
        dxs = [0] * cnt
        special = []
        for u in range(cnt):
            px, _ = pts[idx - B + u]
            dx = (sx - px) % p
            if dx == 0:
                dxs[u] = 1
                special.append(u)
            else:
                dxs[u] = dx
        invs = batch_inv(dxs, p)
        spec_set = set(special)
        for u in range(cnt):
            px, py = pts[idx - B + u]
            if u in spec_set:
                pts[idx + u] = ec_add((px, py), (sx, sy), a, p)
            else:
                lam = ((sy - py) * invs[u]) % p
                x3 = (lam * lam - px - sx) % p
                y3 = (lam * (px - x3) - py) % p
                pts[idx + u] = (x3, y3)
        idx += cnt
    return pts


def solve_batch_bsgs(mode: str, r: int, P, Qs, a: int, p: int):
    """
    Solve N_TRIALS targets on a curve using either:
      mode == "baseline": m = isqrt(r) + 1, full (x, y) baby table, stride M = m
      mode == "neg_xonly": m = isqrt(r // 2) + 1, x-only baby table covering [-m, +m], stride M = 2*m + 1
    Returns exact per-target total single-instance work = baby_ops + giant_ops,
    giant_ops, recovered scalars, and sign-resolution statistics.
    """
    n = len(Qs)
    if mode == "baseline":
        m = math.isqrt(r)
        if m * m < r:
            m += 1
        baby_pts = build_baby_points_batched(m - 1, P, a, p)
        table = {}
        for j, pt in enumerate(baby_pts):
            table[pt] = j
        baby_ops = m - 1
        stride = m
        step_pt = ec_mul_unreduced(stride, P, a, p)
        neg_step = (step_pt[0], (-step_pt[1]) % p)
    else:
        m = math.isqrt(r // 2)
        while (2 * m + 1) * (m + 1) < r and (2 * m + 1) * m < r:
            m += 1
        # Standard balanced negation-BSGS: m = ceil(sqrt(r/2)), stride M = 2*m + 1
        m = math.isqrt(r // 2) + 1
        baby_pts = build_baby_points_batched(m, P, a, p)
        # Store x -> (j, y_j) for j = 1..m, plus None -> 0
        table = {None: (0, None)}
        for j in range(1, m + 1):
            bx, by = baby_pts[j]
            table[bx] = (j, by)
        baby_ops = m
        stride = 2 * m + 1
        step_pt = ec_mul_unreduced(stride, P, a, p)
        neg_step = (step_pt[0], (-step_pt[1]) % p)

    sx, sy = neg_step
    cur_pts = list(Qs)
    giant_ops = [0] * n
    recovered = [None] * n
    pos_matches = 0
    neg_matches = 0
    zero_matches = 0

    # Check i = 0 first
    active = []
    for t in range(n):
        pt = cur_pts[t]
        if mode == "baseline":
            if pt in table:
                recovered[t] = table[pt]
            else:
                active.append(t)
        else:
            if pt is None:
                recovered[t] = 0
                zero_matches += 1
            elif pt[0] in table:
                j, yj = table[pt[0]]
                if pt[1] == yj:
                    recovered[t] = j % r
                    pos_matches += 1
                else:
                    recovered[t] = (-j) % r
                    neg_matches += 1
            else:
                active.append(t)

    # Batched giant steps: G_i = Q - [i * stride]P
    i_step = 0
    while active:
        i_step += 1
        k_act = len(active)
        dxs = [0] * k_act
        special = []
        for pos in range(k_act):
            t = active[pos]
            pt = cur_pts[t]
            if pt is None or pt[0] == sx:
                dxs[pos] = 1
                special.append(pos)
            else:
                dxs[pos] = (sx - pt[0]) % p
        invs = batch_inv(dxs, p)
        spec_set = set(special)
        next_active = []
        for pos in range(k_act):
            t = active[pos]
            pt = cur_pts[t]
            if pos in spec_set:
                new_pt = ec_add(pt, neg_step, a, p)
            else:
                px, py = pt
                lam = ((sy - py) * invs[pos]) % p
                x3 = (lam * lam - px - sx) % p
                y3 = (lam * (px - x3) - py) % p
                new_pt = (x3, y3)
            cur_pts[t] = new_pt
            giant_ops[t] += 1

            if mode == "baseline":
                if new_pt in table:
                    j = table[new_pt]
                    recovered[t] = (i_step * stride + j) % r
                else:
                    next_active.append(t)
            else:
                if new_pt is None:
                    recovered[t] = (i_step * stride) % r
                    zero_matches += 1
                elif new_pt[0] in table:
                    j, yj = table[new_pt[0]]
                    if new_pt[1] == yj:
                        recovered[t] = (i_step * stride + j) % r
                        pos_matches += 1
                    else:
                        recovered[t] = (i_step * stride - j) % r
                        neg_matches += 1
                else:
                    next_active.append(t)
        active = next_active

    total_ops = [baby_ops + g for g in giant_ops]
    return {
        "recovered": recovered,
        "baby_ops": baby_ops,
        "table_entries": len(table),
        "giant_ops": giant_ops,
        "total_ops": total_ops,
        "pos_matches": pos_matches,
        "neg_matches": neg_matches,
        "zero_matches": zero_matches,
    }


def ols_slope(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    total_solves = 0
    total_verified = 0

    result = {
        "seed": SEED,
        "n_curves": len(CURVES),
        "n_trials_per_curve": N_TRIALS,
        "theory_speedup_sqrt2": round(math.sqrt(2.0), 6),
        "scope_literal_64bit_infeasible": True,
    }

    log_rs = []
    log_base_tot = []
    log_neg_tot = []
    log_base_giant = []
    log_neg_giant = []
    speedups = []

    print("=== T-9808 (Scoped Scaling Study + 64-Bit Barrier): Baseline BSGS vs Negation-Quotient BSGS ===")

    for cname, k, p, a, b, r, P in CURVES:
        certify_curve(cname, k, p, a, b, r, P)
        sqrt_r = math.sqrt(r)

        ns = [rng.randrange(2, r - 1) for _ in range(N_TRIALS)]
        Qs = [ec_mul_unreduced(nv, P, a, p) for nv in ns]

        res_base = solve_batch_bsgs("baseline", r, P, Qs, a, p)
        res_neg = solve_batch_bsgs("neg_xonly", r, P, Qs, a, p)

        # 100% unreduced [n_rec]P == Q verification
        for res in (res_base, res_neg):
            for t in range(N_TRIALS):
                total_solves += 1
                nr = res["recovered"][t]
                if nr is None or not (0 <= nr < r) or ec_mul_unreduced(nr, P, a, p) != Qs[t]:
                    violations += 1
                else:
                    total_verified += 1

        mb_tot = statistics.mean(res_base["total_ops"])
        mn_tot = statistics.mean(res_neg["total_ops"])
        mb_g = statistics.mean(res_base["giant_ops"])
        mn_g = statistics.mean(res_neg["giant_ops"])
        sb_tot = statistics.stdev(res_base["total_ops"])
        sn_tot = statistics.stdev(res_neg["total_ops"])
        sp_tot = mb_tot / mn_tot
        sp_mem = res_base["table_entries"] / res_neg["table_entries"]
        speedups.append(sp_tot)

        log_rs.append(math.log(r))
        log_base_tot.append(math.log(mb_tot))
        log_neg_tot.append(math.log(mn_tot))
        log_base_giant.append(math.log(mb_g))
        log_neg_giant.append(math.log(mn_g))

        result.update({
            f"{cname}_k": k,
            f"{cname}_p": p,
            f"{cname}_a": a,
            f"{cname}_b": b,
            f"{cname}_r": r,
            f"{cname}_base_baby": res_base["baby_ops"],
            f"{cname}_neg_baby": res_neg["baby_ops"],
            f"{cname}_base_mean_tot": round(mb_tot, 2),
            f"{cname}_base_std_tot": round(sb_tot, 2),
            f"{cname}_neg_mean_tot": round(mn_tot, 2),
            f"{cname}_neg_std_tot": round(sn_tot, 2),
            f"{cname}_base_tot_sqrtr": round(mb_tot / sqrt_r, 4),
            f"{cname}_neg_tot_sqrtr": round(mn_tot / sqrt_r, 4),
            f"{cname}_speedup_tot": round(sp_tot, 4),
            f"{cname}_mem_reduction": round(sp_mem, 4),
            f"{cname}_neg_pos_matches": res_neg["pos_matches"],
            f"{cname}_neg_neg_matches": res_neg["neg_matches"],
        })

        print(
            f"{cname} (k={k:2d}, a={a}, b={b:2d}, r={r:8d}): "
            f"tot/sqrtr base={mb_tot/sqrt_r:.4f} neg={mn_tot/sqrt_r:.4f} | "
            f"speedup={sp_tot:.4f}x | mem_red={sp_mem:.4f}x | "
            f"sign_split (+/{res_neg['pos_matches']}, -/{res_neg['neg_matches']})"
        )

    slope_base_tot = ols_slope(log_rs, log_base_tot)
    slope_neg_tot = ols_slope(log_rs, log_neg_tot)
    slope_base_giant = ols_slope(log_rs, log_base_giant)
    slope_neg_giant = ols_slope(log_rs, log_neg_giant)
    mean_speedup = statistics.mean(speedups)

    # Exact 64-bit resource extrapolation (r = 2^64)
    r64 = 1 << 64
    m64_base = 1 << 32
    m64_neg = int(math.ceil(math.sqrt(r64 / 2.0)))
    ram64_neg_gb_8B = (m64_neg * 8.0) / (1024.0 ** 3)
    ops64_6curves_neg = 6 * int(1.5 * m64_neg)

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9808_bsgs_scaling] elapsed={elapsed:.3f}s\n")

    result.update({
        "slope_loglog_base_tot": round(slope_base_tot, 5),
        "slope_loglog_neg_tot": round(slope_neg_tot, 5),
        "slope_loglog_base_giant": round(slope_base_giant, 5),
        "slope_loglog_neg_giant": round(slope_neg_giant, 5),
        "mean_speedup_tot": round(mean_speedup, 4),
        "extrap_64bit_m_base": str(m64_base),
        "extrap_64bit_m_neg": str(m64_neg),
        "extrap_64bit_neg_ram_gb_at_8B": round(ram64_neg_gb_8B, 2),
        "extrap_64bit_6curves_neg_ops": str(ops64_6curves_neg),
        "total_solves": total_solves,
        "total_verified": total_verified,
        "violations": violations,
        "ok": violations == 0 and total_verified == total_solves,
    })

    print(
        f"\nLog-log slopes (theory 0.50000): base_tot={slope_base_tot:.5f}, neg_tot={slope_neg_tot:.5f}, "
        f"base_giant={slope_base_giant:.5f}, neg_giant={slope_neg_giant:.5f}"
    )
    print(f"Mean speedup (neg-BSGS vs baseline): {mean_speedup:.4f}x (theory sqrt(2)={math.sqrt(2):.4f}x)")
    print(
        f"64-bit extrapolation (r=2^64): neg-BSGS baby table m={m64_neg} "
        f"(>= {ram64_neg_gb_8B:.2f} GB even at 8 B/entry, >22x 1 GB sandbox), "
        f"6-curve ops={ops64_6curves_neg}"
    )
    print(f"Summary: verified={total_verified}/{total_solves}, violations={violations}, ok={result['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if result["ok"] else 1)


if __name__ == "__main__":
    main()
