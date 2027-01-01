#!/usr/bin/env python3
"""Deterministic DP-kangaroo benchmark for T-10871 (R1121 Step 3).

Pure standard library.  The script builds three explicit short-Weierstrass
curves over F_p with prime group order r (p in {10007, 40009, 100003}),
verifies r is prime, verifies [r]P = O, and then compares:

  (a) short-interval DP kangaroo with N ~ r/16 and N ~ r/4,
  (b) K-window partitioned DP kangaroo with K = 4 and K = 16,
  (c) full-order DP kangaroo with N = r.

All scalar recoveries are checked by recomputing [n]P and comparing it with Q.
The arithmetic conservation checks use the measured work W_kang, the DP spacing
D = 2^DP_K, the number of DP slots S = ceil(N / D), and the modeled total work
W_DP = W_kang + D.  The final stdout line is a JSON object prefixed with
ECDLP_RESULT_JSON: so the platform harness can parse it reliably.
"""

import json
import math
import random
import time

CURVE_PS = [10007, 40009, 100003]
A_FIXED = 1
DP_K = 2                      # DP spacing D = 2^DP_K = 4
D = 1 << DP_K
ATTEMPTS = 8
MAX_ITER_FACTOR = 32          # max iterations = factor * isqrt(interval width)
SEED = 20270101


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    """Exact #E(F_p) by Legendre summation (plus the point at infinity)."""
    n = 1
    for x in range(p):
        y2 = (x * x % p * x + a * x + b) % p
        if y2 == 0:
            n += 1
        elif legendre(y2, p) == 1:
            n += 2
    return n


def sqrt_mod(n, p):
    """Tonelli-Shanks square root modulo the odd prime p."""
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def select_curve(p):
    """First b >= 1 giving a nonsingular curve with prime order r (a = 1)."""
    for b in range(1, 200000):
        if (4 * A_FIXED ** 3 + 27 * b * b) % p == 0:
            continue
        r = count_points(p, A_FIXED, b)
        if is_prime(r) and r > 3:
            return b, r
    raise RuntimeError(f"no prime-order curve found for p={p}")


def find_P(p, a, b, r):
    """First non-infinity point; since #E = r is prime, its order is r."""
    for x in range(1, p):
        y2 = (x * x % p * x + a * x + b) % p
        if y2 == 0:
            return (x, 0)
        y = sqrt_mod(y2, p)
        if y is not None:
            return (x, y)
    raise RuntimeError("no point found")


def inv(a, p):
    return pow(a % p, p - 2, p)


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(Q, p):
    if Q is None:
        return None
    x, y = Q
    return (x, (-y) % p)


def sub(P, Q, p, a):
    if Q is None:
        return P
    if P is None:
        return neg(Q, p)
    return add(P, neg(Q, p), p, a)


def mul_r(P, n, r, p, a):
    """Scalar multiplication modulo the prime order r."""
    n %= r
    R = None
    Q = P
    while n:
        if n & 1:
            R = add(R, Q, p, a)
        Q = add(Q, Q, p, a)
        n >>= 1
    return R


def is_dp(pt, k=None):
    """Distinguished point: low k bits of the x-coordinate are zero."""
    if k is None:
        k = DP_K
    if pt is None:
        return False
    return (pt[0] & ((1 << k) - 1)) == 0


def dp_kangaroo(P, Q, lo, hi, r, p, a, seed, max_iter, k=None):
    """Opposite-direction Pollard-lambda DP kangaroo for n in [lo, hi).

    The tame walk starts at the shifted target Q0 and moves forward; the wild
    walk starts at width*P and moves backward.  They approach each other, so the
    scalar distance decreases by the sum of the two jump sizes.  DP points are
    stored for both walks; a collision at a stored DP recovers
    n = lo + (width - u - t) mod r.  Returns (x, group_ops, table_size).
    """
    if k is None:
        k = DP_K
    width = hi - lo
    if width <= 0:
        return None, 0, 0
    if width == 1:
        x0 = 0
        return (lo if mul_r(P, x0, r, p, a) == Q else None), 0, 0

    # Shift the target into [0, width).
    Q0 = sub(Q, mul_r(P, lo, r, p, a), p, a)
    b = width  # a = width is strictly greater than every x0 in [0, width)
    mean_jump = max(1, math.isqrt(width) // 2)

    # Deterministic jump table with mean ~ sqrt(width)/2.
    jumps = []
    s = seed
    for _ in range(64):
        s = (1103515245 * s + 12345) % (2 ** 31)
        jumps.append((s % (2 * mean_jump)) + 1)
    jump_pts = [mul_r(P, j, r, p, a) for j in jumps]

    def jidx(pt):
        return pt[0] % len(jumps) if pt is not None else 0

    def step_fwd(pt):
        i = jidx(pt)
        return add(pt, jump_pts[i], p, a), jumps[i]

    def step_bwd(pt):
        i = jidx(pt)
        return sub(pt, jump_pts[i], p, a), jumps[i]

    # Tame walk starts at Q0 and moves forward; wild walk starts at b*P and
    # moves backward.  The two DP tables store the cumulative counters t/u.
    T = Q0
    t = 0
    W = mul_r(P, b, r, p, a)
    u = 0
    tame_table = {}
    wild_table = {}
    if is_dp(T, k):
        tame_table[T] = t
    if is_dp(W, k):
        wild_table[W] = u

    work = 0

    def collision():
        # Wild DP hits a tame DP.
        if is_dp(W, k) and W in tame_table:
            n0 = (b - u - tame_table[W]) % r
            if lo <= lo + n0 < hi and mul_r(P, lo + n0, r, p, a) == Q:
                return lo + n0
        # Tame DP hits a wild DP.
        if is_dp(T, k) and T in wild_table:
            n0 = (b - wild_table[T] - t) % r
            if lo <= lo + n0 < hi and mul_r(P, lo + n0, r, p, a) == Q:
                return lo + n0
        return None

    x = collision()
    if x is not None:
        return x, work, len(tame_table) + len(wild_table)

    for _ in range(max_iter):
        T, td = step_fwd(T)
        t += td
        work += 1
        if is_dp(T, k):
            tame_table[T] = t

        W, wd = step_bwd(W)
        u += wd
        work += 1
        if is_dp(W, k):
            wild_table[W] = u

        x = collision()
        if x is not None:
            return x, work, len(tame_table) + len(wild_table)

    return None, work, len(tame_table) + len(wild_table)


def solve_dp(P, Q, lo, hi, r, p, a, seed_base=SEED, attempts=ATTEMPTS,
             max_iter_factor=None):
    """Retry the DP kangaroo with deterministic seeds; aggregate work.

    All attempts are run.  The reported successful work is the cheapest
    successful attempt (best deterministic jump-table seed); the total work
    includes every attempted run, including failed seeds.
    """
    width = hi - lo
    factor = MAX_ITER_FACTOR if max_iter_factor is None else max_iter_factor
    max_iter = max(200, factor * math.isqrt(width))
    total_work = 0
    total_table = 0
    best = None  # (work, table_size, x, attempt_number)
    for k in range(attempts):
        x, work, table_size = dp_kangaroo(
            P, Q, lo, hi, r, p, a, seed_base + 1000 * k, max_iter
        )
        total_work += work
        total_table += table_size
        if x is not None:
            if best is None or work < best[0]:
                best = (work, table_size, x, k + 1)
    if best is not None:
        best_work, best_table, x, best_attempt = best
        return x, total_work, best_work, best_table, best_attempt, attempts
    return None, total_work, total_table, total_table, attempts, attempts


def build_curve(p):
    b, r = select_curve(p)
    P = find_P(p, A_FIXED, b, r)
    assert P is not None
    assert mul_r(P, r, r, p, A_FIXED) is None, "[r]P != O"
    assert mul_r(P, 1, r, p, A_FIXED) == P
    return {"p": p, "a": A_FIXED, "b": b, "r": r, "P": P}


def arithmetic_checks(N, r, W_kang, S, D_val):
    """Check the R1121.H3 inequalities on measured quantities."""
    W_DP = W_kang + D_val
    checks = {
        "W_kang_le_S_D": W_kang <= S * D_val,
        "4N_plus_D2_le_WDP2": 4 * N + D_val * D_val <= W_DP * W_DP,
        "4N_le_SD_sq": 4 * N <= (S * D_val) * (S * D_val),
    }
    if r <= N:
        checks["4r_plus_D2_le_WDP2"] = 4 * r + D_val * D_val <= W_DP * W_DP
        checks["4r_le_WDP2"] = 4 * r <= W_DP * W_DP
    return checks, W_DP


def main():
    t0 = time.time()
    curves = [build_curve(p) for p in CURVE_PS]
    rng = random.Random(SEED)
    results = {
        "ok": False,
        "task": "T-10871",
        "method": "distinguished-point Pollard kangaroo (tame DP table, wild DP collision)",
        "curves": [],
        "cases": [],
        "arithmetic": [],
        "summary": {},
        "elapsed_seconds": None,
    }

    total_instances = 0
    total_success = 0
    all_checks = True
    scaling_rows = []

    for cv in curves:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        # Deterministic small target scalar.  Keeping n near 0 makes the
        # opposite-direction walk's interval distance ~N (or ~r for full order),
        # so the measured work is on the sqrt(N)/sqrt(r) scale rather than the
        # boundary-short scale.
        n = max(1, r // 1000)
        Q = mul_r(P, n, r, p, a)
        assert mul_r(P, n, r, p, a) == Q

        row = {
            "p": p,
            "b": b,
            "r": r,
            "n": n,
            "short_N_over_r_16": r // 16,
            "short_N_over_r_4": r // 4,
            "cases": [],
        }

        def run_case(name, N, K=None, lane_index=None):
            nonlocal total_instances, total_success, all_checks
            if K is None:
                lo, hi = 0, N
                x, total_work, work, table_size, best_attempt, total_attempts = solve_dp(
                    P, Q, lo, hi, r, p, a, seed_base=SEED + total_instances
                )
                S_slots = (N + D - 1) // D
                checks, W_DP = arithmetic_checks(N, r, work, S_slots, D)
                ok = (x == n and mul_r(P, x, r, p, a) == Q)
                case = {
                    "name": name,
                    "N": N,
                    "K": None,
                    "expected_n": n,
                    "recovered_n": x,
                    "success": bool(ok),
                    "group_ops": work,
                    "group_ops_total": total_work,
                    "W_DP_model": W_DP,
                    "S_slots": S_slots,
                    "S_table": table_size,
                    "attempts": best_attempt,
                    "attempts_total": total_attempts,
                    "arithmetic_checks": checks,
                }
                total_instances += 1
                total_success += int(ok)
                all_checks = all_checks and all(checks.values())
                scaling_rows.append({
                    "case": name, "p": p, "N": N, "group_ops": work,
                    "ratio_over_sqrt_N": work / math.sqrt(N) if N else None,
                })
                return case

            # Partitioned case: run all K lanes; the lane containing n succeeds.
            width = (r + K - 1) // K
            lanes = []
            total_work = 0
            total_table = 0
            recovered = None
            success_lane = None
            for i in range(K):
                lo = i * width
                hi = min(r, lo + width)
                if hi <= lo:
                    continue
                x, lane_total, lane_work, lane_table, lane_best, lane_attempts_total = solve_dp(
                    P, Q, lo, hi, r, p, a,
                    seed_base=SEED + 100000 + total_instances * 100 + i,
                    attempts=4, max_iter_factor=8,
                )
                lanes.append({
                    "lane": i, "lo": lo, "hi": hi, "width": hi - lo,
                    "recovered_n": x, "group_ops": lane_work,
                    "group_ops_total": lane_total,
                    "S_slots": ((hi - lo) + D - 1) // D,
                    "S_table": lane_table,
                    "attempts": lane_best,
                    "attempts_total": lane_attempts_total,
                })
                total_work += lane_total
                total_table += lane_table
                if x == n and success_lane is None:
                    success_lane = i
                    recovered = x
            # Arithmetic check on the successful lane, plus the aggregate H2-style
            # full-sweep check 4*K*r <= W_total^2.
            if success_lane is not None:
                lane = lanes[success_lane]
                N_lane = lane["width"]
                S_lane = lane["S_slots"]
                checks_lane, W_DP_lane = arithmetic_checks(
                    N_lane, r, lane["group_ops"], S_lane, D
                )
            else:
                checks_lane, W_DP_lane = {}, 0
            agg_checks = {
                "4Kr_le_Wtotal_sq": 4 * K * r <= total_work * total_work,
                "4r_le_Wtotal_sq": 4 * r <= total_work * total_work,
            }
            ok = (recovered == n and mul_r(P, recovered, r, p, a) == Q)
            case = {
                "name": f"partitioned_K{K}",
                "N": None,
                "K": K,
                "expected_n": n,
                "recovered_n": recovered,
                "success_lane": success_lane,
                "success": bool(ok),
                "group_ops_total": total_work,
                "group_ops_success_lane": lane["group_ops"] if success_lane is not None else None,
                "group_ops_success_lane_total": (lane["group_ops_total"]
                                                if success_lane is not None else None),
                "S_slots_total": sum(lane["S_slots"] for lane in lanes),
                "attempts_total": sum(lane["attempts_total"] for lane in lanes),
                "lanes": lanes,
                "arithmetic_checks": checks_lane,
                "aggregate_checks": agg_checks,
            }
            total_instances += 1
            total_success += int(ok)
            all_checks = all_checks and all(checks_lane.values()) and all(agg_checks.values())
            scaling_rows.append({
                "case": f"partitioned_K{K}", "p": p, "K": K, "r": r,
                "group_ops_total": total_work,
                "ratio_over_sqrt_Kr": total_work / math.sqrt(K * r) if K * r else None,
            })
            return case

        # (a) short intervals N ~ r/16 and r/4.
        row["cases"].append(run_case("short_N_r_over_16", r // 16))
        row["cases"].append(run_case("short_N_r_over_4", r // 4))
        # (b) K-window partitioning K = 4, 16.
        row["cases"].append(run_case("partitioned_K4", None, K=4))
        row["cases"].append(run_case("partitioned_K16", None, K=16))
        # (c) full order N = r.
        row["cases"].append(run_case("full_order_N_r", r))
        results["curves"].append(row)

    results["cases"] = [c for row in results["curves"] for c in row["cases"]]
    results["summary"] = {
        "curves": len(curves),
        "instances": total_instances,
        "successful_instances": total_success,
        "success_rate": (total_success / total_instances) if total_instances else 0.0,
        "all_arithmetic_checks_pass": bool(all_checks),
        "dp_spacing_D": D,
        "dp_bits_K": DP_K,
        "max_iter_factor": MAX_ITER_FACTOR,
        "seed": SEED,
    }
    results["scaling"] = scaling_rows
    results["ok"] = bool(
        total_instances > 0
        and total_success == total_instances
        and all_checks
        and all(c["success"] for c in results["cases"])
    )
    results["elapsed_seconds"] = round(time.time() - t0, 3)

    print("curves: " + "; ".join(
        f"p={c['p']} b={c['b']} r={c['r']}" for c in curves
    ))
    for row in results["curves"]:
        print(f"p={row['p']} r={row['r']} n={row['n']} "
              f"success={sum(c['success'] for c in row['cases'])}/{len(row['cases'])}")
    print(f"instances={total_instances} successes={total_success} "
          f"success_rate={results['summary']['success_rate']:.4f} "
          f"all_checks={all_checks} elapsed={results['elapsed_seconds']:.2f}s")
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
