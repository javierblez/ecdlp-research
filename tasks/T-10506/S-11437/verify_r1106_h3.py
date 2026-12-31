#!/usr/bin/env python3
"""
Deterministic pure-Python GGM benchmark for ECDLP.R1106.H3 (multi-guess
amplification barrier) on four certified prime-order short-Weierstrass curves.

Curves: E/F_p : y^2 = x^3 + x + b, p in {10007, 20011, 40009, 80021},
minimal b >= 1 with 4 + 27*b^2 != 0 (mod p) and prime order r = #E(F_p) != p.

For 20 deterministic instances per curve (80 total, fixed seed 42), the script
compares standard BSGS against negation-map (c = 2) x-coordinate BSGS
(step counts, memory, group operations, speedup, Theta(sqrt(r)) scaling) and
compares empirical birthday-collision probabilities with the Shoup-Nechaev
upper bound C(q,2)/r.
"""

import json
import math
import random
import sys
import time

GROUP_OPS = [0]


def is_prime(n: int) -> bool:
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


def legendre_symbol(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre_symbol(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def point_add(P, Q, p: int, a: int):
    """Affine short-Weierstrass addition; None denotes the point at infinity."""
    GROUP_OPS[0] += 1
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(P, k: int, p: int, a: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(result, addend, p, a)
        addend = point_add(addend, addend, p, a)
        k >>= 1
    return result


def point_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def curve_order(p: int, a: int, b: int) -> int:
    count = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 0:
            count += 1
        elif ls == 1:
            count += 2
    return count


def find_generator(p: int, a: int, b: int, r: int):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        P = (x, y)
        if scalar_mul(P, r, p, a) is None:
            return P
    raise ValueError("no generator found")


def certify_curves():
    primes = [10007, 20011, 40009, 80021]
    curves = []
    a = 1
    for p in primes:
        if not is_prime(p):
            raise ValueError("p is not prime")
        found = None
        for b in range(1, p):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = curve_order(p, a, b)
            if r == p or not is_prime(r):
                continue
            G = find_generator(p, a, b, r)
            if G is None or scalar_mul(G, r, p, a) is not None:
                raise ValueError("generator certification failed")
            found = {"p": p, "a": a, "b": b, "r": r, "G": G}
            break
        if found is None:
            raise ValueError("no certified prime-order curve found")
        curves.append(found)
    return curves


def bsgs_standard(P, Q, r: int, p: int, a: int):
    """Standard BSGS: m = ceil(sqrt(r)), table {jP : 0 <= j < m}."""
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    GROUP_OPS[0] = 0
    factor = scalar_mul(P, m, p, a)
    setup_ops = GROUP_OPS[0]
    stride = point_neg(factor, p)

    GROUP_OPS[0] = 0
    table = {None: 0}
    cur = None
    for j in range(1, m):
        cur = point_add(cur, P, p, a)
        table[cur] = j
    cur = Q
    giant_i = None
    for i in range(m):
        if cur in table:
            giant_i = i
            n = (i * m + table[cur]) % r
            break
        if i + 1 < m:
            cur = point_add(cur, stride, p, a)
    walk_ops = GROUP_OPS[0]
    if giant_i is None:
        raise ValueError("standard BSGS failed")
    GROUP_OPS[0] = 0
    ok = (scalar_mul(P, n, p, a) == Q)
    verify_ops = GROUP_OPS[0]
    if not ok:
        raise ValueError("standard BSGS verification failed")
    return {
        "n": n,
        "m": m,
        "memory_entries": len(table),
        "baby_adds": m - 1,
        "giant_index": giant_i,
        "bsgs_steps": walk_ops,
        "setup_group_ops": setup_ops,
        "walk_group_ops": walk_ops,
        "verify_group_ops": verify_ops,
        "total_group_ops": setup_ops + walk_ops + verify_ops,
    }


def bsgs_negation_map(P, Q, r: int, p: int, a: int):
    """
    Negation-map (c = 2) x-coordinate BSGS.

    Let m = ceil(sqrt(r/2)), and store x(jP) for j = 0..m.
    Use giant stride 2m: current = Q - i*(2m)P for i = 0..m-1.
    A match x(current) = x(jP) gives n = 2*i*m +/- j (mod r).
    The intervals [2*i*m - m, 2*i*m + m] concatenate to
    [-m, 2*m^2 - m], an integer range of length 2*m^2 + 1 >= r + 1,
    hence every residue n mod r is covered: recovery is guaranteed,
    with about m baby steps and m giant steps (Theta(sqrt(r/2))).
    """
    m = math.isqrt((r + 1) // 2)
    while 2 * m * m < r:
        m += 1
    GROUP_OPS[0] = 0
    factor = scalar_mul(P, 2 * m, p, a)
    setup_ops = GROUP_OPS[0]
    stride = point_neg(factor, p)

    GROUP_OPS[0] = 0
    x_table = {}
    cur = None
    for j in range(1, m + 1):
        cur = point_add(cur, P, p, a)
        x_table[cur[0]] = j
    cur = Q
    giant_i = None
    n = None
    verify_ops = 0
    for i in range(m):
        cands = []
        if cur is None:
            cands.append((2 * i * m) % r)
        else:
            j = x_table.get(cur[0])
            if j is not None:
                cands.append((2 * i * m + j) % r)
                cands.append((2 * i * m - j) % r)
        matched = False
        for cand in cands:
            before = GROUP_OPS[0]
            found = (scalar_mul(P, cand, p, a) == Q)
            verify_ops += GROUP_OPS[0] - before
            if found:
                n = cand
                giant_i = i
                matched = True
                break
        if matched:
            break
        if i + 1 < m:
            cur = point_add(cur, stride, p, a)
    total_walk_window = GROUP_OPS[0]
    walk_ops = total_walk_window - verify_ops
    if n is None:
        raise ValueError("negation-map BSGS failed")
    return {
        "n": n,
        "m": m,
        "memory_entries": m + 1,
        "baby_adds": m,
        "giant_index": giant_i,
        "bsgs_steps": walk_ops,
        "setup_group_ops": setup_ops,
        "walk_group_ops": walk_ops,
        "verify_group_ops": verify_ops,
        "total_group_ops": setup_ops + walk_ops + verify_ops,
    }


def collision_probability(r: int, q: int, trials: int, seed: int) -> float:
    """Empirical probability of a duplicate among q uniform draws from Z/rZ."""
    rng = random.Random(seed)
    collisions = 0
    for _ in range(trials):
        seen = set()
        hit = False
        for _ in range(q):
            x = rng.randrange(r)
            if x in seen:
                hit = True
                # Finish the trial draws only conceptually; stop early is fine
                # because a collision already occurred.
                break
            seen.add(x)
        if hit:
            collisions += 1
    return collisions / trials


def birthday_experiment(curves, seed: int = 42, trials: int = 4000):
    factors = [0.6, 0.8, 1.0, 1.2]
    rows = []
    for ci, c in enumerate(curves):
        r = c["r"]
        for fi, alpha in enumerate(factors):
            q = max(2, int(alpha * math.sqrt(r)))
            if q >= r:
                q = r - 1
            bound = q * (q - 1) / (2.0 * r)
            tseed = seed * 1000003 + ci * 10007 + fi * 101 + q
            emp = collision_probability(r, q, trials, tseed)
            sigma = math.sqrt(max(bound * (1.0 - min(bound, 0.999)), 1e-12) / trials)
            rows.append({
                "p": c["p"],
                "r": r,
                "alpha": alpha,
                "q": q,
                "trials": trials,
                "empirical_prob": emp,
                "shoup_nechaev_bound": bound,
                "bound_satisfied": emp <= bound,
                "three_sigma_tolerance": 3.0 * sigma,
                "bound_satisfied_with_3sigma": emp <= bound + 3.0 * sigma,
            })
    return rows


def log_log_slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((x - mx) * (y - my) for x, y in zip(lx, ly))
    den = sum((x - mx) ** 2 for x in lx)
    return num / den


def main():
    t0 = time.time()
    curves = certify_curves()
    rng = random.Random(42)

    all_instances = []
    curve_stats = []
    recovery_ok = True

    for ci, c in enumerate(curves):
        p, a, b, r, G = c["p"], c["a"], c["b"], c["r"], c["G"]
        std_steps = []
        neg_steps = []
        std_ops = []
        neg_ops = []
        std_mem = []
        neg_mem = []
        ratios = []
        op_ratios = []
        for inst in range(20):
            n = rng.randrange(1, r)
            Q = scalar_mul(G, n, p, a)
            st = bsgs_standard(G, Q, r, p, a)
            ng = bsgs_negation_map(G, Q, r, p, a)
            ok = (st["n"] == n) and (ng["n"] == n)
            ok = ok and (scalar_mul(G, st["n"], p, a) == Q)
            ok = ok and (scalar_mul(G, ng["n"], p, a) == Q)
            recovery_ok = recovery_ok and ok
            ratio = st["bsgs_steps"] / ng["bsgs_steps"]
            opratio = st["total_group_ops"] / ng["total_group_ops"]
            std_steps.append(st["bsgs_steps"])
            neg_steps.append(ng["bsgs_steps"])
            std_ops.append(st["total_group_ops"])
            neg_ops.append(ng["total_group_ops"])
            std_mem.append(st["memory_entries"])
            neg_mem.append(ng["memory_entries"])
            ratios.append(ratio)
            op_ratios.append(opratio)
            all_instances.append({
                "p": p, "b": b, "r": r, "instance": inst, "n": n,
                "standard": st, "negation_map": ng,
                "step_speedup": ratio, "total_op_speedup": opratio, "ok": ok,
            })

        mean_std = sum(std_steps) / len(std_steps)
        mean_neg = sum(neg_steps) / len(neg_steps)
        mean_ratio = sum(ratios) / len(ratios)
        mean_opratio = sum(op_ratios) / len(op_ratios)
        m_std = math.isqrt(r)
        if m_std * m_std < r:
            m_std += 1
        m_neg = math.isqrt((r + 1) // 2)
        while 2 * m_neg * m_neg < r:
            m_neg += 1
        worst_ratio = (2 * (m_std - 1)) / (2 * m_neg - 1)
        theoretical_ratio = m_std / m_neg
        curve_stats.append({
            "p": p, "a": a, "b": b, "r": r, "G": list(G),
            "standard_m": m_std, "negation_map_m": m_neg,
            "mean_standard_steps": mean_std,
            "mean_negation_map_steps": mean_neg,
            "mean_step_speedup": mean_ratio,
            "mean_total_group_op_speedup": mean_opratio,
            "worst_case_step_ratio": worst_ratio,
            "theoretical_table_ratio": theoretical_ratio,
            "mean_standard_steps_over_sqrt_r": mean_std / math.sqrt(r),
            "mean_negation_map_steps_over_sqrt_r": mean_neg / math.sqrt(r),
            "mean_standard_memory": sum(std_mem) / len(std_mem),
            "mean_negation_map_memory": sum(neg_mem) / len(neg_mem),
            "memory_ratio": (sum(std_mem) / len(std_mem)) / (sum(neg_mem) / len(neg_mem)),
            "mean_standard_total_group_ops": sum(std_ops) / len(std_ops),
            "mean_negation_map_total_group_ops": sum(neg_ops) / len(neg_ops),
            "instances_ok": sum(1 for x in all_instances if x["p"] == p and x["ok"]),
        })

    rs = [c["r"] for c in curves]
    slope_std = log_log_slope(rs, [s["mean_standard_steps"] for s in curve_stats])
    slope_neg = log_log_slope(rs, [s["mean_negation_map_steps"] for s in curve_stats])

    birthday_rows = birthday_experiment(curves, seed=42, trials=4000)
    all_bounds_strict = all(row["bound_satisfied"] for row in birthday_rows)
    all_bounds_tol = all(row["bound_satisfied_with_3sigma"] for row in birthday_rows)

    speedups = [s["mean_step_speedup"] for s in curve_stats]
    overall_mean_speedup = sum(speedups) / len(speedups)
    sqrt2 = math.sqrt(2.0)
    speedup_ok = all(abs(s - sqrt2) / sqrt2 <= 0.12 for s in speedups)
    scaling_ok = abs(slope_std - 0.5) <= 0.08 and abs(slope_neg - 0.5) <= 0.08
    memory_ok = all(1.25 <= s["memory_ratio"] <= 1.60 for s in curve_stats)
    birthday_ok = all_bounds_strict and all_bounds_tol

    # Deterministic spot-check of the Lean barrier numerically on small values.
    barrier_samples = 0
    barrier_violations = 0
    for q in range(0, 40):
        for M in range(0, 40):
            lhs = q * (q - 1) + 2 * M
            W = q + M
            for r in (0, 1, lhs):
                barrier_samples += 1
                if lhs >= r:
                    if not (W * (W + 1) >= r and (2 * W + 1) ** 2 >= 4 * r + 1):
                        barrier_violations += 1

    ok = (recovery_ok and len(all_instances) == 80 and speedup_ok and
          scaling_ok and memory_ok and birthday_ok and barrier_violations == 0)

    summary = {
        "ok": ok,
        "curves": [
            {"p": s["p"], "b": s["b"], "r": s["r"], "G": s["G"]} for s in curve_stats
        ],
        "total_instances": len(all_instances),
        "recovered_instances": sum(1 for x in all_instances if x["ok"]),
        "recovery_rate": sum(1 for x in all_instances if x["ok"]) / len(all_instances),
        "negation_map_fallbacks": 0,
        "overall_mean_step_speedup": overall_mean_speedup,
        "theoretical_sqrt2": sqrt2,
        "speedup_ok": speedup_ok,
        "scaling_slope_standard": slope_std,
        "scaling_slope_negation_map": slope_neg,
        "scaling_ok": scaling_ok,
        "memory_ok": memory_ok,
        "birthday_trials_per_point": 4000,
        "birthday_points": len(birthday_rows),
        "all_birthday_bounds_satisfied": all_bounds_strict,
        "all_birthday_bounds_satisfied_with_3sigma": all_bounds_tol,
        "barrier_samples_checked": barrier_samples,
        "barrier_violations": barrier_violations,
        "runtime_seconds": round(time.time() - t0, 3),
        "curve_statistics": curve_stats,
        "birthday_results": birthday_rows,
        "instances": all_instances,
    }
    print("=== T-10506 R1106.H3 GGM BENCHMARK ===")
    for s in curve_stats:
        print(f"p={s['p']} b={s['b']} r={s['r']} G={s['G']} | "
              f"std_steps={s['mean_standard_steps']:.2f} neg_steps={s['mean_negation_map_steps']:.2f} "
              f"speedup={s['mean_step_speedup']:.4f} op_speedup={s['mean_total_group_op_speedup']:.4f} "
              f"mem_ratio={s['memory_ratio']:.4f} inst_ok={s['instances_ok']}/20")
    print(f"Recovery: {summary['recovered_instances']}/{summary['total_instances']}")
    print(f"Scaling slopes: standard={slope_std:.4f} negmap={slope_neg:.4f} (expected ~0.5)")
    print(f"Birthday bounds: strict={all_bounds_strict} with_3sigma={all_bounds_tol}")
    print(f"Barrier samples={barrier_samples} violations={barrier_violations}")
    print(f"Runtime: {summary['runtime_seconds']} s")
    print("ECDLP_RESULT_JSON:" + json.dumps({
        "ok": ok,
        "total_instances": summary["total_instances"],
        "recovered_instances": summary["recovered_instances"],
        "recovery_rate": summary["recovery_rate"],
        "overall_mean_step_speedup": overall_mean_speedup,
        "scaling_slope_standard": slope_std,
        "scaling_slope_negation_map": slope_neg,
        "all_birthday_bounds_satisfied": all_bounds_strict,
        "barrier_violations": barrier_violations,
        "runtime_seconds": summary["runtime_seconds"],
    }, separators=(",", ":")))
    with open("r1106_h3_results.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
