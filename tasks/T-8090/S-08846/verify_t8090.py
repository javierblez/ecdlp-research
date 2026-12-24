#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8090:
Parallel Distinguished-Point (DP) Pollard's rho solver (van Oorschot-Wiener,
M = 4 simulated workers, Teske 16-adding walk, decorrelated DP mask
((x >> 4) & 31) == 0 with theta = 1/32) solving 15/15 random ECDLP instances
on y^2 = x^3 + 7 over p = 1000003:
- Certifies p = 1000003 and exact prime group order r = 999007 (Cornacchia
  4*p = 997^2 + 3*1001^2, p + 1 - 997 = r, Hasse uniqueness r^2 > 16*p, and
  genuinely unreduced [r]G = O / [r - 1]G = -G on G = (2, 579196), no k %= r).
- Runs 4 parallel workers per instance advancing in lockstep rounds until a shared
  distinguished-point collision occurs, extracting k = (a1 - a2) * (b2 - b1)^-1 mod r
  per ECDLP.R349.H1 and verifying [k]G == Q on 15/15 instances blindly.
- Reports total worker steps (matching sqrt(pi*r/2) + M/theta), parallel rounds
  (~4x parallel speedup), and mean DP table entries (~O(theta*sqrt(r))).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import math
import time

P = 1000003
R = 999007  # Exact prime order of y^2 = x^3 + 7 over F_1000003 (t = 997, v = 1001)
G = (2, 579196)
M_WORKERS = 4
DP_SHIFT = 4
DP_MASK = 31  # theta = 1/32, decorrelated from (x & 15) Teske branch index


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, P) + 7)) % P == 0


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, Pt):
    """Unreduced binary ladder (never performs k %= R)."""
    if k == 0 or Pt is None:
        return None
    res = None
    base = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, base)
        base = ec_add(base, base)
        k >>= 1
    return res


def det_scalar(tag):
    h = int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")
    return 1 + (h % (R - 1))


def is_dp(Pt):
    return (Pt is not None) and (((Pt[0] >> DP_SHIFT) & DP_MASK) == 0)


def solve_dp_pollard_rho_parallel(Q, seed_tag):
    """Blind 4-worker parallel DP Pollard's rho with 16-branch Teske adding walk."""
    # Precompute 16 deterministic Teske step branches M_j = [u_j]G + [v_j]Q
    branches = []
    for j in range(16):
        uj = det_scalar(f"{seed_tag}:branch:u:{j}")
        vj = det_scalar(f"{seed_tag}:branch:v:{j}")
        Mj = ec_add(ec_mul_unreduced(uj, G), ec_mul_unreduced(vj, Q))
        branches.append((uj, vj, Mj))

    def init_worker(w, epoch):
        a0 = det_scalar(f"{seed_tag}:w{w}:e{epoch}:a")
        b0 = det_scalar(f"{seed_tag}:w{w}:e{epoch}:b")
        X0 = ec_add(ec_mul_unreduced(a0, G), ec_mul_unreduced(b0, Q))
        return [X0, a0, b0, 0, epoch]  # [Pt, a, b, steps_since_dp, epoch]

    workers = [init_worker(w, 0) for w in range(M_WORKERS)]
    dp_table = {}  # DP_point -> (a, b)
    max_walk_no_dp = 32 * 24  # reseed guard against fruitless short cycles
    parallel_rounds = 0
    total_steps = 0

    for _ in range(20000):
        parallel_rounds += 1
        for w in range(M_WORKERS):
            Pt, a, b, since_dp, epoch = workers[w]
            idx = 0 if Pt is None else (Pt[0] & 15)
            uj, vj, Mj = branches[idx]
            Pt = ec_add(Pt, Mj)
            a = (a + uj) % R
            b = (b + vj) % R
            since_dp += 1
            total_steps += 1

            if is_dp(Pt):
                if Pt in dp_table:
                    a1, b1 = dp_table[Pt]
                    db = (b - b1) % R
                    if db != 0:
                        # Exact extraction from ECDLP.R349.H1: k = (a1 - a2) * (b2 - b1)^-1 mod R
                        inv_db = pow(db, -1, R)
                        k_found = ((a1 - a) * inv_db) % R
                        return k_found, total_steps, parallel_rounds, len(dp_table)
                    # Self-collision (db == 0): reseed this worker
                    workers[w] = init_worker(w, epoch + 1)
                    continue
                dp_table[Pt] = (a, b)
                since_dp = 0

            if since_dp >= max_walk_no_dp:
                workers[w] = init_worker(w, epoch + 1)
            else:
                workers[w] = [Pt, a, b, since_dp, epoch]

    return None, total_steps, parallel_rounds, len(dp_table)


def main():
    t0 = time.perf_counter()
    violations = 0

    # --- 1. Certify y^2 = x^3 + 7 over p = 1000003 with exact prime order r = 999007 ---
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    t_trace = P + 1 - R
    v_cm = 1001
    curve_ok = (
        p_prime
        and r_prime
        and t_trace == 997
        and 4 * P == t_trace * t_trace + 3 * v_cm * v_cm
        and R * R > 16 * P
        and ec_on_curve(G)
        and ec_mul_unreduced(R, G) is None
        and ec_mul_unreduced(R - 1, G) == ec_neg(G)
    )
    if not curve_ok:
        violations += 1

    # --- 2. Solve 15/15 random ECDLP instances via 4-worker parallel DP Pollard's rho ---
    trials = 15
    solved = 0
    steps_sum = 0
    rounds_sum = 0
    dps_sum = 0

    for i in range(trials):
        k_secret = det_scalar(f"T-8090:instance:{i}:k")
        Q = ec_mul_unreduced(k_secret, G)
        k_found, steps, rounds, dp_cnt = solve_dp_pollard_rho_parallel(Q, f"T-8090:run:{i}")
        steps_sum += steps
        rounds_sum += rounds
        dps_sum += dp_cnt
        if k_found == k_secret and ec_mul_unreduced(k_found, G) == Q:
            solved += 1
        else:
            violations += 1

    expected_sqrt_pi_r_2 = math.sqrt(math.pi * R / 2.0)
    mean_steps = steps_sum / trials
    mean_rounds = rounds_sum / trials
    mean_dps = dps_sum / trials

    res = {
        "curve_b": 7,
        "curve_order_checked_unreduced": curve_ok,
        "curve_p": P,
        "curve_p_prime": p_prime,
        "curve_r": R,
        "curve_r_prime": r_prime,
        "dp_density_inv": DP_MASK + 1,
        "dp_mean_table_size_x100": round(mean_dps * 100),
        "expected_sqrt_pi_r_over_2_x100": round(expected_sqrt_pi_r_2 * 100),
        "instances_solved": solved,
        "instances_total": trials,
        "mean_parallel_rounds_x100": round(mean_rounds * 100),
        "mean_total_steps_x100": round(mean_steps * 100),
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (violations == 0 and curve_ok and solved == trials),
        "parallel_speedup_x100": round(mean_steps * 100 / mean_rounds),
        "task": "T-8090",
        "teske_branches": 16,
        "violations": violations,
        "workers": M_WORKERS,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8090 Parallel DP Pollard-rho (M={M_WORKERS}, theta=1/32, p={P}, r={R}): "
        f"solved={solved}/{trials}, mean_steps={mean_steps:.1f} vs sqrt(pi*r/2)={expected_sqrt_pi_r_2:.1f}, "
        f"mean_rounds={mean_rounds:.1f} ({mean_steps/mean_rounds:.2f}x speedup), "
        f"mean_dps={mean_dps:.1f}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
