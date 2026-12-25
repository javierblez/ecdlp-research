#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9187:
Tests Kummer-line / canonical negation-quotient L=16 r-adding Pollard-rho on
E / F_16777259 : y^2 = x^3 + 486662*x^2 + x in its largest prime subgroup <P>.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9187
P_MOD = 16777259
A_COEFF = 486662
L_BRANCHES = 16
N_INSTANCES = 20
N_CONFIRM = 100


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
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


def factor_int(n: int) -> dict:
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def m_add(P, Q, p: int = P_MOD, A: int = A_COEFF):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def m_dbl(P, p: int = P_MOD, A: int = A_COEFF):
    if P is None:
        return None
    x1, y1 = P
    if y1 == 0:
        return None
    lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow((2 * y1) % p, -1, p)) % p
    x3 = (lam * lam - A - 2 * x1) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def m_neg(P, p: int = P_MOD):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def m_mul(k: int, P, p: int = P_MOD, A: int = A_COEFF):
    """Unreduced binary double-and-add scalar multiplication (NO k %= r)."""
    if k < 0:
        return m_mul(-k, m_neg(P, p), p, A)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = m_add(R, Q, p, A)
        Q = m_dbl(Q, p, A)
        k >>= 1
    return R


def on_curve(P, p: int = P_MOD, A: int = A_COEFF) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + A * x * x + x)) % p == 0


def find_point(x_start: int, p: int = P_MOD, A: int = A_COEFF):
    assert p % 4 == 3
    x = x_start
    while True:
        rhs = (x * x * x + A * x * x + x) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            if (y * y) % p == rhs:
                return (x, min(y, p - y))
        x += 1


def bsgs_order_in_hasse(P, p: int = P_MOD, A: int = A_COEFF):
    """Shanks-Mestre BSGS returning all N in Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    satisfying [N]P = O."""
    bound = 2 * math.isqrt(p) + 2
    low = p + 1 - bound
    high = p + 1 + bound
    m = math.isqrt(high - low + 1) + 1
    table = {}
    Q = None
    for j in range(m):
        if Q not in table:
            table[Q] = j
        Q = m_add(Q, P, p, A)
    step = m_mul(m, P, p, A)
    cur = m_mul(low, P, p, A)
    cands = []
    for i in range(m + 2):
        nc = m_neg(cur, p)
        if nc in table:
            N = low + i * m + table[nc]
            if low <= N <= high:
                cands.append(N)
        cur = m_add(cur, step, p, A)
    return sorted(set(cands))


def exact_point_order(P, N: int, fac: dict) -> int:
    assert m_mul(N, P) is None
    ord_p = N
    for q, e in fac.items():
        for _ in range(e):
            if m_mul(ord_p // q, P) is None:
                ord_p //= q
            else:
                break
    return ord_p


def canon_neg(R, p: int = P_MOD):
    """Canonical negation representative (x, min(y, p-y)) and sign (+1 or -1)."""
    if R is None:
        return None, 1
    x, y = R
    ny = p - y
    if y <= ny:
        return (x, y), 1
    return (x, ny), -1


def make_branches(P, Q, r: int, rng: random.Random):
    branches = []
    for _ in range(L_BRANCHES):
        al = rng.randrange(1, r)
        be = rng.randrange(1, r)
        S = m_add(m_mul(al, P), m_mul(be, Q))
        branches.append((S, al, be))
    return branches


def branch_idx(R) -> int:
    # Strictly function of x-coordinate (negation-invariant Kummer partition)
    x = R[0]
    return ((x * 0x9E3779B1) >> 16) & (L_BRANCHES - 1)


def solve_standard_rho(P, Q, r: int, rng: random.Random):
    """Standard L=16 r-adding walk (no negation folding) with exact hash-table
    first-collision detection."""
    total_steps = 0
    restarts = 0
    for _attempt in range(30):
        branches = make_branches(P, Q, r, rng)
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = m_add(m_mul(a, P), m_mul(b, Q))
        seen = {}
        while True:
            if R is None:
                restarts += 1
                break
            if R in seen:
                a0, b0 = seen[R]
                db = (b - b0) % r
                if db != 0:
                    k_rec = ((a0 - a) * pow(db, -1, r)) % r
                    return k_rec, total_steps, restarts
                restarts += 1
                break
            seen[R] = (a, b)
            S, al, be = branches[branch_idx(R)]
            R = m_add(R, S)
            a = (a + al) % r
            b = (b + be) % r
            total_steps += 1
    return None, total_steps, restarts


def run_strict_neg_rho(P, Q, r: int, rng: random.Random):
    """Strict canonical negation-quotient L=16 r-adding walk (NO cycle escape),
    matching the literal hypothesis statement. Records whether the FIRST run hits
    a fruitless 2-cycle trap, then restarts with fresh seeds until solved so
    every recovered discrete log is verified [k_j]P = Q_j."""
    first_outcome = None
    first_cycle_len = 0
    first_steps = 0

    total_steps = 0
    fruitless_2cycles = 0
    fruitless_other = 0
    attempts = 0

    for attempt in range(500):
        attempts += 1
        branches = make_branches(P, Q, r, rng)
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = m_add(m_mul(a, P), m_mul(b, Q))
        R, sgn = canon_neg(R)
        if sgn == -1:
            a = (-a) % r
            b = (-b) % r

        seen = {}
        step = 0
        while True:
            if R is None:
                fruitless_other += 1
                if attempt == 0:
                    first_outcome = "infinity"
                    first_steps = step
                break
            if R in seen:
                prev_step, a0, b0 = seen[R]
                clen = step - prev_step
                da = (a - a0) % r
                db = (b - b0) % r
                if da == 0 and db == 0:
                    if clen == 2:
                        fruitless_2cycles += 1
                        if attempt == 0:
                            first_outcome = "trap_2cycle"
                            first_cycle_len = clen
                            first_steps = step
                    else:
                        fruitless_other += 1
                        if attempt == 0:
                            first_outcome = "trap_other"
                            first_cycle_len = clen
                            first_steps = step
                    break
                if db != 0:
                    k_rec = ((a0 - a) * pow(db, -1, r)) % r
                    if attempt == 0:
                        first_outcome = "productive"
                        first_cycle_len = clen
                        first_steps = step
                    return {
                        "k": k_rec,
                        "first_outcome": first_outcome,
                        "first_cycle_len": first_cycle_len,
                        "first_steps": first_steps,
                        "total_steps": total_steps,
                        "attempts": attempts,
                        "fruitless_2cycles": fruitless_2cycles,
                        "fruitless_other": fruitless_other,
                    }
                fruitless_other += 1
                if attempt == 0:
                    first_outcome = "degenerate"
                    first_cycle_len = clen
                    first_steps = step
                break

            seen[R] = (step, a, b)
            S, al, be = branches[branch_idx(R)]
            R_next, sgn = canon_neg(m_add(R, S))
            a = (sgn * (a + al)) % r
            b = (sgn * (b + be)) % r
            R = R_next
            step += 1
            total_steps += 1

    return {
        "k": None,
        "first_outcome": first_outcome,
        "first_cycle_len": first_cycle_len,
        "first_steps": first_steps,
        "total_steps": total_steps,
        "attempts": attempts,
        "fruitless_2cycles": fruitless_2cycles,
        "fruitless_other": fruitless_other,
    }


def run_escaped_neg_rho(P, Q, r: int, rng: random.Random, window: int):
    """Negation-quotient L=16 r-adding walk with lookahead window (`window=2` for
    stateless 2-cycle-only escape, `window=6` for 2/4/6-cycle escape) using
    doubling escape R -> canon(2R)."""
    total_steps = 0
    escapes = 0
    fruitless_aborts = 0
    fruitless_2cycles = 0
    fruitless_4_6 = 0
    attempts = 0

    for _attempt in range(100):
        attempts += 1
        branches = make_branches(P, Q, r, rng)
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = m_add(m_mul(a, P), m_mul(b, Q))
        R, sgn = canon_neg(R)
        if sgn == -1:
            a = (-a) % r
            b = (-b) % r

        seen = {}
        recent = []
        step = 0
        while True:
            if R is None:
                fruitless_aborts += 1
                break
            if R in seen:
                prev_step, a0, b0 = seen[R]
                clen = step - prev_step
                db = (b - b0) % r
                if db != 0:
                    k_rec = ((a0 - a) * pow(db, -1, r)) % r
                    return {
                        "k": k_rec,
                        "total_steps": total_steps,
                        "escapes": escapes,
                        "fruitless_aborts": fruitless_aborts,
                        "fruitless_2cycles": fruitless_2cycles,
                        "fruitless_4_6": fruitless_4_6,
                        "attempts": attempts,
                    }
                fruitless_aborts += 1
                if clen == 2:
                    fruitless_2cycles += 1
                elif clen in (4, 6):
                    fruitless_4_6 += 1
                break

            seen[R] = (step, a, b)
            recent.append(R)
            if len(recent) > window:
                recent.pop(0)

            S, al, be = branches[branch_idx(R)]
            R_cand, sgn = canon_neg(m_add(R, S))
            total_steps += 1
            if R_cand in recent:
                R_dbl, sgn_d = canon_neg(m_dbl(R))
                a = (sgn_d * 2 * a) % r
                b = (sgn_d * 2 * b) % r
                R = R_dbl
                escapes += 1
                total_steps += 1
            else:
                a = (sgn * (a + al)) % r
                b = (sgn * (b + be)) % r
                R = R_cand
            step += 1

    return {
        "k": None,
        "total_steps": total_steps,
        "escapes": escapes,
        "fruitless_aborts": fruitless_aborts,
        "fruitless_2cycles": fruitless_2cycles,
        "fruitless_4_6": fruitless_4_6,
        "attempts": attempts,
    }


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    assert is_prime(P_MOD)
    # Certify exact |E(F_p)| via Shanks-Mestre BSGS + Hasse uniqueness
    P_full = find_point(10)
    assert on_curve(P_full)
    cands = bsgs_order_in_hasse(P_full)
    assert len(cands) == 1
    group_order = cands[0]
    fac = factor_int(group_order)
    ord_full = exact_point_order(P_full, group_order, fac)
    # Hasse uniqueness: ord_full > 4*sqrt(p) guarantees unique multiple in Hasse interval
    assert ord_full * ord_full > 16 * P_MOD
    assert ord_full == group_order  # cyclic group of exact order group_order

    r = max(fac.keys())
    assert is_prime(r)
    cofactor = group_order // r
    assert cofactor * r == group_order

    # Deterministic generator P of exact prime order r
    P = m_mul(cofactor, P_full)
    assert P is not None and on_curve(P)
    assert m_mul(r, P) is None  # unreduced [r]P = O

    th_std = math.sqrt(math.pi * r / 2.0)
    th_neg = math.sqrt(math.pi * r / 4.0)

    rng = random.Random(SEED)

    std_steps = []
    strict_first_2cycle_traps = 0
    strict_first_other_traps = 0
    strict_first_productive = 0
    strict_first_steps = []
    strict_total_steps = []
    strict_total_2cycles = 0
    strict_total_attempts = 0
    strict_solved = 0

    esc2_steps = []
    esc2_escapes = 0
    esc2_aborts = 0
    esc2_f46 = 0
    esc2_solved = 0

    esc6_steps = []
    esc6_escapes = 0
    esc6_aborts = 0
    esc6_solved = 0

    std_solved = 0

    for j in range(N_INSTANCES):
        k_true = rng.randrange(1, r)
        Q = m_mul(k_true, P)
        assert Q is not None and on_curve(Q)

        # 1. Standard L=16 Pollard rho
        k_std, st_std, _rst = solve_standard_rho(P, Q, r, rng)
        if k_std == k_true and m_mul(k_std, P) == Q:
            std_solved += 1
        else:
            violations += 1
        std_steps.append(st_std)

        # 2. Strict canonical negation-quotient L=16 Pollard rho (exact literal hypothesis)
        res_strict = run_strict_neg_rho(P, Q, r, rng)
        if res_strict["k"] == k_true and m_mul(res_strict["k"], P) == Q:
            strict_solved += 1
        else:
            violations += 1
        if res_strict["first_outcome"] == "trap_2cycle":
            strict_first_2cycle_traps += 1
        elif res_strict["first_outcome"] == "productive":
            strict_first_productive += 1
        else:
            strict_first_other_traps += 1
        strict_first_steps.append(res_strict["first_steps"])
        strict_total_steps.append(res_strict["total_steps"])
        strict_total_2cycles += res_strict["fruitless_2cycles"]
        strict_total_attempts += res_strict["attempts"]

        # 3. Lag-2 escaped negation-quotient L=16 walk
        res_esc2 = run_escaped_neg_rho(P, Q, r, rng, window=2)
        if res_esc2["k"] == k_true and m_mul(res_esc2["k"], P) == Q:
            esc2_solved += 1
        else:
            violations += 1
        esc2_steps.append(res_esc2["total_steps"])
        esc2_escapes += res_esc2["escapes"]
        esc2_aborts += res_esc2["fruitless_aborts"]
        esc2_f46 += res_esc2["fruitless_4_6"]

        # 4. Window-6 escaped negation-quotient L=16 walk
        res_esc6 = run_escaped_neg_rho(P, Q, r, rng, window=6)
        if res_esc6["k"] == k_true and m_mul(res_esc6["k"], P) == Q:
            esc6_solved += 1
        else:
            violations += 1
        esc6_steps.append(res_esc6["total_steps"])
        esc6_escapes += res_esc6["escapes"]
        esc6_aborts += res_esc6["fruitless_aborts"]

    # 100-instance confirmation pass on first-run strict trap rate & window-6 escaped steps
    confirm_strict_2cycle = 0
    confirm_strict_productive = 0
    confirm_esc6_steps = []
    confirm_esc6_solved = 0
    for _ in range(N_CONFIRM):
        k_c = rng.randrange(1, r)
        Q_c = m_mul(k_c, P)
        # Single-run strict probe (no restarts) to measure exact 2-cycle trap rate
        branches = make_branches(P, Q_c, r, rng)
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = m_add(m_mul(a, P), m_mul(b, Q_c))
        R, sgn = canon_neg(R)
        if sgn == -1:
            a = (-a) % r
            b = (-b) % r
        seen = {}
        step = 0
        while R is not None:
            if R in seen:
                prev_step, a0, b0 = seen[R]
                clen = step - prev_step
                da = (a - a0) % r
                db = (b - b0) % r
                if da == 0 and db == 0 and clen == 2:
                    confirm_strict_2cycle += 1
                elif db != 0:
                    k_rec = ((a0 - a) * pow(db, -1, r)) % r
                    if k_rec == k_c and m_mul(k_rec, P) == Q_c:
                        confirm_strict_productive += 1
                    else:
                        violations += 1
                break
            seen[R] = (step, a, b)
            S, al, be = branches[branch_idx(R)]
            R, sgn = canon_neg(m_add(R, S))
            a = (sgn * (a + al)) % r
            b = (sgn * (b + be)) % r
            step += 1

        res_c6 = run_escaped_neg_rho(P, Q_c, r, rng, window=6)
        if res_c6["k"] == k_c and m_mul(res_c6["k"], P) == Q_c:
            confirm_esc6_solved += 1
        else:
            violations += 1
        confirm_esc6_steps.append(res_c6["total_steps"])

    std_mean = statistics.mean(std_steps)
    std_median = statistics.median(std_steps)
    strict_first_trap_rate = strict_first_2cycle_traps / N_INSTANCES
    strict_all_runs_2cycle_rate = strict_total_2cycles / strict_total_attempts
    strict_total_mean = statistics.mean(strict_total_steps)
    strict_total_median = statistics.median(strict_total_steps)
    esc2_mean = statistics.mean(esc2_steps)
    esc2_median = statistics.median(esc2_steps)
    esc6_mean = statistics.mean(esc6_steps)
    esc6_median = statistics.median(esc6_steps)
    confirm_esc6_mean = statistics.mean(confirm_esc6_steps)
    confirm_strict_trap_rate = confirm_strict_2cycle / N_CONFIRM

    # Evaluate literal T-9187 hypothesis:
    # (1) strict canonical negation walk mean steps within +-15% of sqrt(pi*r/4)
    # (2) fruitless 2-cycle trap rate < 5%
    strict_within_15pct = abs(strict_total_mean / th_neg - 1.0) <= 0.15
    strict_trap_lt_5pct = strict_first_trap_rate < 0.05
    hypothesis_supported = strict_within_15pct and strict_trap_lt_5pct

    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t9187] p={P_MOD} |E|={group_order}=160*{r} th_std={th_std:.2f} th_neg={th_neg:.2f}",
        file=sys.stderr,
    )
    print(
        f"[verify_t9187] 20-inst: std_mean={std_mean:.1f} ({std_mean/th_std:.3f}x) | "
        f"strict_neg 1st_2cyc_trap={strict_first_2cycle_traps}/{N_INSTANCES} ({100*strict_first_trap_rate:.1f}%), "
        f"restart_mean={strict_total_mean:.1f} ({strict_total_mean/th_neg:.3f}x, {strict_total_2cycles} 2-cyc traps) | "
        f"esc2_mean={esc2_mean:.1f} ({esc2_mean/th_neg:.3f}x, escapes={esc2_escapes}, aborts={esc2_aborts}, f46={esc2_f46}) | "
        f"esc6_mean={esc6_mean:.1f} ({esc6_mean/th_neg:.3f}x, escapes={esc6_escapes}, aborts={esc6_aborts})",
        file=sys.stderr,
    )
    print(
        f"[verify_t9187] 100-inst confirm: strict_2cyc_trap={confirm_strict_2cycle}/{N_CONFIRM} "
        f"({100*confirm_strict_trap_rate:.1f}%), esc6_mean={confirm_esc6_mean:.1f} ({confirm_esc6_mean/th_neg:.3f}x) | "
        f"elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9187",
        "seed": SEED,
        "p": P_MOD,
        "A": A_COEFF,
        "group_order": group_order,
        "cofactor": cofactor,
        "r": r,
        "gen_x": P[0],
        "gen_y": P[1],
        "theory_std_steps": round(th_std, 4),
        "theory_neg_steps": round(th_neg, 4),
        "instances": N_INSTANCES,
        "std_solved": std_solved,
        "std_mean_steps": round(std_mean, 4),
        "std_median_steps": round(std_median, 4),
        "std_ratio_theory_std": round(std_mean / th_std, 4),
        "strict_neg_solved": strict_solved,
        "strict_neg_first_2cycle_traps": strict_first_2cycle_traps,
        "strict_neg_first_other_traps": strict_first_other_traps,
        "strict_neg_first_productive": strict_first_productive,
        "strict_neg_first_2cycle_trap_rate": round(strict_first_trap_rate, 4),
        "strict_neg_first_mean_steps_to_event": round(statistics.mean(strict_first_steps), 4),
        "strict_neg_restart_total_attempts": strict_total_attempts,
        "strict_neg_restart_total_2cycle_traps": strict_total_2cycles,
        "strict_neg_all_runs_2cycle_trap_rate": round(strict_all_runs_2cycle_rate, 4),
        "strict_neg_restart_mean_steps": round(strict_total_mean, 4),
        "strict_neg_restart_median_steps": round(strict_total_median, 4),
        "strict_neg_restart_ratio_theory_neg": round(strict_total_mean / th_neg, 4),
        "esc2_solved": esc2_solved,
        "esc2_mean_steps": round(esc2_mean, 4),
        "esc2_median_steps": round(esc2_median, 4),
        "esc2_ratio_theory_neg": round(esc2_mean / th_neg, 4),
        "esc2_total_escapes": esc2_escapes,
        "esc2_fruitless_aborts": esc2_aborts,
        "esc2_fruitless_4_6_cycles": esc2_f46,
        "esc6_solved": esc6_solved,
        "esc6_mean_steps": round(esc6_mean, 4),
        "esc6_median_steps": round(esc6_median, 4),
        "esc6_ratio_theory_neg": round(esc6_mean / th_neg, 4),
        "esc6_total_escapes": esc6_escapes,
        "esc6_fruitless_aborts": esc6_aborts,
        "confirm_instances": N_CONFIRM,
        "confirm_strict_2cycle_traps": confirm_strict_2cycle,
        "confirm_strict_2cycle_trap_rate": round(confirm_strict_trap_rate, 4),
        "confirm_strict_productive": confirm_strict_productive,
        "confirm_esc6_solved": confirm_esc6_solved,
        "confirm_esc6_mean_steps": round(confirm_esc6_mean, 4),
        "confirm_esc6_ratio_theory_neg": round(confirm_esc6_mean / th_neg, 4),
        "strict_within_15pct": strict_within_15pct,
        "strict_trap_lt_5pct": strict_trap_lt_5pct,
        "hypothesis_verdict": "SUPPORTED" if hypothesis_supported else "REFUTED",
        "violations": violations,
        "ok": (
            violations == 0
            and std_solved == N_INSTANCES
            and strict_solved == N_INSTANCES
            and esc2_solved == N_INSTANCES
            and esc6_solved == N_INSTANCES
            and confirm_esc6_solved == N_CONFIRM
        ),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
