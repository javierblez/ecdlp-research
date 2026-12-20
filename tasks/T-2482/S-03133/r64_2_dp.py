#!/usr/bin/env python3
"""
T-2482 (R64.2): Exact small-r rational DP for threshold k-of-m multi-target generic games.
Pure Python stdlib (fractions.Fraction, itertools, math, json).
"""
import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction


def r64_1_bound(r, m, k, t):
    """Exact R64.1 closed-form upper bound: (sum_{d=0}^k C(M, d)) / r^k with M = C(t+m+1, 2)."""
    M = math.comb(t + m + 1, 2)
    num = sum(math.comb(M, d) for d in range(k + 1))
    return Fraction(num, r ** k)


def terminal_win_count(secrets, m, k):
    """Exact max over k-subsets J and guesses g of |{n in secrets : n_J == g}|."""
    if not secrets:
        return 0
    best = 0
    for J in itertools.combinations(range(m), k):
        counts = defaultdict(int)
        for n in secrets:
            key = tuple(n[j] for j in J)
            counts[key] += 1
        mx = max(counts.values())
        if mx > best:
            best = mx
    return best


def eval_form(form, n, r):
    """Evaluate affine linear form (a, b_1, ..., b_m) at secret n = (n_1, ..., n_m) mod r."""
    val = form[0]
    for b, nj in zip(form[1:], n):
        val += b * nj
    return val % r


def partition_by_forms(secrets, forms, r):
    """Partition secrets by the equality pattern (canonical handle tuple) of forms."""
    buckets = defaultdict(list)
    for n in secrets:
        seen = {}
        pattern = []
        nxt = 0
        for f in forms:
            v = eval_form(f, n, r)
            if v not in seen:
                seen[v] = nxt
                nxt += 1
            pattern.append(seen[v])
        buckets[tuple(pattern)].append(n)
    return list(buckets.values())


def all_linear_forms(r, m):
    """All affine linear forms (a, b_1, ..., b_m) in (Z/rZ)^(m+1)."""
    return list(itertools.product(range(r), repeat=m + 1))


def exact_adaptive_dp(r, m, k, t):
    """
    Exact adaptive GGM optimal success probability P_opt(r, m, k, t) as a Fraction.
    Initial known group elements: P -> (1, 0, ..., 0) and Q_j -> (0, ..., 1_j, ..., 0).
    At each of t steps, adversary adaptively chooses any affine linear form
    L(n) = a + sum b_j n_j not yet queried and observes its equality relations
    with all previously queried elements.
    """
    init_forms = [(1,) + (0,) * m] + [
        (0,) + tuple(1 if i == j else 0 for i in range(m)) for j in range(m)
    ]
    all_secrets = list(itertools.product(range(r), repeat=m))
    init_buckets = partition_by_forms(all_secrets, init_forms, r)
    if t == 0:
        wins = sum(terminal_win_count(b, m, k) for b in init_buckets)
        return Fraction(wins, r ** m)

    candidates = [f for f in all_linear_forms(r, m) if f not in set(init_forms)]
    memo = {}

    def solve(secrets_tuple, queried_tuple, rem):
        if len(secrets_tuple) <= 1:
            return len(secrets_tuple)
        if rem == 0:
            return terminal_win_count(secrets_tuple, m, k)
        # Early stop if all secrets already agree on some k-subset
        tw = terminal_win_count(secrets_tuple, m, k)
        if tw == len(secrets_tuple):
            return tw
        state = (secrets_tuple, queried_tuple, rem)
        if state in memo:
            return memo[state]

        qset = set(queried_tuple)
        best = tw
        # Precompute existing form values for each secret in secrets_tuple
        # Group existing forms that are identical on secrets_tuple
        n_sec = len(secrets_tuple)
        q_vals = [tuple(eval_form(f, n, r) for f in queried_tuple) for n in secrets_tuple]

        for cand in candidates:
            if cand in qset:
                continue
            # Partition secrets_tuple by which existing form(s) cand collides with
            # (or -1 if fresh handle)
            sub_buckets = defaultdict(list)
            for idx, n in enumerate(secrets_tuple):
                cv = eval_form(cand, n, r)
                qv = q_vals[idx]
                hit = -1
                for j, vj in enumerate(qv):
                    if cv == vj:
                        hit = j
                        break
                sub_buckets[hit].append(n)
            if len(sub_buckets) == 1:
                # Non-informative query on this bucket; skip unless rem > 1 (still dominated)
                continue
            new_q = tuple(sorted(queried_tuple + (cand,)))
            total = 0
            for sb in sub_buckets.values():
                total += solve(tuple(sb), new_q, rem - 1)
            if total > best:
                best = total
                if best == n_sec:
                    break
        memo[state] = best
        return best

    init_q = tuple(sorted(init_forms))
    total_wins = 0
    for b in init_buckets:
        total_wins += solve(tuple(b), init_q, t)
    return Fraction(total_wins, r ** m)


def exact_t0_closed_check(r, m, k):
    """Exact t=0 optimal success probability via full enumeration of (Z/rZ)^m."""
    init_forms = [(1,) + (0,) * m] + [
        (0,) + tuple(1 if i == j else 0 for i in range(m)) for j in range(m)
    ]
    all_secrets = list(itertools.product(range(r), repeat=m))
    buckets = partition_by_forms(all_secrets, init_forms, r)
    wins = sum(terminal_win_count(b, m, k) for b in buckets)
    return Fraction(wins, r ** m)


def target_collision_separation(r, m):
    """
    Explicitly separate:
      - E_TG: Q_1 == P (n_1 == 1), a target-generator collision fixing n_1
      - E_TT: Q_1 == Q_2 and Q_1 != P (n_1 == n_2 != 1), a pure target-target collision
      - E_NONE: n_1 != 1, n_2 != 1, n_1 != n_2 (no collision among {P, Q_1, Q_2})
    Compute exact conditional 1-of-m and 2-of-m win probabilities on each event.
    """
    all_secrets = list(itertools.product(range(r), repeat=m))
    e_tg = [n for n in all_secrets if n[0] == 1]
    e_tt = [n for n in all_secrets if n[0] == n[1] and n[0] != 1]
    e_none = [n for n in all_secrets if n[0] != 1 and n[1] != 1 and n[0] != n[1]]

    def cond_probs(bucket):
        sz = len(bucket)
        p1 = Fraction(terminal_win_count(bucket, m, 1), sz)
        p2 = Fraction(terminal_win_count(bucket, m, 2), sz)
        return {"size": sz, "cond_p_1ofm": str(p1), "cond_p_2ofm": str(p2)}

    c_tg = cond_probs(e_tg)
    c_tt = cond_probs(e_tt)
    c_none = cond_probs(e_none)

    # Verify exact closed forms:
    # E_TG: cond_p_1ofm == 1, cond_p_2ofm == 1/r
    # E_TT: cond_p_1ofm == 1/(r-1), cond_p_2ofm == 1/(r-1)
    # E_NONE: cond_p_1ofm == 1/(r-1) if m==2 else max(1/(r-1), 1/r) = 1/(r-1),
    #         cond_p_2ofm == 1/((r-1)*(r-2)) if m==2 else 1/(r*(r-1))
    assert Fraction(c_tg["cond_p_1ofm"]) == Fraction(1, 1)
    assert Fraction(c_tg["cond_p_2ofm"]) == Fraction(1, r)
    assert Fraction(c_tt["cond_p_1ofm"]) == Fraction(1, r - 1)
    assert Fraction(c_tt["cond_p_2ofm"]) == Fraction(1, r - 1)
    assert Fraction(c_tt["cond_p_1ofm"]) < Fraction(c_tg["cond_p_1ofm"])
    assert Fraction(c_tt["cond_p_2ofm"]) > Fraction(c_tg["cond_p_2ofm"])

    return {
        "r": r,
        "m": m,
        "E_TG": c_tg,
        "E_TT": c_tt,
        "E_NONE": c_none,
        "tt_strictly_worse_than_tg_for_k1": True,
        "tt_strictly_better_than_tg_for_k2": True,
    }


def main():
    adaptive_cells = []
    # Adaptive DP cells across r in {3, 5, 7}
    dp_specs = [
        # r=3
        (3, 1, 1, 0), (3, 1, 1, 1), (3, 1, 1, 2),
        (3, 2, 1, 0), (3, 2, 1, 1), (3, 2, 1, 2),
        (3, 2, 2, 0), (3, 2, 2, 1), (3, 2, 2, 2),
        (3, 3, 1, 0), (3, 3, 1, 1),
        (3, 3, 2, 0), (3, 3, 2, 1),
        (3, 3, 3, 0), (3, 3, 3, 1),
        # r=5
        (5, 1, 1, 0), (5, 1, 1, 1), (5, 1, 1, 2),
        (5, 2, 1, 0), (5, 2, 1, 1),
        (5, 2, 2, 0), (5, 2, 2, 1),
        # r=7
        (7, 1, 1, 0), (7, 1, 1, 1), (7, 1, 1, 2),
        (7, 2, 1, 0), (7, 2, 1, 1),
        (7, 2, 2, 0), (7, 2, 2, 1),
    ]
    all_le_bound = True
    for (r, m, k, t) in dp_specs:
        popt = exact_adaptive_dp(r, m, k, t)
        bnd = r64_1_bound(r, m, k, t)
        ok = popt <= bnd
        if not ok:
            all_le_bound = False
        ratio = popt / bnd
        adaptive_cells.append({
            "r": r, "m": m, "k": k, "t": t,
            "P_opt": str(popt),
            "R64_1_bound": str(bnd),
            "tightness_ratio": str(ratio),
            "tightness_float": round(float(ratio), 6),
            "le_bound": ok,
        })

    # Additional t=0 exact cells up to m=4 across r in {3, 5, 7}
    t0_m4_cells = []
    for r in (3, 5, 7):
        for m in (3, 4):
            if r == 7 and m == 4:
                continue  # 7^4 = 2401 is fast too, let's include it!
            for k in range(1, m + 1):
                popt = exact_t0_closed_check(r, m, k)
                bnd = r64_1_bound(r, m, k, 0)
                ok = popt <= bnd
                if not ok:
                    all_le_bound = False
                t0_m4_cells.append({
                    "r": r, "m": m, "k": k, "t": 0,
                    "P_opt": str(popt),
                    "R64_1_bound": str(bnd),
                    "tightness_ratio": str(popt / bnd),
                    "le_bound": ok,
                })
    # Also include r=7, m=4, k=1..4 at t=0 (7^4 = 2401)
    for k in range(1, 5):
        popt = exact_t0_closed_check(7, 4, k)
        bnd = r64_1_bound(7, 4, k, 0)
        ok = popt <= bnd
        if not ok:
            all_le_bound = False
        t0_m4_cells.append({
            "r": 7, "m": 4, "k": k, "t": 0,
            "P_opt": str(popt),
            "R64_1_bound": str(bnd),
            "tightness_ratio": str(popt / bnd),
            "le_bound": ok,
        })

    # Target-target vs target-generator separation
    separations = [
        target_collision_separation(r, m)
        for r in (3, 5, 7)
        for m in (2, 3)
    ]

    compact_cells = [
        [c["r"], c["m"], c["k"], c["t"], c["P_opt"], c["R64_1_bound"], c["tightness_ratio"]]
        for c in adaptive_cells
    ]
    out = {
        "ok": all_le_bound,
        "all_cells_le_r64_1_bound": all_le_bound,
        "adaptive_dp_count": len(adaptive_cells),
        "t0_m3_m4_count": len(t0_m4_cells),
        "separation_count": len(separations),
        "adaptive_highlights": {
            "r3_m2_k2_t1": next(c for c in adaptive_cells if (c["r"], c["m"], c["k"], c["t"]) == (3, 2, 2, 1)),
            "r5_m2_k1_t1": next(c for c in adaptive_cells if (c["r"], c["m"], c["k"], c["t"]) == (5, 2, 1, 1)),
            "r5_m2_k2_t1": next(c for c in adaptive_cells if (c["r"], c["m"], c["k"], c["t"]) == (5, 2, 2, 1)),
            "r7_m2_k1_t1": next(c for c in adaptive_cells if (c["r"], c["m"], c["k"], c["t"]) == (7, 2, 1, 1)),
            "r7_m2_k2_t1": next(c for c in adaptive_cells if (c["r"], c["m"], c["k"], c["t"]) == (7, 2, 2, 1)),
            "r7_m4_k2_t0": next(c for c in t0_m4_cells if (c["r"], c["m"], c["k"], c["t"]) == (7, 4, 2, 0)),
        },
        "separations": separations,
        "adaptive_cells_compact": compact_cells,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
