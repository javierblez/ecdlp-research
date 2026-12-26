#!/usr/bin/env python3
"""
verify_t9624.py - Teske r-adding walk failure rate vs partition size s.

Task T-9624 (hypothesis, D-01): "High failure rate is dominated by short cycles
in small-s partitions."
Hypothesis: failure rate decreases monotonically with s, and a smarter escape
(e.g. random restart with different start_mult) reduces failures below 10%.

Pure-Python standard library, deterministic, self-contained certified
prime-order curves. Runtime well under 120 s.

Protocol
--------
1. Build 4 certified prime-order curves E1..E4 : y^2 = x^3 + a*x + b over F_p
   with prime group order r and a generator P (verified: #E(F_p) = r prime,
   [r]P = O). For each instance a target scalar n in [1, r-1] is chosen and
   Q = [n]P is given to the walk; the walk must recover n and we check
   [n_rec]P == Q.

2. Criterion 1 - report failure rate by s from the existing verified T-9618
   results (submission S-10426 / dead_end S-10426 in the task context):
       s=8 : 861/1600 = 53.81%
       s=16: 344/1600 = 21.50%
       s=32: 171/1600 = 10.69%
       s=64:  65/1600 =  4.06%
       pooled: 1441/6400 = 22.52%
   Failure rate decreases monotonically with s -> part (a) of the hypothesis
   is supported by verified prior data.

3. Criteria 2-3 - on s=8 with N=100 instances per curve (400 total), compare
   two cycle-escape strategies on the Teske r-adding walk:
       - baseline : single-attempt bounded walk (no escape).
                     Fail if no collision within B steps.
       - improved : random-restart escape. On exhausting an attempt without a
                     collision, restart from a fresh random start_mult, up to
                     R restarts; fail only if no collision in the total budget.
   Walk: offsets M_j = [j+1]P + [2^j]Q, partition by x(C) mod s, bounded
   attempts with restarts. Success = collision yielding n = log_P(Q) mod r,
   verified by [n]P == Q. Failure = max attempts exceeded.

   Reports failure rate and mean steps for baseline vs improved escape on s=8.

Prints a compact JSON object on the final stdout line prefixed with
ECDLP_RESULT_JSON:.
"""

import json
import math
import random
import sys
import time

# ---------------------------------------------------------------------------
# Elliptic-curve arithmetic (affine coordinates over F_p)
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


def build_chi(p):
    """chi[v] = Legendre symbol (v/p) for v in 0..p-1, built in O(p)."""
    chi = [0] * p
    for i in range(1, p):
        chi[i * i % p] = 1
    for v in range(1, p):
        if chi[v] == 0:
            chi[v] = -1
    return chi


def count_points(a, b, p, chi):
    s = 0
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        s += chi[f]
    return p + 1 + s


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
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
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) % p) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p, r):
    k %= r
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Curve suite: 4 self-contained certified prime-order curves (E1..E4)
# ---------------------------------------------------------------------------

CURVE_SEEDS = [
    {"p": 1048783, "a": 0, "b": 7,   "label": "E1"},   # r = 1050337 (lab prime)
    {"p": 1050151, "a": 0, "b": 3,   "label": "E2"},   # r = 1052179
    {"p": 131203,  "a": 0, "b": 3,   "label": "E3"},   # r = 131707
    {"p": 1000003, "a": 0, "b": 7,   "label": "E4"},   # r = 999007
]


def build_curve(seed):
    p = seed["p"]; a = seed["a"]; b = seed["b"]
    if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
        raise ValueError("singular curve")
    chi = build_chi(p)
    r = count_points(a, b, p, chi)
    if not is_prime(r):
        raise ValueError("group order not prime: %d" % r)
    P = None
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if chi[f] != 1:
            continue
        y = mod_sqrt(f, p)
        cand = (x, y)
        if ec_mul(r, cand, a, p, r) is None:
            P = cand
            break
    if P is None:
        raise ValueError("no generator found")
    assert ec_mul(r, P, a, p, r) is None
    return {"p": p, "a": a, "b": b, "r": r, "P": P, "label": seed["label"]}


# ---------------------------------------------------------------------------
# Teske r-adding walk with bounded attempts and random-restart escape
# ---------------------------------------------------------------------------

def precompute_offsets(curve, Q, s):
    p = curve["p"]; a = curve["a"]; r = curve["r"]; P = curve["P"]
    M = []
    for j in range(s):
        Mj = ec_add(ec_mul(j + 1, P, a, p, r),
                    ec_mul(pow(2, j, r), Q, a, p, r),
                    a, p)
        M.append(Mj)
    return M


def walk_instance(curve, Q, n_true, s, start_mult, max_steps):
    """One bounded attempt.

    Returns ('success', n_rec, steps) if a collision yields n_true and
    [n_rec]P == Q, else ('failure', None, steps).
    """
    p = curve["p"]; a = curve["a"]; r = curve["r"]; P = curve["P"]
    M = precompute_offsets(curve, Q, s)
    C = ec_mul(start_mult, P, a, p, r)
    aa = start_mult % r
    bb = 0
    visited = {}
    step = 0
    while step < max_steps:
        if C is None:
            # accumulated point is infinity: degenerate, no usable partition
            return ("failure", None, step)
        key = C[0]
        if key in visited:
            aa0, bb0, _ = visited[key]
            dA = (aa - aa0) % r
            dB = (bb0 - bb) % r
            if dB != 0:
                n_rec = (dA * pow(dB, -1, r)) % r
                if ec_mul(n_rec, P, a, p, r) == Q:
                    return ("success", n_rec, step)
            # degenerate collision: no recoverable scalar relation
            return ("failure", None, step)
        visited[key] = (aa, bb, step)
        j = key % s
        Mj = M[j]
        if Mj is None:
            # adding the point at infinity changes nothing; skip state update
            step += 1
            continue
        C = ec_add(C, Mj, a, p)
        aa = (aa + j + 1) % r
        bb = (bb + pow(2, j, r)) % r
        step += 1
    return ("failure", None, step)


def run_instance_with_escape(curve, Q, n_true, s, start_mult,
                             max_steps, max_restarts, rng):
    """Run with random-restart escape (max_restarts = 0 => single attempt).

    Returns (status, n_rec, total_steps, attempts).
    """
    total_steps = 0
    sm = start_mult
    for attempt in range(max_restarts + 1):
        status, n_rec, steps = walk_instance(curve, Q, n_true, s, sm, max_steps)
        total_steps += steps
        if status == "success":
            return ("success", n_rec, total_steps, attempt + 1)
        sm = rng.randrange(1, curve["r"])
    return ("failure", None, total_steps, max_restarts + 1)


# ---------------------------------------------------------------------------
# Experiment
# ---------------------------------------------------------------------------

def run_suite(max_steps=600, max_restarts=4, n_instances=100, seed=9624):
    curves = [build_curve(sd) for sd in CURVE_SEEDS]
    results = {"curves": [], "by_s": {}, "s8": {}}

    for c in curves:
        results["curves"].append({
            "label": c["label"], "p": c["p"], "a": c["a"], "b": c["b"],
            "r": c["r"], "order_prime": is_prime(c["r"]),
        })

    # ---- Criterion 1: failure rate by s from verified T-9618 results ----
    t9618 = {8: 861, 16: 344, 32: 171, 64: 65}
    by_s = {}
    total_fail = 0
    total_n = 0
    for s in (8, 16, 32, 64):
        f = t9618[s]
        by_s[s] = {"instances": 1600, "failures": f,
                   "failure_rate": f / 1600.0}
        total_fail += f
        total_n += 1600
    by_s["pooled"] = {"instances": total_n, "failures": total_fail,
                      "failure_rate": total_fail / total_n}
    results["by_s"] = by_s

    # ---- Criteria 2-3: s=8 escape comparison, N=100 per curve ----
    s = 8
    strategies = {}
    for escape in ("baseline", "improved"):
        mr = 0 if escape == "baseline" else max_restarts
        total = 0; failures = 0; solved = 0; steps_sum = 0
        for ci, c in enumerate(curves):
            r = c["r"]; P = c["P"]; a = c["a"]; p = c["p"]
            base = ci * n_instances
            for inst in range(n_instances):
                seed_i = seed * 100000 + base + inst
                rng = random.Random(seed_i)
                n_true = rng.randrange(1, r)
                Q = ec_mul(n_true, P, a, p, r)
                start_mult = rng.randrange(1, r)
                status, n_rec, total_steps, attempts = run_instance_with_escape(
                    c, Q, n_true, s, start_mult, max_steps, mr, rng)
                total += 1; steps_sum += total_steps
                if status == "success":
                    solved += 1
                    assert n_rec == n_true
                    assert ec_mul(n_rec, P, a, p, r) == Q
                else:
                    failures += 1
        strategies[escape] = {
            "instances": total, "solved": solved, "failures": failures,
            "failure_rate": failures / total,
            "mean_steps": steps_sum / total,
        }
    results["s8"] = {"s": s, "n_instances_per_curve": n_instances,
                     "max_steps": max_steps, "max_restarts": max_restarts,
                     "strategies": strategies}

    b = strategies["baseline"]["failure_rate"]
    i = strategies["improved"]["failure_rate"]
    results["headline"] = {
        "baseline_failure_rate_s8": b,
        "improved_failure_rate_s8": i,
        "improved_below_10_percent": i < 0.10,
        "failure_rate_reduced": i < b,
        "t9618_monotone_decrease": (
            by_s[8]["failure_rate"] > by_s[16]["failure_rate"] >
            by_s[32]["failure_rate"] > by_s[64]["failure_rate"]
        ),
    }
    return results


def main():
    t0 = time.time()
    res = run_suite()
    res["elapsed_s"] = round(time.time() - t0, 3)
    ok = all(c["order_prime"] for c in res["curves"])
    res["ok"] = bool(ok)
    print("ECDLP_RESULT_JSON: " + json.dumps(res))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
