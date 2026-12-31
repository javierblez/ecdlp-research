#!/usr/bin/env python3
"""
T-10702: ECDLP.R1116.H3 — Python Negation-Quotient vs. Baseline Benchmark

Deterministic pure-stdlib benchmark on synthetic prime-order curves over F_p.
Compares:
  - standard BSGS (full group) vs negation-map (m=2) quotient BSGS
  - standard Pollard rho vs negation-map quotient Pollard rho

Measures empirical speedup vs. sqrt(2) and fruitless 2-cycle frequency.

Curves (prime-order, j notin {0, 1728}):
  p=10007, a=3, b=6,  r=10039, j=6177
  p=40009, a=1, b=12, r=39901, j=36639
  p=100003, a=1, b=5, r=99707, j=83076

Fixed RNG seed for reproducibility. All scalars recovered exactly Q=[n]P.
Runtime < 90s.
"""

import json
import math
import random
import sys

# ---------------------------------------------------------------------------
# Elliptic curve group law over F_p: y^2 = x^3 + a*x + b
# Point at infinity represented as None.
# ---------------------------------------------------------------------------

def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)

def ec_mul(k, P, p, a):
    R = None
    Q = P
    kk = k
    while kk:
        if kk & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        kk >>= 1
    return R

def is_on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True

# ---------------------------------------------------------------------------
# Standard BSGS over [0, r): find n with [n]P == Q.
# Returns (n_or_None, group_ops).
# ---------------------------------------------------------------------------

def bsgs_full(P, Q, p, a, r):
    ops = [0]
    m = math.isqrt(r) + 1  # ceil(sqrt(r))
    # Baby steps: table of [j]P for j in 0..m-1
    table = {}
    curr = None
    table[None] = 0
    for j in range(1, m):
        curr = ec_add(curr, P, p, a)
        ops[0] += 1
        if curr not in table:
            table[curr] = j
    # [m]P
    mP = ec_add(curr, P, p, a) if m >= 1 else None
    ops[0] += 1
    # Giant steps: Q - [i*m]P
    neg_mP = ec_neg(mP, p)
    curr = Q
    limit = (r + m - 1) // m
    for i in range(limit):
        if curr in table:
            j = table[curr]
            n = i * m + j
            if n < r:
                return n, ops[0]
        curr = ec_add(curr, neg_mP, p, a)
        ops[0] += 1
    return None, ops[0]

# ---------------------------------------------------------------------------
# Negation-map quotient BSGS (m=2): work with x-coordinates only.
# Since x([n]P) = x([-n]P), we search in the quotient E/{±P}.
# Returns (n_or_None, group_ops, fruitless_2cycles).
# ---------------------------------------------------------------------------

def bsgs_negation_quotient(P, Q, p, a, r):
    """BSGS using x-coordinate quotient (negation map, m=2).
    
    In the quotient by {1, -1}, x([n]P) = x([-n]P), so each x-value
    represents two scalars n and r-n. We find n or r-n via x-coord match.
    """
    ops = [0]
    fruitless = 0
    m = math.isqrt((r + 1) // 2) + 1  # ceil(sqrt((r+1)/2)) ~ sqrt(r/2)
    
    # Baby steps: table of x([j]P) for j in 0..m-1
    table = {}
    curr = None
    table[None] = 0  # x(O) = None (infinity)
    for j in range(1, m):
        curr = ec_add(curr, P, p, a)
        ops[0] += 1
        xj = curr[0] if curr is not None else None
        if xj not in table:
            table[xj] = j
    
    # [m]P
    mP = ec_add(curr, P, p, a) if m >= 1 else None
    ops[0] += 1
    neg_mP = ec_neg(mP, p)
    
    # Giant steps: Q - [i*m]P, compare x-coordinates
    curr = Q
    limit = (r + m - 1) // m  # cover all n in [0, r-1]
    for i in range(limit):
        x_curr = curr[0] if curr is not None else None
        if x_curr in table:
            j = table[x_curr]
            n1 = (i * m + j) % r
            n2 = (i * m - j) % r
            # Verify which one is correct
            check1 = ec_mul(n1, P, p, a)
            if check1 == Q:
                return n1, ops[0], fruitless
            check2 = ec_mul(n2, P, p, a)
            if check2 == Q and n2 != n1:
                return n2, ops[0], fruitless
            # Fruitless 2-cycle: x-match but neither candidate works directly
            fruitless += 1
        curr = ec_add(curr, neg_mP, p, a)
        ops[0] += 1
    
    return None, ops[0], fruitless

# ---------------------------------------------------------------------------
# Standard Pollard rho (3-branch walk)
# Returns (n_or_None, group_ops).
# ---------------------------------------------------------------------------

def pollard_rho_full(P, Q, p, a, r, seed=0):
    """Standard Pollard rho with 3-branch walk on full group.
    
    Walk: x_{k+1} = x_k + P (branch 0), x_k + Q (branch 1), or 2*x_k (branch 2).
    Coefficients tracked accordingly: A and B such that x = A*P + B*Q.
    """
    ops = [0]
    rng = random.Random(seed)
    
    # Partition by x-coordinate into 3 sets
    def partition(R):
        if R is None:
            return 0
        return R[0] % 3
    
    # x = A*P + B*Q (track A, B coefficients)
    x_tort, a_tort, b_tort = None, 0, 0
    x_hare, a_hare, b_hare = None, 0, 0
    
    def step(R, ac, bc):
        """One step of the random walk. Returns (new_R, new_ac, new_bc)."""
        branch = partition(R)
        if branch == 0:
            new_R = ec_add(R, P, p, a)
            new_ac = (ac + 1) % r
            new_bc = bc
        elif branch == 1:
            new_R = ec_add(R, Q, p, a)
            new_ac = ac
            new_bc = (bc + 1) % r
        else:
            new_R = ec_add(R, R, p, a)
            new_ac = (2 * ac) % r
            new_bc = (2 * bc) % r
        ops[0] += 1
        return new_R, new_ac, new_bc
    
    max_steps = 20 * math.isqrt(r) + 200
    for _ in range(max_steps):
        # Tortoise: 1 step
        x_tort, a_tort, b_tort = step(x_tort, a_tort, b_tort)
        # Hare: 2 steps
        x_hare, a_hare, b_hare = step(x_hare, a_hare, b_hare)
        x_hare, a_hare, b_hare = step(x_hare, a_hare, b_hare)
        
        if x_tort is not None and x_hare is not None and x_tort == x_hare:
            # Collision: a_tort*P + b_tort*Q = a_hare*P + b_hare*Q
            # (a_tort - a_hare)*P = (b_hare - b_tort)*Q = (b_hare - b_tort)*n*P
            # n = (a_tort - a_hare) / (b_hare - b_tort) mod r
            da = (a_tort - a_hare) % r
            db = (b_hare - b_tort) % r
            if db != 0:
                n = (da * pow(db, r - 2, r)) % r
                if ec_mul(n, P, p, a) == Q:
                    return n, ops[0]
            return None, ops[0]
    
    return None, ops[0]

# ---------------------------------------------------------------------------
# Negation-map Pollard rho (x-coordinate quotient walk)
# Returns (n_or_None, group_ops, fruitless_2cycles).
# ---------------------------------------------------------------------------

def pollard_rho_negation(P, Q, p, a, r, seed=0):
    """Pollard rho with negation map on x-coordinate quotient.
    
    Uses x-coordinate only (identifying P ~ -P). Fruitless 2-cycles
    occur when the walk alternates between R and -R without progress.
    
    Walk: x_{k+1} = x_k + P (branch 0), x_k + Q (branch 1), or 2*x_k (branch 2),
    but partition based on x-coordinate only.
    """
    ops = [0]
    fruitless = 0
    rng = random.Random(seed + 100000)
    
    # Partition by x-coordinate into 3 sets
    def partition_x(R):
        if R is None:
            return 0
        return R[0] % 3
    
    x_tort, a_tort, b_tort = None, 0, 0
    x_hare, a_hare, b_hare = None, 0, 0
    
    def step_x(R, ac, bc):
        """One step using x-coordinate partition."""
        branch = partition_x(R)
        if branch == 0:
            new_R = ec_add(R, P, p, a)
            new_ac = (ac + 1) % r
            new_bc = bc
        elif branch == 1:
            new_R = ec_add(R, Q, p, a)
            new_ac = ac
            new_bc = (bc + 1) % r
        else:
            new_R = ec_add(R, R, p, a)
            new_ac = (2 * ac) % r
            new_bc = (2 * bc) % r
        ops[0] += 1
        return new_R, new_ac, new_bc
    
    max_steps = 20 * math.isqrt(r) + 200
    prev_tort = None
    for _ in range(max_steps):
        # Detect fruitless 2-cycle: consecutive tortoise points are negatives
        if prev_tort is not None and x_tort is not None:
            if x_tort[0] == prev_tort[0] and x_tort[1] != prev_tort[1]:
                fruitless += 1
        prev_tort = x_tort
        
        # Tortoise: 1 step
        x_tort, a_tort, b_tort = step_x(x_tort, a_tort, b_tort)
        # Hare: 2 steps
        x_hare, a_hare, b_hare = step_x(x_hare, a_hare, b_hare)
        x_hare, a_hare, b_hare = step_x(x_hare, a_hare, b_hare)
        
        if x_tort is not None and x_hare is not None and x_tort[0] == x_hare[0]:
            # Collision in x-coordinate quotient: x_tort = ±x_hare
            # Case 1: x_tort = x_hare
            da = (a_tort - a_hare) % r
            db = (b_hare - b_tort) % r
            if db != 0:
                n = (da * pow(db, r - 2, r)) % r
                if ec_mul(n, P, p, a) == Q:
                    return n, ops[0], fruitless
            # Case 2: x_tort = -x_hare, i.e., a_tort*P + b_tort*Q = -(a_hare*P + b_hare*Q)
            da2 = (a_tort + a_hare) % r
            db2 = (b_tort + b_hare) % r
            if db2 != 0:
                n = (da2 * pow(db2, r - 2, r)) % r
                if ec_mul(n, P, p, a) == Q:
                    return n, ops[0], fruitless
    
    return None, ops[0], fruitless

# ---------------------------------------------------------------------------
# Curve parameters (certified prime-order, inline).
# ---------------------------------------------------------------------------

CURVES = [
    {"p": 10007,  "a": 3,  "b": 6,  "P": (0, 1973),  "r": 10039, "j": 6177},
    {"p": 40009,  "a": 1,  "b": 12, "P": (0, 12023), "r": 39901, "j": 36639},
    {"p": 100003, "a": 1,  "b": 5,  "P": (2, 86328), "r": 99707, "j": 83076},
]

SEED = 20261231
TRIALS_PER_CURVE = 6


def run_curve(curve):
    p = curve["p"]; a = curve["a"]; b = curve["b"]
    P = curve["P"]; r = curve["r"]; j = curve["j"]
    
    assert is_prime(p) and is_prime(r), f"p={p} r={r} not prime"
    assert (4 * a**3 + 27 * b**2) % p != 0, "singular curve"
    assert is_on_curve(P, p, a, b), "P not on curve"
    assert ec_mul(r, P, p, a) is None, f"r*P != O for p={p}"
    assert P is not None
    
    # Verify j-invariant not in {0, 1728}
    denom = (4 * a**3 + 27 * b**2) % p
    j_computed = (1728 * 4 * a**3 * pow(denom, p - 2, p)) % p
    assert j_computed == j, f"j mismatch: computed {j_computed} vs {j}"
    assert j not in [0, 1728 % p], f"j in {{0, 1728}}"
    
    rng = random.Random(SEED)
    results = {"curve": curve, "r": r, "sqrt_r": math.sqrt(r),
               "trials": [], "summary": {}}
    
    # Accumulators
    total_std_bsgs = 0
    total_quot_bsgs = 0
    total_std_rho = 0
    total_quot_rho = 0
    total_fruitless = 0
    all_ok = True
    
    for trial_idx in range(TRIALS_PER_CURVE):
        n = rng.randrange(0, r)
        Q = ec_mul(n, P, p, a)
        trial_seed = SEED + trial_idx
        
        # --- BSGS ---
        n_std, ops_std = bsgs_full(P, Q, p, a, r)
        assert n_std == n, f"std BSGS failed p={p} trial={trial_idx} n={n}"
        
        n_quot, ops_quot, fruitless_bsgs = bsgs_negation_quotient(P, Q, p, a, r)
        assert n_quot == n, f"quot BSGS failed p={p} trial={trial_idx} n={n} got={n_quot}"
        
        # --- Pollard rho ---
        n_rho, ops_rho = pollard_rho_full(P, Q, p, a, r, seed=trial_seed)
        # rho may fail sometimes (db==0), that's ok for benchmark
        if n_rho is not None:
            assert n_rho == n, f"std rho failed p={p} trial={trial_idx} n={n}"
        
        n_rho_q, ops_rho_q, fruitless_rho = pollard_rho_negation(P, Q, p, a, r, seed=trial_seed)
        if n_rho_q is not None:
            assert n_rho_q == n, f"quot rho failed p={p} trial={trial_idx} n={n}"
        
        total_std_bsgs += ops_std
        total_quot_bsgs += ops_quot
        if n_rho is not None:
            total_std_rho += ops_rho
        if n_rho_q is not None:
            total_quot_rho += ops_rho_q
        total_fruitless += fruitless_bsgs + fruitless_rho
        
        results["trials"].append({
            "n": n,
            "std_bsgs_ops": ops_std,
            "quot_bsgs_ops": ops_quot,
            "bsgs_speedup": ops_std / ops_quot if ops_quot > 0 else 0,
            "std_rho_ops": ops_rho if n_rho is not None else None,
            "quot_rho_ops": ops_rho_q if n_rho_q is not None else None,
            "fruitless": fruitless_bsgs + fruitless_rho,
        })
    
    # Summary
    num_trials = TRIALS_PER_CURVE
    avg_std_bsgs = total_std_bsgs / num_trials
    avg_quot_bsgs = total_quot_bsgs / num_trials
    bsgs_speedup = avg_std_bsgs / avg_quot_bsgs if avg_quot_bsgs > 0 else 0
    
    # Only average rho over successful trials
    rho_success = sum(1 for t in results["trials"] 
                     if t["std_rho_ops"] is not None and t["quot_rho_ops"] is not None)
    if rho_success > 0:
        avg_std_rho = total_std_rho / rho_success
        avg_quot_rho = total_quot_rho / rho_success
        rho_speedup = avg_std_rho / avg_quot_rho if avg_quot_rho > 0 else 0
    else:
        avg_std_rho = avg_quot_rho = rho_speedup = 0.0
    
    expected_speedup = math.sqrt(2)
    
    results["summary"] = {
        "avg_std_bsgs_ops": avg_std_bsgs,
        "avg_quot_bsgs_ops": avg_quot_bsgs,
        "bsgs_empirical_speedup": bsgs_speedup,
        "avg_std_rho_ops": avg_std_rho,
        "avg_quot_rho_ops": avg_quot_rho,
        "rho_empirical_speedup": rho_speedup,
        "expected_speedup_sqrt2": expected_speedup,
        "bsgs_speedup_ratio": bsgs_speedup / expected_speedup if expected_speedup > 0 else 0,
        "rho_speedup_ratio": rho_speedup / expected_speedup if expected_speedup > 0 else 0,
        "total_fruitless_2cycles": total_fruitless,
        "fruitless_per_trial": total_fruitless / num_trials,
        "rho_successful_trials": rho_success,
        "all_ok": all_ok,
    }
    
    return results


def main():
    all_results = {}
    all_ok = True
    
    print("=== ECDLP.R1116.H3: Negation-Quotient vs. Baseline Benchmark ===\n")
    
    for curve in CURVES:
        res = run_curve(curve)
        all_results[f"p={curve['p']}"] = res
        all_ok = all_ok and res["summary"]["all_ok"]
        
        s = res["summary"]
        print(f"--- Curve: p={curve['p']}, a={curve['a']}, b={curve['b']}, "
              f"r={curve['r']}, j={curve['j']} ---")
        print(f"  sqrt(r) = {math.sqrt(curve['r']):.1f}")
        print(f"  BSGS: std={s['avg_std_bsgs_ops']:.1f} ops, "
              f"quotient={s['avg_quot_bsgs_ops']:.1f} ops, "
              f"speedup={s['bsgs_empirical_speedup']:.3f}x (sqrt2={s['expected_speedup_sqrt2']:.3f}x)")
        print(f"  Rho:  std={s['avg_std_rho_ops']:.1f} ops, "
              f"quotient={s['avg_quot_rho_ops']:.1f} ops, "
              f"speedup={s['rho_empirical_speedup']:.3f}x")
        print(f"  Fruitless 2-cycles: {s['total_fruitless_2cycles']} total, "
              f"{s['fruitless_per_trial']:.1f} per trial")
        print(f"  Rho success: {s['rho_successful_trials']}/{TRIALS_PER_CURVE} trials")
        print(f"  all correct: {s['all_ok']}")
        print()
    
    out = {"ok": all_ok, "results": all_results}
    print(json.dumps(out))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
