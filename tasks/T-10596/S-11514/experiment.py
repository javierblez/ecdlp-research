#!/usr/bin/env python3
"""
Experiment for T-10596: Fruitless 2-cycle escape and sqrt(2) speedup
of negation-map 16-adding Pollard rho walks on prime-order E(F_p).
"""

import math
import random
import json
from dataclasses import dataclass
from typing import List, Tuple, Optional, Dict
from enum import Enum

# ============================================================
# Curve parameters
# ============================================================

CURVES = [
    {
        "name": "E1",
        "p": 4001,
        "a": 1,
        "b": 27,
        "r": 4019,
        "Px": 1,
        "Py": 921,
    },
    {
        "name": "E2",
        "p": 10007,
        "a": 1,
        "b": 28,
        "r": 9851,
        "Px": 2,
        "Py": 4582,
    },
    {
        "name": "E3",
        "p": 20011,
        "a": 1,
        "b": 36,
        "r": 19927,
        "Px": 0,
        "Py": 6,
    },
]

S = 16  # number of precomputed steps
N_TRIALS = 300  # trials per curve per walk

# ============================================================
# Elliptic curve arithmetic
# ============================================================

@dataclass(frozen=True)
class Point:
    x: int
    y: int
    is_infinity: bool = False

    def __eq__(self, other):
        if not isinstance(other, Point):
            return False
        if self.is_infinity and other.is_infinity:
            return True
        if self.is_infinity or other.is_infinity:
            return False
        return self.x == other.x and self.y == other.y

    def __hash__(self):
        if self.is_infinity:
            return hash(("inf",))
        return hash((self.x, self.y))

    def negate(self, p: int) -> "Point":
        if self.is_infinity:
            return self
        return Point(self.x, (-self.y) % p)

    def is_canonical(self, p: int) -> bool:
        if self.is_infinity:
            return True
        return self.y <= (p - 1) // 2

    def canonical(self, p: int) -> "Point":
        if self.is_infinity:
            return self
        if self.is_canonical(p):
            return self
        return self.negate(p)

    def canonical_with_sign(self, p: int) -> Tuple["Point", int]:
        """Returns (canonical_point, sign) where sign = 1 if no negation, -1 if negated"""
        if self.is_infinity:
            return self, 1
        if self.is_canonical(p):
            return self, 1
        return self.negate(p), -1


INFINITY = Point(0, 0, True)


def mod_inv(a: int, p: int) -> int:
    return pow(a, p - 2, p)


def point_add(P: Point, Q: Point, a: int, p: int) -> Point:
    if P.is_infinity:
        return Q
    if Q.is_infinity:
        return P
    if P.x == Q.x and (P.y + Q.y) % p == 0:
        return INFINITY

    if P.x == Q.x and P.y == Q.y:
        # point doubling
        if P.y == 0:
            return INFINITY
        lam = ((3 * P.x * P.x + a) * mod_inv(2 * P.y, p)) % p
    else:
        lam = ((Q.y - P.y) * mod_inv(Q.x - P.x, p)) % p

    x3 = (lam * lam - P.x - Q.x) % p
    y3 = (lam * (P.x - x3) - P.y) % p
    return Point(x3, y3)


def scalar_mul(k: int, P: Point, a: int, p: int) -> Point:
    result = INFINITY
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(result, addend, a, p)
        addend = point_add(addend, addend, a, p)
        k >>= 1
    return result


def point_on_curve(P: Point, a: int, b: int, p: int) -> bool:
    if P.is_infinity:
        return True
    lhs = (P.y * P.y) % p
    rhs = (P.x * P.x * P.x + a * P.x + b) % p
    return lhs == rhs


# ============================================================
# Walk implementations
# ============================================================

@dataclass
class WalkState:
    point: Point
    a: int  # coefficient for P
    b: int  # coefficient for Q


class WalkResult(Enum):
    SUCCESS = "success"
    FRUITLESS_2CYCLE = "fruitless_2cycle"
    DB_ZERO = "db_zero"
    MAX_STEPS = "max_steps"


def precompute_steps(P: Point, Q: Point, a: int, p: int, r: int, seed: int) -> List[Tuple[Point, int, int]]:
    """Generate S random steps R_i = alpha_i * P + beta_i * Q"""
    rng = random.Random(seed)
    steps = []
    for _ in range(S):
        alpha = rng.randrange(0, r)
        beta = rng.randrange(0, r)
        R = point_add(scalar_mul(alpha, P, a, p), scalar_mul(beta, Q, a, p), a, p)
        steps.append((R, alpha, beta))
    return steps


def hash_index(x: int) -> int:
    return x % S


def run_walk_A(P: Point, Q: Point, a: int, p: int, r: int, steps: List[Tuple[Point, int, int]], 
               target_k: int, max_steps: int = None) -> Tuple[int, WalkResult, Optional[int]]:
    """
    Walk A: Standard 16-adding walk without negation.
    X -> X + R_{x(X) mod 16}
    Returns (collision_time, result_type, recovered_k)
    Collision time = step index when first repeat occurs (mu + lambda).
    """
    if max_steps is None:
        max_steps = int(10 * math.sqrt(math.pi * r / 2)) + 1000
    
    state = WalkState(INFINITY, 0, 0)
    visited = {}  # point -> (step, a, b)
    step = 0
    
    while step < max_steps:
        if state.point in visited:
            prev_step, prev_a, prev_b = visited[state.point]
            T_coll = step  # Total steps until first repeat (mu + lambda)
            da = (state.a - prev_a) % r
            db = (prev_b - state.b) % r
            if db != 0:
                k_recovered = (da * mod_inv(db, r)) % r
                if scalar_mul(k_recovered, P, a, p) == Q:
                    return T_coll, WalkResult.SUCCESS, k_recovered
                else:
                    return T_coll, WalkResult.FRUITLESS_2CYCLE, k_recovered
            return T_coll, WalkResult.DB_ZERO, None
        
        visited[state.point] = (step, state.a, state.b)
        
        # Next step
        idx = hash_index(state.point.x) if not state.point.is_infinity else 0
        R, alpha, beta = steps[idx]
        state.point = point_add(state.point, R, a, p)
        state.a = (state.a + alpha) % r
        state.b = (state.b + beta) % r
        step += 1
    
    return max_steps, WalkResult.MAX_STEPS, None


def run_walk_B(P: Point, Q: Point, a: int, p: int, r: int, steps: List[Tuple[Point, int, int]], 
               target_k: int, max_steps: int = None) -> Tuple[int, WalkResult, Optional[int], bool]:
    """
    Walk B: Naive negation-map 16-adding walk.
    X -> canon(X + R_{x(X) mod 16})
    When canonicalizing, if point is negated, coefficients must also be negated.
    Returns (collision_time, result_type, recovered_k, is_2cycle_trap)
    Collision time = step index when first repeat occurs (mu + lambda).
    """
    if max_steps is None:
        max_steps = int(10 * math.sqrt(math.pi * r / 4)) + 1000
    
    state = WalkState(INFINITY, 0, 0)
    visited = {}  # canonical point -> (step, a, b)
    step = 0
    
    while step < max_steps:
        canon_point = state.point.canonical(p)
        
        if canon_point in visited:
            prev_step, prev_a, prev_b = visited[canon_point]
            T_coll = step  # Total steps until first repeat (mu + lambda)
            da = (state.a - prev_a) % r
            db = (prev_b - state.b) % r
            
            if db != 0:
                k_recovered = (da * mod_inv(db, r)) % r
                if scalar_mul(k_recovered, P, a, p) == Q:
                    # Check if it's a fruitless 2-cycle (wrong k but valid dlog)
                    is_fruitless = (k_recovered != target_k)
                    return T_coll, WalkResult.FRUITLESS_2CYCLE if is_fruitless else WalkResult.SUCCESS, k_recovered, is_fruitless
                else:
                    return T_coll, WalkResult.FRUITLESS_2CYCLE, k_recovered, True
            return T_coll, WalkResult.DB_ZERO, None, False
        
        visited[canon_point] = (step, state.a, state.b)
        
        # Next step
        idx = hash_index(canon_point.x) if not canon_point.is_infinity else 0
        R, alpha, beta = steps[idx]
        next_point = point_add(state.point, R, a, p)
        
        # Canonicalize with sign tracking
        canon_next, sign = next_point.canonical_with_sign(p)
        state.point = canon_next
        if sign == -1:
            # Point was negated, so coefficients must be negated
            state.a = (-state.a - alpha) % r
            state.b = (-state.b - beta) % r
        else:
            state.a = (state.a + alpha) % r
            state.b = (state.b + beta) % r
        
        step += 1
    
    return max_steps, WalkResult.MAX_STEPS, None, False


def run_walk_C(P: Point, Q: Point, a: int, p: int, r: int, steps: List[Tuple[Point, int, int]], 
               target_k: int, max_steps: int = None) -> Tuple[int, WalkResult, Optional[int], int]:
    """
    Walk C: 2-cycle-escaped negation-map 16-adding walk.
    If y(X + R_i) > (p-1)/2 and x(canon(X + R_i)) mod 16 == i:
        take canon(2X) instead
    Else:
        take canon(X + R_i)
    In both cases, track coefficients correctly with sign.
    Returns (collision_time, result_type, recovered_k, escaped_count)
    Collision time = step index when first repeat occurs (mu + lambda).
    """
    if max_steps is None:
        max_steps = int(10 * math.sqrt(math.pi * r / 4)) + 1000
    
    state = WalkState(INFINITY, 0, 0)
    visited = {}  # canonical point -> (step, a, b)
    step = 0
    escaped = 0
    
    while step < max_steps:
        canon_point = state.point.canonical(p)
        
        if canon_point in visited:
            prev_step, prev_a, prev_b = visited[canon_point]
            T_coll = step  # Total steps until first repeat (mu + lambda)
            da = (state.a - prev_a) % r
            db = (prev_b - state.b) % r
            
            if db != 0:
                k_recovered = (da * mod_inv(db, r)) % r
                if scalar_mul(k_recovered, P, a, p) == Q:
                    return T_coll, WalkResult.SUCCESS, k_recovered, escaped
                else:
                    return T_coll, WalkResult.FRUITLESS_2CYCLE, k_recovered, escaped
            return T_coll, WalkResult.DB_ZERO, None, escaped
        
        visited[canon_point] = (step, state.a, state.b)
        
        # Next step with 2-cycle escape
        idx = hash_index(canon_point.x) if not canon_point.is_infinity else 0
        R, alpha, beta = steps[idx]
        next_point = point_add(state.point, R, a, p)
        
        # Check for 2-cycle condition
        # y(X + R_i) > (p-1)/2 means next_point.y > (p-1)/2 (before canon)
        # and x(canon(X + R_i)) mod 16 == i
        canon_next = next_point.canonical(p)
        cond1 = next_point.y > (p - 1) // 2
        cond2 = (canon_next.x % S) == idx if not canon_next.is_infinity else False
        
        if cond1 and cond2:
            # 2-cycle escape: take canon(2X)
            escaped += 1
            double_point = point_add(state.point, state.point, a, p)
            canon_double, sign = double_point.canonical_with_sign(p)
            state.point = canon_double
            if sign == -1:
                state.a = (-state.a * 2) % r
                state.b = (-state.b * 2) % r
            else:
                state.a = (state.a * 2) % r
                state.b = (state.b * 2) % r
        else:
            canon_next, sign = next_point.canonical_with_sign(p)
            state.point = canon_next
            if sign == -1:
                state.a = (-state.a - alpha) % r
                state.b = (-state.b - beta) % r
            else:
                state.a = (state.a + alpha) % r
                state.b = (state.b + beta) % r
        
        step += 1
    
    return max_steps, WalkResult.MAX_STEPS, None, escaped


# ============================================================
# Experiment runner
# ============================================================

def run_experiment(curve: Dict, trial_seeds: List[int]) -> Dict:
    """Run all three walks for a single curve across all trials."""
    p = curve["p"]
    a = curve["a"]
    b = curve["b"]
    r = curve["r"]
    P = Point(curve["Px"], curve["Py"])
    
    results = {
        "A": {"times": [], "outcomes": [], "recovered_k": []},
        "B": {"times": [], "outcomes": [], "recovered_k": [], "fruitless_2cycle": 0},
        "C": {"times": [], "outcomes": [], "recovered_k": [], "escaped": 0},
    }
    
    for trial_idx, seed in enumerate(trial_seeds):
        # Generate random k in [2, r-2]
        rng = random.Random(seed)
        target_k = rng.randrange(2, r - 1)
        Q = scalar_mul(target_k, P, a, p)
        
        # Precompute steps (same for all three walks in this trial)
        steps = precompute_steps(P, Q, a, p, r, seed + 1000000)
        
        # Walk A
        T_A, outcome_A, k_A = run_walk_A(P, Q, a, p, r, steps, target_k)
        results["A"]["times"].append(T_A)
        results["A"]["outcomes"].append(outcome_A)
        results["A"]["recovered_k"].append(k_A)
        
        # Walk B
        T_B, outcome_B, k_B, fruitless = run_walk_B(P, Q, a, p, r, steps, target_k)
        results["B"]["times"].append(T_B)
        results["B"]["outcomes"].append(outcome_B)
        results["B"]["recovered_k"].append(k_B)
        if fruitless:
            results["B"]["fruitless_2cycle"] += 1
        
        # Walk C
        T_C, outcome_C, k_C, escaped = run_walk_C(P, Q, a, p, r, steps, target_k)
        results["C"]["times"].append(T_C)
        results["C"]["outcomes"].append(outcome_C)
        results["C"]["recovered_k"].append(k_C)
        results["C"]["escaped"] += escaped
    
    return results


def compute_stats(times: List[int]) -> Dict:
    """Compute mean, std error, etc."""
    n = len(times)
    if n == 0:
        return {"mean": 0, "std": 0, "stderr": 0, "n": 0}
    mean = sum(times) / n
    if n > 1:
        variance = sum((t - mean) ** 2 for t in times) / (n - 1)
        std = math.sqrt(variance)
        stderr = std / math.sqrt(n)
    else:
        std = 0
        stderr = 0
    return {"mean": mean, "std": std, "stderr": stderr, "n": n}


def main():
    print("=" * 70)
    print("T-10596 Experiment: Fruitless 2-cycle escape and sqrt(2) speedup")
    print("=" * 70)
    
    # Fixed seeds for reproducibility
    base_seed = 20261231
    all_results = {}
    
    for curve in CURVES:
        print(f"\n--- Curve {curve['name']}: p={curve['p']}, r={curve['r']} ---")
        
        # Verify curve order and point
        P = Point(curve["Px"], curve["Py"])
        a = curve["a"]
        b = curve["b"]
        p = curve["p"]
        r = curve["r"]
        
        print(f"  Verifying P on curve: {point_on_curve(P, a, b, p)}")
        print(f"  Verifying order r*P = O: {scalar_mul(r, P, a, p) == INFINITY}")
        print(f"  Verifying (r-1)*P != O: {scalar_mul(r-1, P, a, p) != INFINITY}")
        
        # Generate trial seeds
        trial_seeds = [base_seed + curve["r"] * 1000 + i for i in range(N_TRIALS)]
        
        results = run_experiment(curve, trial_seeds)
        all_results[curve["name"]] = results
        
        # Compute statistics
        for walk_name in ["A", "B", "C"]:
            res = results[walk_name]
            stats = compute_stats(res["times"])
            res["stats"] = stats
            
            # Count outcomes
            success_count = sum(1 for o in res["outcomes"] if o == WalkResult.SUCCESS)
            fruitless_count = sum(1 for o in res["outcomes"] if o == WalkResult.FRUITLESS_2CYCLE)
            db_zero_count = sum(1 for o in res["outcomes"] if o == WalkResult.DB_ZERO)
            max_steps_count = sum(1 for o in res["outcomes"] if o == WalkResult.MAX_STEPS)
            
            total = len(res["outcomes"])
            recovery_rate = success_count / total * 100
            failure_rate = (fruitless_count + db_zero_count + max_steps_count) / total * 100
            
            print(f"  Walk {walk_name}: mean T = {stats['mean']:.2f} ± {stats['stderr']:.2f}")
            print(f"    Success: {success_count}/{total} ({recovery_rate:.1f}%), "
                  f"Fruitless: {fruitless_count}, DB=0: {db_zero_count}, MaxSteps: {max_steps_count}")
            print(f"    Failure rate: {failure_rate:.1f}%")
            
            if walk_name == "B":
                print(f"    Fruitless 2-cycle (wrong k): {res['fruitless_2cycle']}")
            if walk_name == "C":
                print(f"    Total escapes: {res['escaped']}, avg per trial: {res['escaped']/total:.3f}")
    
    # Final analysis
    print("\n" + "=" * 70)
    print("HYPOTHESIS EVALUATION")
    print("=" * 70)
    
    clause_results = {1: [], 2: [], 3: []}
    
    for curve in CURVES:
        name = curve["name"]
        r = curve["r"]
        res = all_results[name]
        
        print(f"\n--- {name} (r={r}) ---")
        
        # Expected collision times
        E_A = math.sqrt(math.pi * r / 2)
        E_BC = math.sqrt(math.pi * r / 4)
        
        stats_A = res["A"]["stats"]
        stats_B = res["B"]["stats"]
        stats_C = res["C"]["stats"]
        
        mu_A = stats_A["mean"] / E_A
        mu_B = stats_B["mean"] / E_BC
        mu_C = stats_C["mean"] / E_BC
        speedup = stats_A["mean"] / stats_C["mean"] if stats_C["mean"] > 0 else 0
        
        print(f"  E[T_A] = sqrt(pi*r/2) = {E_A:.2f}")
        print(f"  E[T_B,C] = sqrt(pi*r/4) = {E_BC:.2f}")
        print(f"  mu_A = {mu_A:.4f}, mu_B = {mu_B:.4f}, mu_C = {mu_C:.4f}")
        print(f"  Speedup T_A/T_C = {speedup:.4f}")
        
        # Recovery rates
        total_A = len(res["A"]["outcomes"])
        total_B = len(res["B"]["outcomes"])
        total_C = len(res["C"]["outcomes"])
        
        success_A = sum(1 for o in res["A"]["outcomes"] if o == WalkResult.SUCCESS)
        success_B = sum(1 for o in res["B"]["outcomes"] if o == WalkResult.SUCCESS)
        success_C = sum(1 for o in res["C"]["outcomes"] if o == WalkResult.SUCCESS)
        
        fruitless_B = sum(1 for o in res["B"]["outcomes"] if o == WalkResult.FRUITLESS_2CYCLE)
        db_zero_B = sum(1 for o in res["B"]["outcomes"] if o == WalkResult.DB_ZERO)
        max_steps_B = sum(1 for o in res["B"]["outcomes"] if o == WalkResult.MAX_STEPS)
        
        failure_rate_B = (fruitless_B + db_zero_B + max_steps_B) / total_B
        fruitless_rate_B = res["B"]["fruitless_2cycle"] / success_B if success_B > 0 else 0
        
        rec_A = success_A / total_A
        rec_B = success_B / total_B
        rec_C = success_C / total_C
        
        print(f"  Recovery A: {rec_A:.1%}, B: {rec_B:.1%}, C: {rec_C:.1%}")
        print(f"  Walk B failure rate (1-recovery): {failure_rate_B:.1%}")
        print(f"  Walk B fruitless 2-cycle rate (among success): {fruitless_rate_B:.1%}")
        
        # Hypothesis clauses
        # Clause (1): "naive negation-map walk (B) suffers a fruitless-cycle failure rate exceeding 80%"
        # This likely means overall failure rate > 80%
        c1 = failure_rate_B > 0.80
        # Clause (2): "2-cycle-escaped negation-map walk (C) recovers the exact discrete logarithm k in at least 95% of trials"
        c2 = rec_C >= 0.95
        # Clause (3): mu_C in [0.95, 1.15] AND speedup in [1.25, 1.55]
        c3a = 0.95 <= mu_C <= 1.15
        c3b = 1.25 <= speedup <= 1.55
        c3 = c3a and c3b
        
        clause_results[1].append(c1)
        clause_results[2].append(c2)
        clause_results[3].append(c3)
        
        print(f"\n  Clause (1): B failure rate > 80% ? {c1} ({failure_rate_B:.1%})")
        print(f"  Clause (2): C recovery >= 95% ? {c2} ({rec_C:.1%})")
        print(f"  Clause (3): mu_C in [0.95, 1.15] ? {c3a} ({mu_C:.4f})")
        print(f"  Clause (3): speedup in [1.25, 1.55] ? {c3b} ({speedup:.4f})")
        print(f"  Clause (3) overall: {c3}")
    
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    for clause_num in [1, 2, 3]:
        supported = all(clause_results[clause_num])
        print(f"Clause ({clause_num}): {'SUPPORTED' if supported else 'REFUTED'} on all curves")
        for i, curve in enumerate(CURVES):
            print(f"  {curve['name']}: {'PASS' if clause_results[clause_num][i] else 'FAIL'}")
    
    # Save results
    output = {
        "curves": [c["name"] for c in CURVES],
        "N_trials": N_TRIALS,
        "S": S,
        "results": {},
    }
    
    for curve in CURVES:
        name = curve["name"]
        res = all_results[name]
        total_A = len(res["A"]["outcomes"])
        total_B = len(res["B"]["outcomes"])
        total_C = len(res["C"]["outcomes"])
        success_A = sum(1 for o in res["A"]["outcomes"] if o == WalkResult.SUCCESS)
        success_B = sum(1 for o in res["B"]["outcomes"] if o == WalkResult.SUCCESS)
        success_C = sum(1 for o in res["C"]["outcomes"] if o == WalkResult.SUCCESS)
        fruitless_B = sum(1 for o in res["B"]["outcomes"] if o == WalkResult.FRUITLESS_2CYCLE)
        db_zero_B = sum(1 for o in res["B"]["outcomes"] if o == WalkResult.DB_ZERO)
        max_steps_B = sum(1 for o in res["B"]["outcomes"] if o == WalkResult.MAX_STEPS)
        failure_rate_B = (fruitless_B + db_zero_B + max_steps_B) / total_B
        
        output["results"][name] = {
            "A": {
                "mean_T": res["A"]["stats"]["mean"],
                "stderr_T": res["A"]["stats"]["stderr"],
                "recovery_rate": success_A / total_A,
                "mu": res["A"]["stats"]["mean"] / math.sqrt(math.pi * curve["r"] / 2),
            },
            "B": {
                "mean_T": res["B"]["stats"]["mean"],
                "stderr_T": res["B"]["stats"]["stderr"],
                "recovery_rate": success_B / total_B,
                "failure_rate": failure_rate_B,
                "fruitless_2cycle_rate": res["B"]["fruitless_2cycle"] / success_B if success_B > 0 else 0,
                "mu": res["B"]["stats"]["mean"] / math.sqrt(math.pi * curve["r"] / 4),
            },
            "C": {
                "mean_T": res["C"]["stats"]["mean"],
                "stderr_T": res["C"]["stats"]["stderr"],
                "recovery_rate": success_C / total_C,
                "mu": res["C"]["stats"]["mean"] / math.sqrt(math.pi * curve["r"] / 4),
                "speedup": res["A"]["stats"]["mean"] / res["C"]["stats"]["mean"] if res["C"]["stats"]["mean"] > 0 else 0,
                "total_escapes": res["C"]["escaped"],
            },
        }
    
    with open("results.json", "w") as f:
        json.dump(output, f, indent=2)
    
    print("\nResults saved to results.json")
    return all_results


if __name__ == "__main__":
    main()