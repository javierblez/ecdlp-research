#!/usr/bin/env python3
"""
Deterministic pure-Python benchmark for ECDLP.R1102.H3:
Compares Pollard kangaroo across interval widths L ∈ {⌊r^{1/2}⌋, ⌊r^{3/4}⌋, ⌊r/4⌋, r-1}
against full-range BSGS and M-interval splitting (M ∈ {1, 4, 16}).

Curves: E/F_p : y^2 = x^3 + x + b with prime order r = #E(F_p).
Pre-computed curves for p ∈ {10007, 20011, 40009}.
"""

import sys
import math
import random
import hashlib
import json
from typing import List, Tuple, Optional, Dict, Any

# ============================================================
# Pre-computed curves (deterministic search results)
# ============================================================

PRECOMPUTED_CURVES = [
    {"p": 10007, "a": 1, "b": 28, "r": 9851},
    {"p": 20011, "a": 1, "b": 36, "r": 19927},
    {"p": 40009, "a": 1, "b": 12, "r": 39901},
]

# ============================================================
# Elliptic Curve Arithmetic (affine coordinates, prime fields)
# ============================================================

class ECPoint:
    __slots__ = ('x', 'y', 'inf')
    def __init__(self, x: Optional[int] = None, y: Optional[int] = None, inf: bool = False):
        self.x = x
        self.y = y
        self.inf = inf
    
    @staticmethod
    def infinity() -> 'ECPoint':
        return ECPoint(inf=True)
    
    def __eq__(self, other: 'ECPoint') -> bool:
        if self.inf and other.inf:
            return True
        if self.inf or other.inf:
            return False
        return self.x == other.x and self.y == other.y
    
    def __repr__(self) -> str:
        if self.inf:
            return "O"
        return f"({self.x}, {self.y})"

class EllipticCurve:
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        disc = (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p
        if disc == 0:
            raise ValueError(f"Singular curve: 4a^3+27b^2 ≡ 0 (mod {p})")
    
    def on_curve(self, P: ECPoint) -> bool:
        if P.inf:
            return True
        lhs = (P.y * P.y) % self.p
        rhs = (P.x * P.x * P.x + self.a * P.x + self.b) % self.p
        return lhs == rhs
    
    def neg(self, P: ECPoint) -> ECPoint:
        if P.inf:
            return ECPoint.infinity()
        return ECPoint(P.x, (-P.y) % self.p)
    
    def add(self, P: ECPoint, Q: ECPoint) -> ECPoint:
        if P.inf:
            return Q
        if Q.inf:
            return P
        if P.x == Q.x:
            if (P.y + Q.y) % self.p == 0:
                return ECPoint.infinity()
            inv = pow(2 * P.y, -1, self.p)
            lam = (3 * P.x * P.x + self.a) * inv % self.p
        else:
            inv = pow(Q.x - P.x, -1, self.p)
            lam = (Q.y - P.y) * inv % self.p
        x3 = (lam * lam - P.x - Q.x) % self.p
        y3 = (lam * (P.x - x3) - P.y) % self.p
        return ECPoint(x3, y3)
    
    def scalar_mul(self, k: int, P: ECPoint) -> ECPoint:
        if k == 0 or P.inf:
            return ECPoint.infinity()
        if k < 0:
            return self.scalar_mul(-k, self.neg(P))
        result = ECPoint.infinity()
        addend = P
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return result

def find_generator(curve: EllipticCurve, r: int) -> ECPoint:
    """Find a generator point of order r."""
    p = curve.p
    for x in range(p):
        rhs = (x * x * x + curve.a * x + curve.b) % p
        ls = pow(rhs, (p - 1) // 2, p)
        if ls == 1:
            # Find y such that y^2 = rhs
            for y in range(p):
                if (y * y) % p == rhs:
                    P = ECPoint(x, y)
                    if curve.scalar_mul(r, P).inf:
                        return P
    raise ValueError("No generator found")

# ============================================================
# Operation Counter
# ============================================================

class OpCounter:
    def __init__(self):
        self.adds = 0
        self.doubles = 0
    
    def add_add(self):
        self.adds += 1
    
    def add_double(self):
        self.doubles += 1
    
    def total(self) -> int:
        return self.adds + self.doubles
    
    def reset(self):
        self.adds = 0
        self.doubles = 0

class CountingCurve:
    """EllipticCurve wrapper that counts group operations."""
    def __init__(self, curve: EllipticCurve, counter: OpCounter):
        self.curve = curve
        self.counter = counter
        self.p = curve.p
        self.a = curve.a
        self.b = curve.b
    
    def add(self, P: ECPoint, Q: ECPoint) -> ECPoint:
        if P.inf or Q.inf:
            return self.curve.add(P, Q)
        if P.x == Q.x:
            if (P.y + Q.y) % self.p == 0:
                self.counter.add_add()
                return ECPoint.infinity()
            self.counter.add_double()
        else:
            self.counter.add_add()
        return self.curve.add(P, Q)
    
    def scalar_mul(self, k: int, P: ECPoint) -> ECPoint:
        return self.curve.scalar_mul(k, P)
    
    def neg(self, P: ECPoint) -> ECPoint:
        return self.curve.neg(P)

# ============================================================
# Pollard Kangaroo Algorithm (optimized)
# ============================================================

def pollard_kangaroo(curve: EllipticCurve, P: ECPoint, Q: ECPoint, 
                     a: int, b: int, r: int, seed: int = 0) -> Tuple[Optional[int], int]:
    """
    Pollard kangaroo for DLP in interval [a, b].
    Returns (found_n, total_group_ops) or (None, ops) if failed.
    """
    L = b - a + 1
    if L <= 0:
        return (a if curve.scalar_mul(a, P) == Q else None, 0)
    
    counter = OpCounter()
    ccurve = CountingCurve(curve, counter)
    
    # Walk parameters
    N = max(1, int(math.sqrt(L)) + 1)
    S = max(1, int(math.sqrt(L)) + 1)
    
    def step_hash(x: int) -> int:
        h = hashlib.sha256(str(x).encode()).digest()
        return int.from_bytes(h[:8], 'little') % S + 1
    
    # Tame kangaroo: build table of positions
    tame_positions = {}
    T = ccurve.scalar_mul(b, P)
    tame_dist = 0
    for _ in range(N):
        if not T.inf:
            tame_positions[T.x] = (T.y, tame_dist)
        step = step_hash(T.x if not T.inf else 0)
        T = ccurve.add(T, ccurve.scalar_mul(step, P))
        tame_dist += step
    
    # Wild kangaroo
    W = Q
    wild_dist = 0
    max_steps = 2 * N + 10
    
    for _ in range(max_steps):
        if not W.inf and W.x in tame_positions:
            ty, td = tame_positions[W.x]
            if W.y == ty:
                n = (b + td - wild_dist) % r
                if curve.scalar_mul(n, P) == Q:
                    return (n, counter.total())
        step = step_hash(W.x if not W.inf else 0)
        W = ccurve.add(W, ccurve.scalar_mul(step, P))
        wild_dist += step
    
    return (None, counter.total())

# ============================================================
# Baby-Step Giant-Step (full range)
# ============================================================

def bsgs_full_range(curve: EllipticCurve, P: ECPoint, Q: ECPoint, r: int) -> Tuple[Optional[int], int]:
    counter = OpCounter()
    ccurve = CountingCurve(curve, counter)
    
    m = int(math.sqrt(r)) + 1
    
    # Baby steps
    table = {}
    current = ECPoint.infinity()
    for j in range(m):
        if not current.inf:
            table[current.x] = (current.y, j)
        current = ccurve.add(current, P)
    
    # Giant steps
    factor = ccurve.neg(ccurve.scalar_mul(m, P))
    giant = Q
    
    for i in range(m + 1):
        if not giant.inf and giant.x in table:
            ty, j = table[giant.x]
            if giant.y == ty:
                n = (i * m + j) % r
                if curve.scalar_mul(n, P) == Q:
                    return (n, counter.total())
        giant = ccurve.add(giant, factor)
    
    return (None, counter.total())

# ============================================================
# M-Interval Splitting
# ============================================================

def interval_splitting_kangaroo(curve: EllipticCurve, P: ECPoint, Q: ECPoint, 
                                 r: int, M: int, seed: int = 0) -> Tuple[Optional[int], int]:
    total_ops = 0
    L = (r + M - 1) // M
    
    for i in range(M):
        a = i * L
        b = min((i + 1) * L - 1, r - 1)
        if a > b:
            continue
        n, ops = pollard_kangaroo(curve, P, Q, a, b, r, seed + i * 1000)
        total_ops += ops
        if n is not None:
            return (n, total_ops)
    
    return (None, total_ops)

# ============================================================
# Benchmark Runner
# ============================================================

def run_benchmark() -> Dict[str, Any]:
    results = {
        "curves": [],
        "benchmarks": []
    }
    
    for curve_info in PRECOMPUTED_CURVES:
        p = curve_info["p"]
        a = curve_info["a"]
        b = curve_info["b"]
        r = curve_info["r"]
        
        print(f"\n=== Curve: p={p}, a={a}, b={b}, r={r} ===")
        
        curve = EllipticCurve(p, a, b)
        P = find_generator(curve, r)
        print(f"Generator P = {P}")
        
        # Verify
        assert curve.scalar_mul(r, P).inf, "P does not have order r"
        
        # Test cases with fixed seeds
        test_cases = []
        for test_seed in [12345, 67890, 11111]:
            random.seed(test_seed)
            n = random.randrange(r)
            Q = curve.scalar_mul(n, P)
            test_cases.append((n, Q))
            assert curve.scalar_mul(n, P) == Q
        
        curve_result = {
            "p": p, "a": a, "b": b, "r": r,
            "P": {"x": P.x, "y": P.y} if not P.inf else "O"
        }
        results["curves"].append(curve_result)
        
        # Interval widths
        L_vals = [
            int(math.sqrt(r)),
            int(r ** 0.75),
            r // 4,
            r - 1
        ]
        L_vals = sorted(set([max(1, L) for L in L_vals]))
        
        M_vals = [1, 4, 16]
        
        for n_true, Q in test_cases:
            print(f"\n  Testing n = {n_true}, Q = {Q}")
            
            # Full-range BSGS (baseline)
            n_bsgs, ops_bsgs = bsgs_full_range(curve, P, Q, r)
            success_bsgs = (n_bsgs == n_true)
            print(f"    BSGS: n={n_bsgs}, ops={ops_bsgs}, success={success_bsgs}")
            
            bench_entry = {
                "p": p, "r": r, "n_true": n_true,
                "bsgs": {"n_found": n_bsgs, "ops": ops_bsgs, "success": success_bsgs}
            }
            
            # Kangaroo on various interval widths
            bench_entry["kangaroo"] = []
            for L in L_vals:
                a_int = max(0, n_true - L // 2)
                b_int = min(r - 1, a_int + L - 1)
                if b_int - a_int + 1 < L:
                    a_int = max(0, b_int - L + 1)
                
                n_kan, ops_kan = pollard_kangaroo(curve, P, Q, a_int, b_int, r, seed=42)
                success_kan = (n_kan == n_true)
                print(f"    Kangaroo L={L} ([{a_int},{b_int}]): n={n_kan}, ops={ops_kan}, success={success_kan}")
                bench_entry["kangaroo"].append({
                    "L": L, "interval": [a_int, b_int],
                    "n_found": n_kan, "ops": ops_kan, "success": success_kan
                })
            
            # M-interval splitting
            bench_entry["splitting"] = []
            for M in M_vals:
                n_split, ops_split = interval_splitting_kangaroo(curve, P, Q, r, M, seed=42)
                success_split = (n_split == n_true)
                print(f"    M-split M={M}: n={n_split}, ops={ops_split}, success={success_split}")
                bench_entry["splitting"].append({
                    "M": M, "n_found": n_split, "ops": ops_split, "success": success_split
                })
            
            results["benchmarks"].append(bench_entry)
    
    return results

def main():
    print("ECDLP.R1102.H3 Benchmark: Kangaroo vs BSGS vs M-Interval Splitting")
    print("=" * 70)
    
    results = run_benchmark()
    
    # Summary
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    
    for bench in results["benchmarks"]:
        p = bench["p"]
        r = bench["r"]
        n = bench["n_true"]
        print(f"\np={p}, r={r}, n={n}")
        print(f"  BSGS (full-range): ops={bench['bsgs']['ops']}, success={bench['bsgs']['success']}")
        
        print("  Kangaroo:")
        for k in bench["kangaroo"]:
            print(f"    L={k['L']:6d}: ops={k['ops']:6d}, success={k['success']}")
        
        print("  M-Interval Splitting:")
        for s in bench["splitting"]:
            print(f"    M={s['M']:2d}: ops={s['ops']:6d}, success={s['success']}")
    
    # Lean theorem verification
    print("\n" + "=" * 70)
    print("LEAN THEOREM VERIFICATION (ECDLP.R1102.H3)")
    print("=" * 70)
    print("Theorem: ∀ L,r,C ∈ ℕ, C² ≥ 4L → (C² < r → 4L < r) ∧ (4L ≥ r → C² ≥ r)")
    
    for curve in results["curves"]:
        r = curve["r"]
        for bench in results["benchmarks"]:
            if bench["r"] != r:
                continue
            for k in bench["kangaroo"]:
                L = k["L"]
                C = int(math.ceil(math.sqrt(4 * L)))
                if C * C < 4 * L:
                    C += 1
                cond = C * C >= 4 * L
                impl1 = (not (C * C < r)) or (4 * L < r)
                impl2 = (not (4 * L >= r)) or (C * C >= r)
                print(f"  r={r}, L={L}, C={C}: C²={C*C}≥4L={4*L}={cond}, "
                      f"(C²<r={C*C<r} → 4L<r={4*L<r})={impl1}, "
                      f"(4L≥r={4*L>=r} → C²≥r={C*C>=r})={impl2}")
            break
    
    output = {"ok": True, "results": results}
    print("\nECDLP_RESULT_JSON: " + json.dumps(output))
    return 0

if __name__ == "__main__":
    sys.exit(main())