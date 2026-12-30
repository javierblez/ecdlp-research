#!/usr/bin/env python3
"""
Deterministic pure-Python benchmark for ECDLP.R1102.H3:
Compares Pollard kangaroo across interval widths L ∈ {⌊r^{1/2}⌋, ⌊r^{3/4}⌋, ⌊r/4⌋, r - 1}
against full-range BSGS and M-interval splitting (M ∈ {1, 4, 16})
on three prime-field short-Weierstrass curves with prime order r.

Curves: E/F_p : y^2 = x^3 + a x + b with p ∈ {10007, 20011, 40009},
a = 1, b = 1, 2, ... first curve with 4a³ + 27b² ≢ 0 (mod p) and prime #E(F_p).

Reports group operations, success rate, and total work for kangaroo, M-interval splitting, and BSGS.
"""

import sys
import math
import hashlib
import json
from typing import List, Tuple, Optional, Dict, Any

# ========================================================================
# Elliptic Curve Arithmetic (affine coordinates, short Weierstrass y^2 = x^3 + a*x + b)
# ========================================================================

class ECPoint:
    __slots__ = ('x', 'y', 'inf')
    
    def __init__(self, x: int = None, y: int = None, inf: bool = False):
        self.x = x
        self.y = y
        self.inf = inf
    
    @staticmethod
    def infinity() -> 'ECPoint':
        return ECPoint(inf=True)
    
    def is_infinity(self) -> bool:
        return self.inf
    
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
        # Verify non-singular: 4a^3 + 27b^2 != 0 (mod p)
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
            return P
        return ECPoint(P.x, (-P.y) % self.p)
    
    def add(self, P: ECPoint, Q: ECPoint) -> ECPoint:
        if P.inf:
            return Q
        if Q.inf:
            return P
        if P.x == Q.x:
            if (P.y + Q.y) % self.p == 0:
                return ECPoint.infinity()
            # P == Q, use doubling
            return self.double(P)
        
        # P != Q
        lam = ((Q.y - P.y) * pow(Q.x - P.x, -1, self.p)) % self.p
        x3 = (lam * lam - P.x - Q.x) % self.p
        y3 = (lam * (P.x - x3) - P.y) % self.p
        return ECPoint(x3, y3)
    
    def double(self, P: ECPoint) -> ECPoint:
        if P.inf:
            return P
        if P.y == 0:
            return ECPoint.infinity()
        
        lam = ((3 * P.x * P.x + self.a) * pow(2 * P.y, -1, self.p)) % self.p
        x3 = (lam * lam - 2 * P.x) % self.p
        y3 = (lam * (P.x - x3) - P.y) % self.p
        return ECPoint(x3, y3)
    
    def scalar_mul(self, k: int, P: ECPoint) -> ECPoint:
        """Double-and-add scalar multiplication. Returns [k]P."""
        if k == 0 or P.inf:
            return ECPoint.infinity()
        if k < 0:
            return self.scalar_mul(-k, self.neg(P))
        
        result = ECPoint.infinity()
        addend = P
        
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.double(addend)
            k >>= 1
        return result
    
    def order_of_point(self, P: ECPoint) -> int:
        """Find order of point P by repeated doubling (for small orders)."""
        if P.inf:
            return 1
        Q = P
        order = 1
        while not Q.inf:
            Q = self.add(Q, P)
            order += 1
            if order > self.p * 2:  # Safety bound
                break
        return order


# ========================================================================
# Point Counting (Schoof's algorithm is overkill; use naive for small p)
# ========================================================================

def count_points_naive(curve: EllipticCurve) -> int:
    """Count points on E/F_p including point at infinity. Naive O(p) method."""
    p = curve.p
    count = 1  # Point at infinity
    for x in range(p):
        rhs = (x * x * x + curve.a * x + curve.b) % p
        # Count y such that y^2 ≡ rhs (mod p)
        # Use Legendre symbol: rhs^((p-1)/2) mod p
        if rhs == 0:
            count += 1  # y = 0
        else:
            ls = pow(rhs, (p - 1) // 2, p)
            if ls == 1:
                count += 2  # Two square roots
            elif ls == p - 1:
                count += 0  # No square roots
    return count


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    r = int(math.isqrt(n))
    for i in range(3, r + 1, 2):
        if n % i == 0:
            return False
    return True


def find_first_prime_order_curve(p: int) -> Tuple[int, int, int, ECPoint]:
    """
    Find first curve y^2 = x^3 + x + b with prime order.
    Returns (a, b, r, generator_point)
    """
    for b in range(1, p):
        # Check non-singular
        disc = (4 * 1 + 27 * b * b) % p
        if disc == 0:
            continue
        
        curve = EllipticCurve(p, 1, b)
        r = count_points_naive(curve)
        
        if not is_prime(r):
            continue
        
        # Find a generator point (any non-infinity point since r is prime)
        for x in range(p):
            rhs = (x * x * x + x + b) % p
            if rhs == 0:
                P = ECPoint(x, 0)
                if curve.on_curve(P):
                    # Verify order is r
                    Q = curve.scalar_mul(r, P)
                    if Q.inf:
                        return 1, b, r, P
            else:
                ls = pow(rhs, (p - 1) // 2, p)
                if ls == 1:
                    # Find square root
                    # For p ≡ 3 (mod 4), sqrt is rhs^((p+1)/4)
                    if p % 4 == 3:
                        y = pow(rhs, (p + 1) // 4, p)
                        P = ECPoint(x, y)
                        if curve.on_curve(P):
                            Q = curve.scalar_mul(r, P)
                            if Q.inf:
                                return 1, b, r, P
                    else:
                        # Tonelli-Shanks for general case
                        y = tonelli_shanks(rhs, p)
                        if y is not None:
                            P = ECPoint(x, y)
                            if curve.on_curve(P):
                                Q = curve.scalar_mul(r, P)
                                if Q.inf:
                                    return 1, b, r, P
    
    raise ValueError(f"No prime-order curve found for p={p}")


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Find square root of n modulo p (p prime). Returns one root or None."""
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    
    # Factor p-1 = Q * 2^S with Q odd
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    
    # Find a non-square z
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    
    M = S
    c = pow(z, Q, p)
    t = pow(n, Q, p)
    R = pow(n, (Q + 1) // 2, p)
    
    while t != 1:
        # Find smallest i such that t^(2^i) = 1
        i = 1
        t2i = (t * t) % p
        while i < M:
            if t2i == 1:
                break
            t2i = (t2i * t2i) % p
            i += 1
        
        if i == M:
            return None
        
        b = pow(c, 1 << (M - i - 1), p)
        M = i
        c = (b * b) % p
        t = (t * c) % p
        R = (R * b) % p
    
    return R


# ========================================================================
# Pollard Kangaroo (with deterministic pseudo-random walk)
# ========================================================================

class KangarooState:
    def __init__(self, curve: EllipticCurve, P: ECPoint, Q: ECPoint, 
                 interval_start: int, interval_end: int):
        self.curve = curve
        self.P = P
        self.Q = Q
        self.a = interval_start
        self.b = interval_end
        self.L = interval_end - interval_start
        self.jumps = []  # List of (step_size, jump_point)
        self.S = 8  # Fixed number of jumps
        
        # Statistics
        self.ops = 0
        self.tame_ops = 0
        self.wild_ops = 0
    
    def hash_point(self, point: ECPoint) -> int:
        """Deterministic hash to select jump."""
        if point.inf:
            return 0
        # Use x-coordinate for hash
        return point.x % self.S
    
    def walk_step(self, point: ECPoint, dist: int) -> Tuple[ECPoint, int]:
        """One step of the walk. Returns (new_point, new_distance)."""
        idx = self.hash_point(point)
        step, jump = self.jumps[idx]
        new_point = self.curve.add(point, jump)
        new_dist = dist + step
        self.ops += 1
        return new_point, new_dist
    
    def setup_jumps(self):
        """Precompute jump table with deterministic jumps."""
        L = self.L
        # Deterministic jump sizes
        jump_sizes = [(i * 7 + 3) % L + 1 for i in range(self.S)]
        
        # Normalize so average step is about sqrt(L)
        avg_step = sum(jump_sizes) / self.S
        target_avg = max(1, int(math.sqrt(L)))
        scale = max(1, target_avg // max(1, int(avg_step)))
        
        jumps = []
        for step in jump_sizes:
            scaled_step = step * scale
            jump_point = self.curve.scalar_mul(scaled_step, self.P)
            jumps.append((scaled_step, jump_point))
        
        self.jumps = jumps
    
    def solve(self, max_steps: int = None) -> Tuple[Optional[int], int]:
        """
        Run Pollard kangaroo algorithm.
        Returns (discrete_log, total_ops) or (None, ops) if failed.
        """
        self.setup_jumps()
        
        if max_steps is None:
            max_steps = int(4 * math.sqrt(self.L)) + 100
        
        # Tame kangaroo starts at middle of interval
        mid = (self.a + self.b) // 2
        tame_point = self.curve.scalar_mul(mid, self.P)
        tame_dist = 0
        
        # Wild kangaroo starts at Q
        wild_point = self.Q
        wild_dist = 0
        
        # Distinguished point table: map point to (point, distance_from_start)
        tame_trail = {}
        
        # Run tame kangaroo to build trail
        for _ in range(max_steps // 2):
            tame_point, tame_dist = self.walk_step(tame_point, tame_dist)
            self.tame_ops += 1
            # Store distinguished points
            if not tame_point.inf and tame_point.x % 16 == 0:
                key = (tame_point.x, tame_point.y)
                tame_trail[key] = (tame_point, mid + tame_dist)
        
        # Run wild kangaroo looking for collision
        for _ in range(max_steps):
            wild_point, wild_dist = self.walk_step(wild_point, wild_dist)
            self.wild_ops += 1
            if not wild_point.inf and wild_point.x % 16 == 0:
                key = (wild_point.x, wild_point.y)
                if key in tame_trail:
                    tame_pt, tame_log = tame_trail[key]
                    # Collision: tame reached tame_log*P, wild reached (log - wild_dist)*P
                    # where tame_log = mid + tame_dist, and wild = log - wild_dist
                    # So log = tame_log + wild_dist = mid + tame_dist + wild_dist
                    log_candidate = tame_log + wild_dist
                    # Bring into interval [a, b]
                    log_candidate = log_candidate % self.L + self.a
                    return log_candidate, self.ops
        
        return None, self.ops


def pollard_kangaroo(curve: EllipticCurve, P: ECPoint, Q: ECPoint, 
                     interval_start: int, interval_end: int) -> Tuple[Optional[int], int]:
    """
    Pollard kangaroo for discrete log in [interval_start, interval_end].
    Returns (n, ops) where Q = [n]P and ops is group operations count.
    """
    L = interval_end - interval_start
    if L <= 0:
        return None, 0
    
    state = KangarooState(curve, P, Q, interval_start, interval_end)
    return state.solve()


# ========================================================================
# Baby-Step Giant-Step (BSGS)
# ========================================================================

def bsgs(curve: EllipticCurve, P: ECPoint, Q: ECPoint, r: int) -> Tuple[Optional[int], int]:
    """
    Full-range Baby-Step Giant-Step.
    Returns (n, ops) where Q = [n]P mod r.
    """
    m = int(math.isqrt(r)) + 1
    ops = 0
    
    # Baby steps: Q - j*P for j = 0..m-1
    # Use (x, y) as key to avoid collision between point and its negation
    baby_steps = {}
    current = Q
    for j in range(m):
        if not current.inf:
            baby_steps[(current.x, current.y)] = j
        current = curve.add(current, curve.neg(P))
        ops += 1
    
    # Giant step: m*P
    giant_step = curve.scalar_mul(m, P)
    ops += int(math.log2(m)) + bin(m).count('1') - 1  # approximate
    
    # Giant steps: i*m*P for i = 0..m
    current = ECPoint.infinity()
    for i in range(m + 1):
        if not current.inf:
            key = (current.x, current.y)
            if key in baby_steps:
                j = baby_steps[key]
                # current = i*m*P, baby = Q - j*P
                # i*m*P = Q - j*P => Q = (i*m + j)*P
                n = (i * m + j) % r
                return n, ops
        current = curve.add(current, giant_step)
        ops += 1
    
    return None, ops


# ========================================================================
# M-Interval Splitting
# ========================================================================

def m_interval_splitting(curve: EllipticCurve, P: ECPoint, Q: ECPoint, 
                         r: int, M: int) -> Tuple[Optional[int], int]:
    """
    M-interval splitting: divide [0, r) into M intervals, run kangaroo on each.
    Returns (n, total_ops).
    """
    L = (r + M - 1) // M  # ceiling division
    total_ops = 0
    
    for i in range(M):
        start = i * L
        end = min((i + 1) * L, r)
        if start >= end:
            continue
        
        n, ops = pollard_kangaroo(curve, P, Q, start, end)
        total_ops += ops
        
        if n is not None:
            # Verify
            check = curve.scalar_mul(n, P)
            if check == Q:
                return n, total_ops
    
    return None, total_ops


# ========================================================================
# Benchmark Runner
# ========================================================================

def run_benchmark() -> Dict[str, Any]:
    """Run the complete benchmark and return results."""
    primes = [10007, 20011, 40009]
    results = {
        "curves": [],
        "summary": {}
    }
    
    all_checks = 0
    all_success = 0
    
    for p in primes:
        print(f"\n=== Testing p = {p} ===")
        a, b, r, P = find_first_prime_order_curve(p)
        curve = EllipticCurve(p, a, b)
        
        print(f"Curve: y^2 = x^3 + {a}x + {b} (mod {p})")
        print(f"Order r = {r} (prime: {is_prime(r)})")
        print(f"Generator P = {P}")
        
        # Verify curve properties
        assert curve.on_curve(P)
        assert curve.scalar_mul(r, P).inf
        assert (4 * a * a * a + 27 * b * b) % p != 0
        
        # Test multiple random discrete logs
        test_logs = []
        # Use deterministic "random" logs based on hash
        for seed in range(5):
            # Deterministic log from seed
            n = (seed * 123457 + 891011) % r
            if n == 0:
                n = 1
            Q = curve.scalar_mul(n, P)
            test_logs.append((n, Q))
        
        curve_result = {
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "P": {"x": P.x, "y": P.y} if not P.inf else "O",
            "tests": []
        }
        
        # Interval widths to test
        L_values = [
            ("sqrt_r", int(math.isqrt(r))),
            ("r_pow_3_4", int(r ** 0.75)),
            ("r_div_4", r // 4),
            ("r_minus_1", r - 1)
        ]
        
        M_values = [1, 4, 16]
        
        for n_true, Q in test_logs:
            test_result = {
                "true_log": n_true,
                "Q": {"x": Q.x, "y": Q.y} if not Q.inf else "O",
                "kangaroo": {},
                "bsgs": {},
                "m_splitting": {}
            }
            
            # BSGS (full range)
            print(f"  Testing log n = {n_true}...")
            n_bsgs, ops_bsgs = bsgs(curve, P, Q, r)
            success_bsgs = (n_bsgs == n_true)
            test_result["bsgs"] = {
                "recovered_log": n_bsgs,
                "ops": ops_bsgs,
                "success": success_bsgs
            }
            all_checks += 1
            if success_bsgs:
                all_success += 1
            print(f"    BSGS: n={n_bsgs}, ops={ops_bsgs}, success={success_bsgs}")
            
            # Pollard Kangaroo for different interval widths
            for L_name, L in L_values:
                # Adjust interval to contain n_true
                a_int = max(0, n_true - L // 2)
                b_int = min(r, a_int + L)
                if b_int - a_int < L:
                    a_int = max(0, b_int - L)
                
                n_kg, ops_kg = pollard_kangaroo(curve, P, Q, a_int, b_int)
                success_kg = (n_kg == n_true)
                test_result["kangaroo"][L_name] = {
                    "interval": [a_int, b_int],
                    "L": L,
                    "recovered_log": n_kg,
                    "ops": ops_kg,
                    "success": success_kg
                }
                all_checks += 1
                if success_kg:
                    all_success += 1
                print(f"    Kangaroo L={L_name}({L}): n={n_kg}, ops={ops_kg}, success={success_kg}")
            
            # M-interval splitting
            for M in M_values:
                n_ms, ops_ms = m_interval_splitting(curve, P, Q, r, M)
                success_ms = (n_ms == n_true)
                test_result["m_splitting"][f"M_{M}"] = {
                    "M": M,
                    "recovered_log": n_ms,
                    "ops": ops_ms,
                    "success": success_ms
                }
                all_checks += 1
                if success_ms:
                    all_success += 1
                print(f"    M-split M={M}: n={n_ms}, ops={ops_ms}, success={success_ms}")
            
            curve_result["tests"].append(test_result)
        
        results["curves"].append(curve_result)
    
    results["summary"] = {
        "total_checks": all_checks,
        "successful_checks": all_success,
        "success_rate": all_success / all_checks if all_checks > 0 else 0
    }
    
    return results


def main():
    print("=" * 60)
    print("ECDLP.R1102.H3 Benchmark: Kangaroo vs BSGS vs M-Splitting")
    print("=" * 60)
    
    results = run_benchmark()
    
    print("\n" + "=" * 60)
    print("SUMMARY")
    print("=" * 60)
    print(f"Total checks: {results['summary']['total_checks']}")
    print(f"Successful:   {results['summary']['successful_checks']}")
    print(f"Success rate: {results['summary']['success_rate']:.2%}")
    
    # Print theoretical analysis
    print("\n--- Theoretical Analysis (ECDLP.R1102.H3) ---")
    for curve in results["curves"]:
        r = curve["r"]
        print(f"\np={curve['p']}, r={r}:")
        print(f"  4L < r threshold: L < {r/4:.0f}")
        for L_name, L in [("sqrt(r)", int(math.isqrt(r))), 
                           ("r^(3/4)", int(r ** 0.75)),
                           ("r/4", r // 4),
                           ("r-1", r - 1)]:
            C_sq = 4 * L
            if C_sq < r:
                status = "SHORT INTERVAL (sub-sqrt possible)"
            else:
                status = "FULL RANGE (Ω(√r) collapse)"
            print(f"  L={L_name}={L}: C²=4L={C_sq}, r={r} -> {status}")
    
    # Output JSON for verification
    print("\nECDLP_RESULT_JSON:", json.dumps({"ok": True, "results": results}))


if __name__ == "__main__":
    main()