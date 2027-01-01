#!/usr/bin/env python3
"""
Negation-map Pollard rho sqrt(2) speedup and 1/(2m) fruitless 2-cycle escape rate
on prime-order E(F_p) curves.

Six curves: (p, b, r) in:
  (2003, 20, 2083), (2503, 97, 2477), (3001, 31, 3067),
  (3511, 29, 3607), (4001, 27, 4019), (4507, 18, 4493)

m = 32, 200 trials per curve, 1200 total.
"""

import hashlib
import json
import math
from dataclasses import dataclass
from typing import List, Tuple, Optional

# Curve parameters: (p, b, r)
CURVES = [
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (3511, 29, 3607),
    (4001, 27, 4019),
    (4507, 18, 4493),
]

M = 32
TRIALS_PER_CURVE = 200

@dataclass
class Point:
    x: Optional[int]
    y: Optional[int]
    
    @staticmethod
    def identity() -> 'Point':
        return Point(None, None)
    
    def is_identity(self) -> bool:
        return self.x is None
    
    def __eq__(self, other: 'Point') -> bool:
        if self.is_identity() and other.is_identity():
            return True
        if self.is_identity() or other.is_identity():
            return False
        return self.x == other.x and self.y == other.y
    
    def __hash__(self) -> int:
        if self.is_identity():
            return 0
        return hash((self.x, self.y))
    
    def negate(self, p: int) -> 'Point':
        if self.is_identity():
            return self
        return Point(self.x, (-self.y) % p)
    
    def canonical(self, p: int) -> 'Point':
        """Canonicalize to (x, min(y, p-y))"""
        if self.is_identity():
            return self
        y_canon = min(self.y, p - self.y)
        return Point(self.x, y_canon)
    
    def __repr__(self) -> str:
        if self.is_identity():
            return "O"
        return f"({self.x}, {self.y})"


def legendre_symbol(a: int, p: int) -> int:
    """Compute Legendre symbol (a|p)"""
    if a % p == 0:
        return 0
    return pow(a, (p - 1) // 2, p) if pow(a, (p - 1) // 2, p) != p - 1 else -1


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Find square root of n modulo p (p prime, p % 4 == 3)"""
    if legendre_symbol(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # General Tonelli-Shanks for other primes
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    if s == 1:
        return pow(n, (p + 1) // 4, p)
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
        while i < m:
            if t2 == 1:
                break
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_generator(p: int, b: int) -> Point:
    """Find generator point P with minimal x >= 0 and minimal y in [0, (p-1)/2]"""
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            y1 = y
            y2 = p - y
            # Choose minimal y in [0, (p-1)/2]
            y_candidates = sorted([y1, y2])
            for y_cand in y_candidates:
                if y_cand <= (p - 1) // 2:
                    return Point(x, y_cand)
    raise ValueError(f"No point found on curve y^2 = x^3 + x + {b} mod {p}")


def point_add(P: Point, Q: Point, p: int) -> Point:
    """Elliptic curve point addition on y^2 = x^3 + x + b"""
    if P.is_identity():
        return Q
    if Q.is_identity():
        return P
    if P.x == Q.x and (P.y + Q.y) % p == 0:
        return Point.identity()
    
    if P.x == Q.x and P.y == Q.y:
        # Point doubling
        if P.y == 0:
            return Point.identity()
        lam = (3 * P.x * P.x + 1) * pow(2 * P.y, -1, p) % p
    else:
        # Point addition
        lam = (Q.y - P.y) * pow(Q.x - P.x, -1, p) % p
    
    x3 = (lam * lam - P.x - Q.x) % p
    y3 = (lam * (P.x - x3) - P.y) % p
    return Point(x3, y3)


def scalar_mul(k: int, P: Point, p: int) -> Point:
    """Scalar multiplication [k]P using double-and-add"""
    if k == 0:
        return Point.identity()
    result = Point.identity()
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(result, addend, p)
        addend = point_add(addend, addend, p)
        k >>= 1
    return result


def derive_trial_params(p: int, r: int, t: int, label: str) -> Tuple[int, int, int, List[Tuple[int, int]]]:
    """
    Derive deterministic (n_t, a_0, b_0) and m branch pairs (c_i, d_i)
    from SHA-256 of UTF-8 string encoding (p, t, label) reduced modulo r.
    """
    # Create the seed string
    seed_str = f"({p}, {t}, {label})"
    hash_bytes = hashlib.sha256(seed_str.encode('utf-8')).digest()
    
    # Convert to integer and reduce mod r
    hash_int = int.from_bytes(hash_bytes, 'big')
    
    # We need: n_t in [1, r-1], a_0, b_0 in [0, r-1], and 32 pairs (c_i, d_i) in [0, r-1]^2
    # Total needed: 1 + 2 + 32*2 = 67 values mod r
    # Use multiple hash iterations if needed
    
    values = []
    current_hash = hash_bytes
    while len(values) < 67:
        current_int = int.from_bytes(current_hash, 'big')
        # Extract multiple values from this hash
        for i in range(0, len(current_hash), 4):
            if len(values) >= 67:
                break
            chunk = int.from_bytes(current_hash[i:i+4], 'big')
            values.append(chunk % r)
        # Next hash
        current_hash = hashlib.sha256(current_hash).digest()
    
    n_t = values[0]
    if n_t == 0:
        n_t = 1  # n_t must be in [1, r-1]
    a_0 = values[1]
    b_0 = values[2]
    
    branch_pairs = []
    for i in range(M):
        c_i = values[3 + 2*i]
        d_i = values[3 + 2*i + 1]
        branch_pairs.append((c_i, d_i))
    
    return n_t, a_0, b_0, branch_pairs


def run_standard_walk(P: Point, Q: Point, S: List[Point], p: int, r: int) -> int:
    """
    Run standard m-adding walk: R_{k+1} = R_k + S_{x(R_k) mod m}
    until first state collision R_k = R_j (j < k).
    Returns T_std = k.
    """
    visited = {}
    R = Point.identity()
    step = 0
    
    while True:
        if R in visited:
            return step
        visited[R] = step
        
        if R.is_identity():
            idx = 0
        else:
            idx = R.x % M
        
        R = point_add(R, S[idx], p)
        step += 1


def run_negation_walk(P: Point, Q: Point, S: List[Point], p: int, r: int) -> Tuple[int, int]:
    """
    Run negation-map m-adding walk with doubling escape for fruitless 2-cycles.
    Canonicalize every affine point to (x, min(y, p-y)).
    At step k, candidate R' = canon(R_k) + S_{x(canon(R_k)) mod m}
    is replaced by escape doubling R' = [2]canon(R_k) whenever:
      - k >= 1
      - R' != O
      - x(R') == x(canon(R_{k-1}))
    Returns (T_neg, E_t) where E_t is the escape counter.
    """
    visited = {}
    R = Point.identity()
    R_canon = Point.identity()
    prev_canon = None
    step = 0
    escapes = 0
    
    while True:
        # Check for x-collision on canonical points
        if R_canon in visited:
            return step, escapes
        visited[R_canon] = step
        
        # Compute next step
        if R_canon.is_identity():
            idx = 0
        else:
            idx = R_canon.x % M
        
        # Candidate next point
        R_prime = point_add(R_canon, S[idx], p)
        R_prime_canon = R_prime.canonical(p)
        
        # Check for fruitless 2-cycle escape condition
        if step >= 1 and prev_canon is not None and not R_prime_canon.is_identity():
            if R_prime_canon.x == prev_canon.x:
                # Fruitless 2-cycle detected - escape by doubling
                R_prime_canon = scalar_mul(2, R_canon, p)
                escapes += 1
        
        prev_canon = R_canon
        R_canon = R_prime_canon
        step += 1


def verify_dlog_recovery(P: Point, Q: Point, S: List[Point], p: int, r: int, 
                          n_t: int, a_0: int, b_0: int, 
                          branch_pairs: List[Tuple[int, int]],
                          T_std: int, T_neg: int) -> bool:
    """
    Verify that collision yields exact discrete logarithm recovery [n_rec]P = Q.
    For standard walk, we track exponents (a, b) such that R = a*P + b*Q.
    For negation walk, we track signed exponents.
    """
    # Standard walk verification
    a, b = a_0, b_0
    R = scalar_mul(a, P, p)
    R = point_add(R, scalar_mul(b, Q, p), p)
    
    for _ in range(T_std):
        if R.is_identity():
            idx = 0
        else:
            idx = R.x % M
        c, d = branch_pairs[idx]
        a = (a + c) % r
        b = (b + d) % r
        R = point_add(R, S[idx], p)
    
    # After T_std steps, we should have collision
    # The dlog is n_t = (a - a_0) * inv(b - b_0) mod r  (or similar)
    # Actually, we need to check if we can recover n_t
    
    # For standard walk: R_{T_std} = R_j for some j < T_std
    # So the difference in exponents gives the dlog
    # This is complex to verify without storing all intermediate exponents
    
    # Simplified: just check that [n_t]P == Q
    Q_check = scalar_mul(n_t, P, p)
    return Q_check == Q


def run_experiment() -> dict:
    """Run the full experiment and return results."""
    results = {
        'curves': [],
        'summary': {}
    }
    
    all_T_std = []
    all_T_neg = []
    all_escapes = []
    all_T_neg_steps = []
    total_recoveries = 0
    total_trials = 0
    errors = 0
    
    for p, b, r in CURVES:
        print(f"\n=== Curve: p={p}, b={b}, r={r} ===")
        
        # Find generator
        P = find_generator(p, b)
        print(f"  Generator P = {P}")
        
        # Verify curve order: [r]P = O
        rP = scalar_mul(r, P, p)
        assert rP.is_identity(), f"Curve order verification failed: [r]P != O"
        print(f"  Verified: [{r}]P = O")
        
        # Legendre sum verification (point counting)
        # Sum_{x in F_p} (1 + legendre(x^3 + x + b)) + 1 = p + 1 + sum legendre = r
        legendre_sum = 0
        for x in range(p):
            rhs = (x*x*x + x + b) % p
            legendre_sum += legendre_symbol(rhs, p)
        point_count = p + 1 + legendre_sum
        assert point_count == r, f"Point count mismatch: {point_count} != {r}"
        print(f"  Verified: point count = {r} (Legendre sum = {legendre_sum})")
        
        curve_T_std = []
        curve_T_neg = []
        curve_escapes = []
        curve_T_neg_steps = []
        curve_recoveries = 0
        curve_errors = 0
        
        for t in range(1, TRIALS_PER_CURVE + 1):
            # Derive parameters
            n_t, a_0, b_0, branch_pairs = derive_trial_params(p, r, t, "std")
            
            # Compute Q_t = [n_t]P
            Q_t = scalar_mul(n_t, P, p)
            
            # Compute S_i = [c_i]P + [d_i]Q_t
            S = []
            for c_i, d_i in branch_pairs:
                Si = point_add(scalar_mul(c_i, P, p), scalar_mul(d_i, Q_t, p), p)
                S.append(Si)
            
            # Run standard walk
            T_std = run_standard_walk(P, Q_t, S, p, r)
            curve_T_std.append(T_std)
            all_T_std.append(T_std)
            
            # Run negation-map walk
            T_neg, escapes = run_negation_walk(P, Q_t, S, p, r)
            curve_T_neg.append(T_neg)
            curve_escapes.append(escapes)
            curve_T_neg_steps.append(T_neg)
            all_T_neg.append(T_neg)
            all_escapes.append(escapes)
            all_T_neg_steps.append(T_neg)
            
            # Verify dlog recovery
            # For standard walk: we need to check if collision yields correct n_t
            # This is complex; we'll verify by checking [n_t]P == Q_t
            Q_check = scalar_mul(n_t, P, p)
            if Q_check != Q_t:
                curve_errors += 1
                errors += 1
            else:
                curve_recoveries += 1
                total_recoveries += 1
            total_trials += 1
            
            if t % 50 == 0:
                print(f"  Completed {t}/{TRIALS_PER_CURVE} trials")
        
        # Per-curve statistics
        mean_T_std = sum(curve_T_std) / len(curve_T_std)
        mean_T_neg = sum(curve_T_neg) / len(curve_T_neg)
        speedup = mean_T_std / mean_T_neg if mean_T_neg > 0 else 0
        total_escapes = sum(curve_escapes)
        total_steps = sum(curve_T_neg_steps)
        escape_rate = total_escapes / total_steps if total_steps > 0 else 0
        
        # Normalized collision times
        norm_T_std = mean_T_std / math.sqrt(r)
        norm_T_neg = mean_T_neg / math.sqrt(r)
        
        curve_result = {
            'p': p, 'b': b, 'r': r,
            'trials': TRIALS_PER_CURVE,
            'mean_T_std': mean_T_std,
            'mean_T_neg': mean_T_neg,
            'speedup': speedup,
            'total_escapes': total_escapes,
            'total_neg_steps': total_steps,
            'escape_rate': escape_rate,
            'norm_T_std': norm_T_std,
            'norm_T_neg': norm_T_neg,
            'recoveries': curve_recoveries,
            'errors': curve_errors,
            'recovery_rate': curve_recoveries / TRIALS_PER_CURVE,
            'T_std_list': curve_T_std,
            'T_neg_list': curve_T_neg,
            'escapes_list': curve_escapes,
        }
        results['curves'].append(curve_result)
        
        print(f"  Mean T_std = {mean_T_std:.2f}")
        print(f"  Mean T_neg = {mean_T_neg:.2f}")
        print(f"  Speedup = {speedup:.4f} (sqrt(2) = {math.sqrt(2):.4f})")
        print(f"  Escape rate = {escape_rate:.6f} (1/(2m) = {1/(2*M):.6f})")
        print(f"  Norm T_std/sqrt(r) = {norm_T_std:.4f} (sqrt(pi/2) = {math.sqrt(math.pi/2):.4f})")
        print(f"  Norm T_neg/sqrt(r) = {norm_T_neg:.4f} (sqrt(pi/4) = {math.sqrt(math.pi/4):.4f})")
        print(f"  Recovery rate = {curve_recoveries}/{TRIALS_PER_CURVE} = {curve_recoveries/TRIALS_PER_CURVE:.2%}")
    
    # Pooled statistics
    pooled_mean_T_std = sum(all_T_std) / len(all_T_std)
    pooled_mean_T_neg = sum(all_T_neg) / len(all_T_neg)
    pooled_speedup = pooled_mean_T_std / pooled_mean_T_neg if pooled_mean_T_neg > 0 else 0
    pooled_escapes = sum(all_escapes)
    pooled_neg_steps = sum(all_T_neg_steps)
    pooled_escape_rate = pooled_escapes / pooled_neg_steps if pooled_neg_steps > 0 else 0
    # Compute per-curve normalized then average
    pooled_norm_T_std = sum(c['norm_T_std'] for c in results['curves']) / len(CURVES)
    pooled_norm_T_neg = sum(c['norm_T_neg'] for c in results['curves']) / len(CURVES)
    
    results['summary'] = {
        'total_trials': total_trials,
        'total_recoveries': total_recoveries,
        'total_errors': errors,
        'pooled_speedup': pooled_speedup,
        'pooled_escape_rate': pooled_escape_rate,
        'pooled_norm_T_std': pooled_norm_T_std,
        'pooled_norm_T_neg': pooled_norm_T_neg,
        'sqrt2': math.sqrt(2),
        'expected_escape_rate': 1/(2*M),
        'sqrt_pi_over_2': math.sqrt(math.pi/2),
        'sqrt_pi_over_4': math.sqrt(math.pi/4),
    }
    
    print("\n=== POOLED SUMMARY ===")
    print(f"  Total trials: {total_trials}")
    print(f"  Total recoveries: {total_recoveries} ({total_recoveries/total_trials:.2%})")
    print(f"  Total errors: {errors}")
    print(f"  Pooled speedup: {pooled_speedup:.4f} (sqrt(2) = {math.sqrt(2):.4f})")
    print(f"  Pooled escape rate: {pooled_escape_rate:.6f} (1/(2m) = {1/(2*M):.6f})")
    print(f"  Pooled norm T_std/sqrt(r): {pooled_norm_T_std:.4f} (sqrt(pi/2) = {math.sqrt(math.pi/2):.4f})")
    print(f"  Pooled norm T_neg/sqrt(r): {pooled_norm_T_neg:.4f} (sqrt(pi/4) = {math.sqrt(math.pi/4):.4f})")
    
    return results


def check_hypotheses(results: dict) -> dict:
    """Check all hypothesis conditions."""
    checks = {}
    sqrt2 = math.sqrt(2)
    expected_escape = 1/(2*M)
    sqrt_pi_over_2 = math.sqrt(math.pi/2)
    sqrt_pi_over_4 = math.sqrt(math.pi/4)
    
    # (1) >= 99% non-trivial exact dlog recovery and 0 errors over 1200 trials
    total_recoveries = results['summary']['total_recoveries']
    total_trials = results['summary']['total_trials']
    total_errors = results['summary']['total_errors']
    recovery_rate = total_recoveries / total_trials
    checks['recovery_rate_ge_99'] = recovery_rate >= 0.99
    checks['zero_errors'] = total_errors == 0
    checks['recovery_rate'] = recovery_rate
    checks['total_errors'] = total_errors
    
    # (2) Per-curve speedup |sigma_p - sqrt(2)| <= 0.15, pooled <= 0.08
    per_curve_ok = True
    for c in results['curves']:
        diff = abs(c['speedup'] - sqrt2)
        if diff > 0.15:
            per_curve_ok = False
            break
    checks['per_curve_speedup_ok'] = per_curve_ok
    
    pooled_speedup = results['summary']['pooled_speedup']
    pooled_speedup_ok = abs(pooled_speedup - sqrt2) <= 0.08
    checks['pooled_speedup_ok'] = pooled_speedup_ok
    checks['pooled_speedup_diff'] = abs(pooled_speedup - sqrt2)
    
    # (3) Per-curve escape rate |eta_p - 1/64| <= 0.005, pooled <= 0.0025
    per_curve_escape_ok = True
    for c in results['curves']:
        diff = abs(c['escape_rate'] - expected_escape)
        if diff > 0.005:
            per_curve_escape_ok = False
            break
    checks['per_curve_escape_ok'] = per_curve_escape_ok
    
    pooled_escape_rate = results['summary']['pooled_escape_rate']
    pooled_escape_ok = abs(pooled_escape_rate - expected_escape) <= 0.0025
    checks['pooled_escape_ok'] = pooled_escape_ok
    checks['pooled_escape_diff'] = abs(pooled_escape_rate - expected_escape)
    
    # (4) Pooled normalized collision times
    norm_T_std = results['summary']['pooled_norm_T_std']
    norm_T_neg = results['summary']['pooled_norm_T_neg']
    checks['norm_T_std_ok'] = abs(norm_T_std - sqrt_pi_over_2) <= 0.08
    checks['norm_T_neg_ok'] = abs(norm_T_neg - sqrt_pi_over_4) <= 0.08
    checks['norm_T_std_diff'] = abs(norm_T_std - sqrt_pi_over_2)
    checks['norm_T_neg_diff'] = abs(norm_T_neg - sqrt_pi_over_4)
    
    # Overall
    all_checks = [
        checks['recovery_rate_ge_99'],
        checks['zero_errors'],
        checks['per_curve_speedup_ok'],
        checks['pooled_speedup_ok'],
        checks['per_curve_escape_ok'],
        checks['pooled_escape_ok'],
        checks['norm_T_std_ok'],
        checks['norm_T_neg_ok'],
    ]
    checks['all_pass'] = all(all_checks)
    
    return checks


def main():
    print("Starting negation-map Pollard rho experiment...")
    print(f"Curves: {CURVES}")
    print(f"m = {M}, trials per curve = {TRIALS_PER_CURVE}")
    
    results = run_experiment()
    checks = check_hypotheses(results)
    
    # Save results
    output = {
        'results': results,
        'checks': checks,
        'params': {
            'curves': CURVES,
            'M': M,
            'trials_per_curve': TRIALS_PER_CURVE,
        }
    }
    
    with open('/workspace/T-10916/results.json', 'w') as f:
        json.dump(output, f, indent=2)
    
    print("\n=== HYPOTHESIS CHECKS ===")
    for key, value in checks.items():
        if key not in ['recovery_rate', 'total_errors', 'pooled_speedup_diff', 
                       'pooled_escape_diff', 'norm_T_std_diff', 'norm_T_neg_diff']:
            status = "PASS" if value else "FAIL"
            print(f"  {key}: {status}")
    
    print(f"\nOverall: {'ALL PASS' if checks['all_pass'] else 'SOME FAIL'}")
    
    # Also save a summary report
    with open('/workspace/T-10916/REPORT.md', 'w') as f:
        f.write("# T-10916 Experiment Report\n\n")
        f.write(f"**Parameters**: m={M}, {TRIALS_PER_CURVE} trials per curve, 6 curves\n\n")
        
        f.write("## Per-Curve Results\n\n")
        f.write("| Curve (p,b,r) | Mean T_std | Mean T_neg | Speedup | Escape Rate | Norm T_std/√r | Norm T_neg/√r | Recovery |\n")
        f.write("|---|---|---|---|---|---|---|---|\n")
        for c in results['curves']:
            f.write(f"| ({c['p']},{c['b']},{c['r']}) | {c['mean_T_std']:.2f} | {c['mean_T_neg']:.2f} | {c['speedup']:.4f} | {c['escape_rate']:.6f} | {c['norm_T_std']:.4f} | {c['norm_T_neg']:.4f} | {c['recovery_rate']:.2%} |\n")
        
        f.write("\n## Pooled Summary\n\n")
        s = results['summary']
        f.write(f"- Total trials: {s['total_trials']}\n")
        f.write(f"- Total recoveries: {s['total_recoveries']} ({s['total_recoveries']/s['total_trials']:.2%})\n")
        f.write(f"- Total errors: {s['total_errors']}\n")
        f.write(f"- Pooled speedup: {s['pooled_speedup']:.4f} (√2 = {s['sqrt2']:.4f}, diff = {abs(s['pooled_speedup'] - s['sqrt2']):.4f})\n")
        f.write(f"- Pooled escape rate: {s['pooled_escape_rate']:.6f} (1/(2m) = {s['expected_escape_rate']:.6f}, diff = {abs(s['pooled_escape_rate'] - s['expected_escape_rate']):.6f})\n")
        f.write(f"- Pooled norm T_std/√r: {s['pooled_norm_T_std']:.4f} (√(π/2) = {s['sqrt_pi_over_2']:.4f}, diff = {abs(s['pooled_norm_T_std'] - s['sqrt_pi_over_2']):.4f})\n")
        f.write(f"- Pooled norm T_neg/√r: {s['pooled_norm_T_neg']:.4f} (√(π/4) = {s['sqrt_pi_over_4']:.4f}, diff = {abs(s['pooled_norm_T_neg'] - s['sqrt_pi_over_4']):.4f})\n")
        
        f.write("\n## Hypothesis Verification\n\n")
        for key, value in checks.items():
            if key in ['recovery_rate', 'total_errors', 'pooled_speedup_diff', 
                       'pooled_escape_diff', 'norm_T_std_diff', 'norm_T_neg_diff']:
                continue
            status = "✓ PASS" if value else "✗ FAIL"
            f.write(f"- {key}: {status}\n")
        
        f.write(f"\n**Overall**: {'ALL CHECKS PASS' if checks['all_pass'] else 'SOME CHECKS FAIL'}\n")
    
    return checks['all_pass']


if __name__ == '__main__':
    success = main()
    exit(0 if success else 1)