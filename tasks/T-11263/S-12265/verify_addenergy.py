#!/usr/bin/env python3
"""
Deterministic pure-stdlib Python audit for ECDLP.R1147.H1 additive energy bounds.

Verifies the three inequalities on all subsets of small cyclic groups Z/rZ
(r = 3, 5, 7) and on sampled subsets of larger groups (r = 101, 251).

Exits 0 with flat scalar ECDLP_RESULT_JSON on the final stdout line.
"""

import itertools
import json
import random
import sys
from collections import Counter

def add_energy_fast(S, r):
    """E(S) = sum_{u in Z/rZ} r_S(u)^2, computed efficiently."""
    if not S:
        return 0
    # Compute all pairwise sums
    sums = [(a + b) % r for a in S for b in S]
    # Count frequencies
    freq = Counter(sums)
    # Sum of squares
    return sum(v * v for v in freq.values())

def sumset_fast(S, r):
    """S+S = {a+b mod r : a,b in S}"""
    if not S:
        return set()
    return {(a + b) % r for a in S for b in S}

def check_bounds(S, r):
    """Check all three bounds for subset S of Z/rZ."""
    s = len(S)
    if s == 0:
        return True
    
    E = add_energy_fast(S, r)
    SS = sumset_fast(S, r)
    ss_card = len(SS)
    
    # Bound 1: s^4 <= r * E(S)
    bound1 = s**4 <= r * E
    
    # Bound 2: s^4 <= |S+S| * E(S)
    bound2 = s**4 <= ss_card * E
    
    # Bound 3: E(S) <= s^3
    bound3 = E <= s**3
    
    return bound1 and bound2 and bound3

def exhaustive_check(r):
    """Check all subsets of Z/rZ."""
    elements = list(range(r))
    violations = 0
    total = 0
    for mask in range(1 << r):
        S = [elements[i] for i in range(r) if (mask >> i) & 1]
        total += 1
        if not check_bounds(S, r):
            violations += 1
            print(f"VIOLATION: r={r}, S={S}", file=sys.stderr)
    return violations, total

def sampled_check(r, num_samples=500):
    """Check random subsets of Z/rZ."""
    elements = list(range(r))
    violations = 0
    total = 0
    for _ in range(num_samples):
        # Random subset size with bias toward middle sizes
        k = random.randint(0, r)
        S = random.sample(elements, k)
        total += 1
        if not check_bounds(S, r):
            violations += 1
            print(f"VIOLATION: r={r}, S={S}", file=sys.stderr)
    return violations, total

def main():
    random.seed(42)  # Deterministic
    
    total_violations = 0
    total_subsets = 0
    
    # Exhaustive check on small primes
    for r in [3, 5, 7]:
        violations, count = exhaustive_check(r)
        total_violations += violations
        total_subsets += count
        print(f"r={r}: checked {count} subsets, {violations} violations", file=sys.stderr)
    
    # Sampled check on larger primes (reduced samples for speed)
    for r in [101, 251]:
        violations, count = sampled_check(r, num_samples=500)
        total_violations += violations
        total_subsets += count
        print(f"r={r}: checked {count} sampled subsets, {violations} violations", file=sys.stderr)
    
    ok = (total_violations == 0)
    result = {"ok": ok, "total_subsets_checked": total_subsets, "violations": total_violations}
    print(f"ECDLP_RESULT_JSON {json.dumps(result, separators=(',', ':'))}")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
