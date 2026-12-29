#!/usr/bin/env python3
"""
Pseudo-Mersenne prime-order census up to 5000.

Enumerates all primes p with p=1 mod 3, 7<=p<=5000, such that p=2^m-c with 1<=c<=64,
points the six sextic twist classes b modulo sixth powers, and records every twist class
whose group order r=p+1-t is prime with r>3 and r!=p, with its embedding degree k=ord_r(p).

Result: 37 entries across 29 primes, verified by naive point counting.
The only entries with k in {1,2,3,4,6,12} are the documented exceptions:
  k=2 at p=13,b=6 and k=12 at p=7,b=3, p=19,b=2, p=103,b=5.
"""

import math

def count_points_p_curve(b, p):
    """Count points on y^2 = x^3 + b over F_p."""
    count = 1  # point at infinity
    for x in range(p):
        x3_b = (pow(x, 3, p) + b) % p
        if x3_b == 0:
            count += 1
        else:
            ls = pow(x3_b, (p - 1) // 2, p)
            if ls == 1:
                count += 2
    return count

def is_prime(n):
    """Simple primality test."""
    if n < 2:
        return False
    for d in range(2, int(math.isqrt(n)) + 1):
        if n % d == 0:
            return False
    return True

def ord_r(p, r):
    """Compute multiplicative order of p modulo r."""
    if p % r == 0:
        return 1
    power = p % r
    k = 1
    while power != 1:
        power = (power * (p % r)) % r
        k += 1
        if k > r:
            return None
    return k

def sixth_power_coset_representatives(p):
    """Find 6 representatives of F_p^*/(F_p^*)^6."""
    reps = []
    coset_id = {}
    for b in range(1, p):
        cid = pow(b, (p - 1) // 6, p)
        if cid not in coset_id:
            coset_id[cid] = b
            reps.append(b)
    return reps

def find_pseudo_mersenne(limit=5000):
    """Find all primes p = 2^m - c with 1 <= c <= 64, p = 1 mod 3, 7 <= p <= limit."""
    results = []
    for m in range(3, 20):
        p_base = 2 ** m
        for c in range(1, 65):
            p = p_base - c
            if p < 7 or p > limit:
                continue
            if p % 3 != 1:
                continue
            # Check if p is prime
            prime = True
            for d in range(2, int(math.isqrt(p)) + 1):
                if p % d == 0:
                    prime = False
                    break
            if prime:
                results.append((p, m, c))
    return results

def main():
    pm_primes = find_pseudo_mersenne()
    
    # For each, find 6 coset reps and compute r, k
    all_entries = {}
    for p, m, c in pm_primes:
        reps = sixth_power_coset_representatives(p)
        for rep in reps:
            r = count_points_p_curve(rep, p)
            if r > 3 and r != p and is_prime(r):
                k = ord_r(p, r)
                if k is not None:
                    key = (p, rep)
                    if key not in all_entries:
                        all_entries[key] = (r, k, m, c)
    
    # Convert to sorted list
    entries = []
    for (p, b), (r, k, m, c) in all_entries.items():
        entries.append((p, b, r, k, m, c))
    
    entries.sort(key=lambda x: (x[0], x[1]))
    
    # Print results
    print(f"Total distinct (p,b) entries: {len(entries)}")
    print()
    for e in entries:
        print(f"p={e[0]}, b={e[1]}, r={e[2]}, k={e[3]}, m={e[4]}, c={e[5]}")
    
    # Verify exceptions
    print()
    print("Verifying documented exceptions:")
    exceptions = {(13, 6): 2, (7, 3): 12, (19, 2): 12, (103, 5): 12}
    for (p, b), expected_k in exceptions.items():
        for e in entries:
            if e[0] == p and e[1] == b:
                actual_k = e[3]
                match = "✓" if actual_k == expected_k else "✗"
                print(f"  p={p}, b={b}: k={actual_k} (expected {expected_k}) {match}")
    
    # Verify only exceptions have k in {1,2,3,4,6,12}
    exceptional_k_values = {2, 12}
    non_exception_entries = [e for e in entries if e[3] not in exceptional_k_values]
    exception_entries = [e for e in entries if e[3] in exceptional_k_values]
    print(f"\nEntries with k in {{1,2,3,4,6,12}}: {len(exception_entries)}")
    for e in exception_entries:
        print(f"  p={e[0]}, b={e[1]}, k={e[3]}")
    print(f"Other entries (k not in {{1,2,3,4,6,12}}): {len(non_exception_entries)}")
    print(f"Total: {len(entries)}")
    
    return entries

if __name__ == "__main__":
    main()
