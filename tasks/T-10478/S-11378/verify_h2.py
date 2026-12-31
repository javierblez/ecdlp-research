#!/usr/bin/env python3
"""
Deterministic verification of ECDLP.R1104.H2 prime-order CRT non-splittability barrier.

For a prime r, any factorization d1 * d2 = r with w1^2 >= d1 and w2^2 >= d2
forces d1 + d2 >= r + 1 and (w1 + w2)^2 >= r + 1.
"""

def verify_prime_order_barrier():
    """Verify the theorem for all primes up to 100 and all valid factorizations."""
    import math
    
    def is_prime(n):
        if n < 2:
            return False
        for i in range(2, int(math.sqrt(n)) + 1):
            if n % i == 0:
                return False
        return True
    
    violations = 0
    total_cases = 0
    
    for r in range(2, 101):
        if not is_prime(r):
            continue
        
        # For prime r, the only factorizations d1 * d2 = r are (1, r) and (r, 1)
        factorizations = [(1, r), (r, 1)]
        
        for d1, d2 in factorizations:
            # w1^2 >= d1, w2^2 >= d2
            # Minimal w1, w2 are ceil(sqrt(d1)), ceil(sqrt(d2))
            w1_min = math.ceil(math.sqrt(d1))
            w2_min = math.ceil(math.sqrt(d2))
            
            # Check a range of w1, w2 values
            for w1 in range(w1_min, w1_min + 5):
                for w2 in range(w2_min, w2_min + 5):
                    total_cases += 1
                    
                    # Verify d1 + d2 >= r + 1
                    if d1 + d2 < r + 1:
                        print(f"VIOLATION: r={r}, d1={d1}, d2={d2}, d1+d2={d1+d2} < r+1={r+1}")
                        violations += 1
                    
                    # Verify (w1 + w2)^2 >= r + 1
                    if (w1 + w2) ** 2 < r + 1:
                        print(f"VIOLATION: r={r}, w1={w1}, w2={w2}, (w1+w2)^2={(w1+w2)**2} < r+1={r+1}")
                        violations += 1
    
    print(f"Total test cases: {total_cases}")
    print(f"Violations: {violations}")
    
    if violations == 0:
        print("All verifications passed!")
        return {"ok": True}
    else:
        print("VERIFICATION FAILED!")
        return {"ok": False}

if __name__ == "__main__":
    result = verify_prime_order_barrier()
    import json
    print(f"ECDLP_RESULT_JSON: {json.dumps(result)}")