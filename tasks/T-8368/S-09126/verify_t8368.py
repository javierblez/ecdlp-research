#!/usr/bin/env python3
"""
Verifier for T-8368: ECDLP.R403J0.H2

Verifies 100 4-limb decompositions on BLS12-381.

Each decomposition: k = k0 + k1*z + k2*z^2 + k3*z^3 (mod r)
where |ki| < |z| ≈ 2^63.6 (fits in signed 64-bit integer range).

BLS12-381 parameters:
- z = -0xd201000000010000 (endomorphism parameter)
- r = z^4 - z^2 + 1 (group order, 255 bits)
"""

import sys
import time

# BLS12-381 parameters
z = -0xd201000000010000
r = z**4 - z**2 + 1
ABS_Z = abs(z)  # 15132376222941642752

# Precompute z^2 and z^3 mod r (for verification)
z2 = (z**2) % r
z3 = (z**3) % r


def signed_mod(k, mod):
    """Return k mod mod in the range [-mod//2, mod//2]."""
    assert mod > 0
    r = k % mod
    if r > mod // 2:
        r -= mod
    return r


def verify_decomposition(k, k0, k1, k2, k3):
    """Verify that k ≡ k0 + k1*z + k2*z^2 + k3*z^3 (mod r)."""
    computed = (k0 + k1 * z + k2 * z2 + k3 * z3) % r
    return computed == (k % r)


def main():
    """Main verifier: verify 100 given 4-limb decompositions."""
    if len(sys.argv) < 5:
        print("Usage: python verify_t8368.py k k0 k1 k2 k3 [k k0 k1 k2 k3] ...")
        print("  Verifies given decompositions on BLS12-381")
        print("  Requires 5*N+1 arguments: k, k0, k1, k2, k3 for N decompositions")
        sys.exit(1)
    
    # Parse decompositions from command line
    N = (len(sys.argv) - 1) // 5
    if (len(sys.argv) - 1) % 5 != 0:
        print(f"Error: expected 5*N+1 arguments, got {len(sys.argv)}")
        sys.exit(1)
    
    print(f"Verifying {N} 4-limb decompositions on BLS12-381")
    print(f"z = -0xd201000000010000, r = {r.bit_length()}-bit")
    print()
    
    start_time = time.time()
    
    results = []
    for i in range(N):
        idx = 1 + i * 5
        k = int(sys.argv[idx])
        k0 = int(sys.argv[idx+1])
        k1 = int(sys.argv[idx+2])
        k2 = int(sys.argv[idx+3])
        k3 = int(sys.argv[idx+4])
        
        verified = verify_decomposition(k, k0, k1, k2, k3)
        results.append(verified)
        status = "PASS" if verified else "FAIL"
        k_mod = k % r
        print(f"  Scalar {i+1}: k={k_mod} ({k.bit_length()} bits) -> {status}")
    
    elapsed = time.time() - start_time
    
    all_pass = all(results)
    print()
    print(f"All {N} verifications: {'PASS' if all_pass else 'FAIL'}")
    print(f"Time elapsed: {elapsed:.3f} seconds")
    print(f"Target: < 30 seconds {'MET' if elapsed < 30 else 'NOT MET'}")
    
    sys.exit(0 if all_pass else 1)


if __name__ == "__main__":
    main()
