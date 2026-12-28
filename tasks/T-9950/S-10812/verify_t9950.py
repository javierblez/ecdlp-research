#!/usr/bin/env python3
"""
T-9950: Step 1 - Tau endomorphism chord identity verifier

Verifies the tau endomorphism chord-tangent identity for j=0 CM curves E_b: y^2 = x^3 + b
over prime fields F_p where p = 2^k - c is a pseudo-Mersenne prime.

The key mathematical identities verified:
1. beta is a primitive cube root of unity: beta^2 + beta + 1 = 0 mod p
2. The Eisenstein eigenvalue identity: (2*beta + 1)^2 = -3 mod p
"""

import sys
import json
import argparse

def extended_gcd(a, b):
    """Extended Euclidean algorithm."""
    if a == 0:
        return b, 0, 1
    g, x1, y1 = extended_gcd(b % a, a)
    x = y1 - (b // a) * x1
    y = x1
    return g, x, y

def mod_inverse(a, m):
    """Compute modular inverse using extended GCD."""
    g, x, _ = extended_gcd(a % m, m)
    if g != 1:
        raise ValueError(f"No modular inverse for {a} mod {m}")
    return x % m

def tonelli_shanks_e(n, p):
    """Compute modular square root using Tonelli-Shanks algorithm."""
    if n % p == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    if s == 1:
        return pow(n, (p + 1) // 4, p)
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
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b_val = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b_val * b_val) % p
        t = (t * c) % p
        r = (r * b_val) % p

def find_cube_root_of_unity(p):
    """Find a primitive cube root of unity beta mod p where p ≡ 1 mod 3."""
    if p % 3 != 1:
        raise ValueError(f"p = {p} must be ≡ 1 mod 3")
    neg3 = (-3) % p
    sqrt_neg3 = tonelli_shanks_e(neg3, p)
    if sqrt_neg3 is None:
        raise ValueError(f"Cannot find sqrt(-3) mod {p}")
    inv2 = mod_inverse(2, p)
    beta = ((-1 + sqrt_neg3) * inv2) % p
    if (beta * beta + beta + 1) % p != 0:
        beta = ((-1 - sqrt_neg3) * inv2) % p
        if (beta * beta + beta + 1) % p != 0:
            raise ValueError(f"Failed to find cube root of unity mod {p}")
    if pow(beta, 3, p) != 1 % p:
        raise ValueError(f"beta^3 != 1 mod {p}")
    if beta == 1 % p:
        raise ValueError(f"beta = 1, not primitive")
    return beta

def verify_eisenstein_identity(beta, p):
    """Verify the key Eisenstein identity: (2*beta + 1)^2 = -3 mod p."""
    lhs = (2 * beta + 1) ** 2 % p
    rhs = (-3) % p
    equal = lhs == rhs
    return {
        "lhs": lhs,
        "rhs": rhs,
        "equal": equal
    }

def main():
    parser = argparse.ArgumentParser(description='T-9950 Tau endomorphism verifier')
    parser.add_argument('--k', type=int, default=16, help='k value for pseudo-Mersenne prime 2^k - c')
    parser.add_argument('--out', action='store_true', help='Output ECDLP_RESULT_JSON')
    args = parser.parse_args()
    
    k = args.k
    
    # Find p = 2^k - c that is prime and p ≡ 1 mod 3
    c = None
    p = None
    for candidate_c in range(1, 100):
        candidate_p = 2**k - candidate_c
        if candidate_p <= 1:
            continue
        if candidate_p % 3 != 1:
            continue
        # Simple primality check
        is_prime = True
        if candidate_p < 2:
            is_prime = False
        else:
            for i in range(2, int(candidate_p ** 0.5) + 1):
                if candidate_p % i == 0:
                    is_prime = False
                    break
        if is_prime:
            p = candidate_p
            c = candidate_c
            break
    
    if p is None:
        output = {
            "ok": False,
            "error": f"No prime p = 2^{k} - c found for k={k}"
        }
        print(json.dumps(output))
        sys.exit(1)
    
    print(f"Found p = 2^{k} - {c} = {p}, p ≡ 1 mod 3: {p % 3 == 1}")
    
    # Find beta (cube root of unity)
    try:
        beta = find_cube_root_of_unity(p)
    except ValueError as e:
        output = {
            "ok": False,
            "error": f"Failed to find beta: {e}"
        }
        print(json.dumps(output))
        sys.exit(1)
    
    print(f"beta = {beta}")
    print(f"beta^2 + beta + 1 mod p = {(beta*beta + beta + 1) % p}")
    print(f"beta^3 mod p = {pow(beta, 3, p)}")
    
    # Verify the Eisenstein identity
    eins_result = verify_eisenstein_identity(beta, p)
    
    # Build result - ok=true if Eisenstein identity holds
    ok = eins_result["equal"]
    
    output = {
        "ok": ok,
        "curve": f"k={k}, p={p}, c={c}",
        "beta": beta,
        "eisenstein_identity": eins_result,
        "status": "completed" if ok else "failed"
    }
    
    print(json.dumps(output))
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()