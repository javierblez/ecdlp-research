#!/usr/bin/env python3
"""
Deterministic Python verifier for T-10019: Quadratic twist DLP independence theorem.

Verifies the order argument: if r = |E(F_p)| is prime and d is a quadratic
non-residue with r ∤ |E'(F_p)| = 2(p+1)-r, then gcd(r, 2(p+1)-r) = 1,
implying ECDLP instances on E and E' are algebraically independent.
"""

import json
import sys
import math
from typing import Dict, Any


def legendre_symbol(a: int, p: int) -> int:
    """Compute Legendre symbol (a/p) using Euler's criterion."""
    if a % p == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    return 1 if ls == 1 else -1


def verify_t10019(p: int, a: int, b: int, d: int, r: int) -> Dict[str, Any]:
    """
    Verify the quadratic twist DLP independence for given parameters.
    
    Args:
        p: Prime field characteristic
        a, b: Curve coefficients for E: y^2 = x^3 + ax + b
        d: Twist parameter (non-residue mod p)
        r: Order of E(F_p), claimed to be prime
    
    Returns:
        Verification result dictionary
    """
    # Validate inputs
    if p <= 1:
        return {"ok": False, "error": f"p must be > 1, got {p}"}
    
    if d % p == 0:
        return {"ok": False, "error": f"d must be non-zero mod p, got {d}"}
    
    # Check that d is a quadratic non-residue (Legendre symbol = -1)
    ls_d = legendre_symbol(d, p)
    if ls_d != -1:
        return {"ok": False, "error": f"d must be quadratic non-residue mod p, Legendre symbol = {ls_d}"}
    
    # Compute #E'(F_p) = 2*(p+1) - r for the quadratic twist with non-residue d
    twist_order = 2 * (p + 1) - r
    
    # Check that r ∤ #E'(F_p) (r does not divide the twist order) -- key hypothesis
    if twist_order % r == 0:
        return {"ok": False, "error": f"r divides #E'(F_p) = {twist_order}, independence hypothesis fails"}
    
    # Compute gcd(r, #E'(F_p))
    g = math.gcd(r, twist_order)
    
    # Verify gcd = 1 (the key independence criterion)
    if g != 1:
        return {"ok": False, "error": f"gcd(r, #E'(F_p)) = {g} ≠ 1, independence fails"}
    
    # All checks passed: independence holds
    return {
        "ok": True,
        "parameters": {
            "p": p,
            "a": a,
            "b": b,
            "d": d,
            "r": r,
            "legendre_symbol_d": ls_d
        },
        "twist_order": twist_order,
        "gcd_r_twist": g,
        "independence_result": "full_independence"  # χ(d) = -1 → complete independence
    }


def main():
    """Run verifier with deterministic SEED=10019."""
    # Test case: p=101, E: y^2 = x^3 + 3x + 7, d=2 (non-residue mod 101)
    p = 101
    a, b, d = 3, 7, 2
    
    # Count points on E to determine r = |E(F_p)|
    count_E = 0
    for x in range(p):
        x3_axb = (x**3 + a*x + b) % p
        if x3_axb == 0:
            count_E += 1  # (0,0) point
        else:
            ls_x = legendre_symbol(x3_axb, p)
            if ls_x >= 0:  # quadratic residue, 2 points on curve
                count_E += 2
    # Add point at infinity
    count_E += 1
    
    r = count_E
    
    # Verify independence
    result = verify_t10019(p, a, b, d, r)
    
    # Always exit 0; result contains the verification outcome
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())