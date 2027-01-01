#!/usr/bin/env python3
"""
T-10777: Three-term arithmetic progressions and additive energy of negation-free 
low-x subsets on prime-order E(F_p)

Verifies the hypothesis that negation-free upper-half low-x factor bases 
A^+_p are statistically indistinguishable from matched negation-free random 
controls in Z_r \ {0}.

Curves: (509, 1, 17, 503), (613, 1, 9, 577), (733, 1, 7, 701), 
        (857, 1, 6, 809), (977, 2, 5, 929), (1093, 1, 6, 1123)
"""

import sys
import json
import math
import random
import cmath
import numpy as np

# ============================================================================
# Elliptic Curve Arithmetic over F_p: y^2 = x^3 + ax + b
# ============================================================================

def ec_add(P, Q, a, p):
    """Elliptic curve point addition over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2:
            return None
        if y1 == 0:
            return None
        lam = (3 * pow(x1, 2, p) + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    """Point negation: -(x, y) = (x, -y mod p)."""
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)

def ec_mul(k, P, a, p):
    """Scalar multiplication k*P using double-and-add."""
    if k == 0:
        return None
    if k < 0:
        k = -k
        P = ec_neg(P, p)
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = ec_add(result, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return result

def is_on_curve(P, a, b, p):
    """Check if point P is on the curve y^2 = x^3 + ax + b."""
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0

# ============================================================================
# Number Theory Utilities
# ============================================================================

def is_prime(n):
    """Deterministic primality test for n < 2^64."""
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    # Miller-Rabin bases for n < 2^64
    # Using bases {2, 3, 5, 7, 11, 13} for n < 3,474,749,660,383
    # Our max r is 1123, so simple trial division is fine
    return all(n % i != 0 for i in range(3, int(math.isqrt(n)) + 1, 2))

def legendre_symbol(x, p):
    """Legendre symbol (x/p)."""
    if x % p == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1

def tonelli_shanks(n, p):
    """Tonelli-Shanks algorithm for square root modulo prime p."""
    if n == 0:
        return 0
    if p == 2:
        return n
    if legendre_symbol(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # p % 4 == 1 case
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 0
        temp = t
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r

# ============================================================================
# Curve Certification and Generator Finding
# ============================================================================

def certify_curve(p, a, b, r):
    """Verify all curve certification requirements."""
    results = {}
    
    # 1. Non-singularity: 4a^3 + 27b^2 ≢ 0 (mod p)
    discriminant = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    results['non_singular'] = discriminant != 0
    results['discriminant'] = discriminant
    
    # 2. p is prime
    results['p_prime'] = is_prime(p)
    
    # 3. r is prime
    results['r_prime'] = is_prime(r)
    
    # 4. |E(F_p)| = r (count points)
    N, t = count_points(a, b, p)
    results['order_correct'] = N == r
    results['computed_order'] = N
    results['trace'] = t
    
    return results

def count_points(a, b, p):
    """Count points on E(F_p) using Legendre symbol."""
    N = p + 1  # point at infinity
    for x in range(p):
        lhs = (pow(x, 3, p) + a * x + b) % p
        N += legendre_symbol(lhs, p)
    t = p + 1 - N
    return N, t

def find_generator(p, a, b, r):
    """Find a generator of E(F_p) (point of order r)."""
    for x in range(p):
        lhs = (pow(x, 3, p) + a * x + b) % p
        if legendre_symbol(lhs, p) == 1:
            y = tonelli_shanks(lhs, p)
            if y is None:
                continue
            P = (x, y)
            # Check order is r (since r is prime, any non-identity point has order r)
            if ec_mul(r, P, a, p) is None:
                # Also verify it's not identity (already checked by legendre)
                return P
            # Also try the negation
            P_neg = (x, (-y) % p)
            if ec_mul(r, P_neg, a, p) is None:
                return P_neg
    return None

def build_dlog_map(G, a, p, r):
    """Build discrete log map: point -> scalar in Z_r."""
    dlog = {}
    P = G
    for n in range(1, r):
        dlog[P] = n
        P = ec_add(P, G, a, p)
    # Also map negations
    for P, n in list(dlog.items()):
        dlog[ec_neg(P, p)] = (-n) % r
    return dlog

# ============================================================================
# Negation-Free Low-x Factor Base Construction
# ============================================================================

def build_A_plus(p, a, b, r, dlog):
    """
    Build A^+_p = {P ∈ E(F_p) \ {O} : 0 ≤ x(P) ≤ floor(p/4), 1 ≤ y(P) ≤ (p-1)/2}
    Returns list of discrete log values U_i ⊂ Z_r \ {0}.
    """
    H = p // 4
    y_max = (p - 1) // 2
    U = []
    
    for x in range(0, H + 1):
        lhs = (pow(x, 3, p) + a * x + b) % p
        if legendre_symbol(lhs, p) != 1:
            continue
        y1 = tonelli_shanks(lhs, p)
        if y1 is None:
            continue
        y2 = (-y1) % p
        
        # Only take y in [1, (p-1)/2]
        for y in [y1, y2]:
            if 1 <= y <= y_max:
                P = (x, y)
                if P in dlog:
                    u = dlog[P]
                    if u != 0:  # exclude identity
                        U.append(u)
    
    return sorted(set(U))

def verify_negation_free(U, r):
    """Verify U ∩ (-U) = ∅."""
    U_set = set(U)
    for u in U:
        if (-u) % r in U_set:
            return False, u
    return True, None

# ============================================================================
# T3 and E2 Computation (Brute Force and Fourier)
# ============================================================================

def compute_T3_brute(U, r):
    """Compute T3(U) = |{(u,v,w) ∈ U^3 : u + w ≡ 2v (mod r)}| by brute force."""
    U_set = set(U)
    count = 0
    for u in U:
        for v in U:
            w = (2 * v - u) % r
            if w in U_set:
                count += 1
    return count

def compute_E2_brute(U, r):
    """Compute E2(U) = |{(u1,u2,v1,v2) ∈ U^4 : u1+u2 ≡ v1+v2 (mod r)}| by brute force."""
    # Use the sum representation: E2 = sum_s r(s)^2 where r(s) = |{(u,v) ∈ U^2 : u+v ≡ s}|
    sum_counts = {}
    for u in U:
        for v in U:
            s = (u + v) % r
            sum_counts[s] = sum_counts.get(s, 0) + 1
    E2 = sum(c * c for c in sum_counts.values())
    return E2

def compute_fourier_1(U, r):
    """Compute Fourier transform of 1_U: hat{1_U}(ξ) = sum_{u∈U} exp(-2πi ξ u / r)."""
    hat = np.zeros(r, dtype=complex)
    for xi in range(r):
        s = 0j
        for u in U:
            s += cmath.exp(-2j * math.pi * xi * u / r)
        hat[xi] = s
    return hat

def compute_T3_fourier(U, r):
    """Compute T3 via Fourier identity: T3 = (1/r) * sum_ξ hat(ξ)^2 * hat(-2ξ)."""
    hat = compute_fourier_1(U, r)
    total = 0j
    for xi in range(r):
        total += hat[xi] * hat[xi] * hat[(-2 * xi) % r]
    T3 = total / r
    return T3.real  # Should be real and integer

def compute_E2_fourier(U, r):
    """Compute E2 via Fourier identity: E2 = (1/r) * sum_ξ |hat(ξ)|^4."""
    hat = compute_fourier_1(U, r)
    total = 0.0
    for xi in range(r):
        total += abs(hat[xi]) ** 4
    E2 = total / r
    return E2

def verify_fourier_identities(U, r, tol=1e-7):
    """Verify Fourier identities for T3 and E2 against brute force."""
    T3_brute = compute_T3_brute(U, r)
    E2_brute = compute_E2_brute(U, r)
    T3_fourier = compute_T3_fourier(U, r)
    E2_fourier = compute_E2_fourier(U, r)
    
    T3_err = abs(T3_brute - T3_fourier)
    E2_err = abs(E2_brute - E2_fourier)
    
    return {
        'T3_brute': T3_brute,
        'T3_fourier': T3_fourier,
        'T3_error': T3_err,
        'T3_ok': T3_err < tol,
        'E2_brute': E2_brute,
        'E2_fourier': E2_fourier,
        'E2_error': E2_err,
        'E2_ok': E2_err < tol
    }

# ============================================================================
# Negation-Free Random Controls Generation
# ============================================================================

def generate_negation_free_control(m, r, seed):
    """
    Generate a matched negation-free random control S ⊂ Z_r \ {0}:
    - Select m distinct pairs {t, r-t}
    - Pick one element from each pair with probability 1/2
    """
    rng = random.Random(seed)
    
    # Available pairs: {1, r-1}, {2, r-2}, ..., {(r-1)/2, (r+1)/2}
    # Total (r-1)/2 pairs
    half = (r - 1) // 2
    all_pairs = list(range(1, half + 1))
    
    # Select m distinct pairs
    selected_pairs = rng.sample(all_pairs, m)
    
    # Pick one from each pair
    S = []
    for t in selected_pairs:
        if rng.random() < 0.5:
            S.append(t)
        else:
            S.append(r - t)
    
    return sorted(S)

# ============================================================================
# Statistics
# ============================================================================

def compute_z_score(observed, control_values):
    """Compute z-score: (observed - mean) / std (sample std, ddof=1)."""
    arr = np.array(control_values, dtype=float)
    mean_val = float(np.mean(arr))
    std_val = float(np.std(arr, ddof=1))
    if std_val == 0:
        return 0.0, mean_val, std_val
    z = (observed - mean_val) / std_val
    return z, mean_val, std_val

# ============================================================================
# Main Execution
# ============================================================================

def main():
    # Certified curves: (p, a, b, r)
    curves = [
        (509, 1, 17, 503),
        (613, 1, 9, 577),
        (733, 1, 7, 701),
        (857, 1, 6, 809),
        (977, 2, 5, 929),
        (1093, 1, 6, 1123)
    ]
    
    K = 50  # number of matched controls per curve
    results = []
    
    print("=" * 80)
    print("T-10777: Three-term AP and additive energy of negation-free low-x subsets")
    print("=" * 80)
    
    for curve_idx, (p, a, b, r) in enumerate(curves):
        print(f"\n{'='*80}")
        print(f"Curve {curve_idx+1}/6: p={p}, a={a}, b={b}, r={r}")
        print(f"{'='*80}")
        
        # 1. Certify curve
        print("1. Certifying curve...")
        cert = certify_curve(p, a, b, r)
        print(f"   Non-singular (disc={cert['discriminant']}): {cert['non_singular']}")
        print(f"   p prime: {cert['p_prime']}")
        print(f"   r prime: {cert['r_prime']}")
        print(f"   Order correct (|E|={cert['computed_order']}): {cert['order_correct']}")
        print(f"   Trace: {cert['trace']}")
        
        if not all([cert['non_singular'], cert['p_prime'], cert['r_prime'], cert['order_correct']]):
            print(f"   ERROR: Curve certification failed!")
            sys.exit(1)
        
        # 2. Find generator
        print("2. Finding generator...")
        G = find_generator(p, a, b, r)
        if G is None:
            print("   ERROR: Could not find generator!")
            sys.exit(1)
        print(f"   Generator G = {G}")
        verify = ec_mul(r, G, a, p)
        print(f"   r*G = {verify} (should be None/O)")
        
        # 3. Build dlog map
        print("3. Building discrete log map...")
        dlog = build_dlog_map(G, a, p, r)
        print(f"   Mapped {len(dlog)} points (including negations)")
        
        # 4. Build A^+_p
        print("4. Building negation-free low-x factor base A^+_p...")
        U = build_A_plus(p, a, b, r, dlog)
        m = len(U)
        print(f"   |U| = m = {m}")
        print(f"   U = {U[:20]}{'...' if m > 20 else ''}")
        
        # 5. Verify negation-free
        print("5. Verifying negation-free property...")
        nf_ok, bad_u = verify_negation_free(U, r)
        print(f"   U ∩ (-U) = ∅: {nf_ok}")
        if not nf_ok:
            print(f"   ERROR: Found u={bad_u} with -u in U!")
            sys.exit(1)
        
        # 6. Compute T3 and E2 (brute force + Fourier verification)
        print("6. Computing T3 and E2...")
        verif = verify_fourier_identities(U, r)
        print(f"   T3 (brute): {verif['T3_brute']}")
        print(f"   T3 (Fourier): {verif['T3_fourier']:.6f}")
        print(f"   T3 error: {verif['T3_error']:.2e} {'OK' if verif['T3_ok'] else 'FAIL'}")
        print(f"   E2 (brute): {verif['E2_brute']}")
        print(f"   E2 (Fourier): {verif['E2_fourier']:.6f}")
        print(f"   E2 error: {verif['E2_error']:.2e} {'OK' if verif['E2_ok'] else 'FAIL'}")
        
        if not (verif['T3_ok'] and verif['E2_ok']):
            print("   ERROR: Fourier identity verification failed!")
            sys.exit(1)
        
        T3_obs = verif['T3_brute']
        E2_obs = verif['E2_brute']
        
        # 7. Generate K matched negation-free random controls
        print(f"7. Generating {K} matched negation-free random controls...")
        T3_controls = []
        E2_controls = []
        
        for k in range(K):
            seed = 1000 * curve_idx + k + 1  # Deterministic seeds
            S = generate_negation_free_control(m, r, seed)
            
            # Verify control is negation-free
            nf_ok_ctrl, _ = verify_negation_free(S, r)
            if not nf_ok_ctrl:
                print(f"   WARNING: Control {k} not negation-free!")
            
            # Compute T3 and E2 for control
            verif_ctrl = verify_fourier_identities(S, r)
            if not (verif_ctrl['T3_ok'] and verif_ctrl['E2_ok']):
                print(f"   WARNING: Control {k} Fourier verification failed!")
            
            T3_controls.append(verif_ctrl['T3_brute'])
            E2_controls.append(verif_ctrl['E2_brute'])
        
        print(f"   T3 controls: mean={np.mean(T3_controls):.4f}, std={np.std(T3_controls, ddof=1):.4f}")
        print(f"   E2 controls: mean={np.mean(E2_controls):.4f}, std={np.std(E2_controls, ddof=1):.4f}")
        
        # 8. Compute z-scores
        z_T3, mu_T3, sigma_T3 = compute_z_score(T3_obs, T3_controls)
        z_E2, mu_E2, sigma_E2 = compute_z_score(E2_obs, E2_controls)
        
        print(f"   T3: observed={T3_obs}, z={z_T3:.6f}")
        print(f"   E2: observed={E2_obs}, z={z_E2:.6f}")
        
        # Store curve results
        curve_result = {
            'curve_idx': curve_idx + 1,
            'p': p,
            'a': a,
            'b': b,
            'r': r,
            'm': m,
            'T3_obs': T3_obs,
            'E2_obs': E2_obs,
            'T3_controls': T3_controls,
            'E2_controls': E2_controls,
            'mu_T3': mu_T3,
            'sigma_T3': sigma_T3,
            'z_T3': z_T3,
            'mu_E2': mu_E2,
            'sigma_E2': sigma_E2,
            'z_E2': z_E2,
            'fourier_T3_error': verif['T3_error'],
            'fourier_E2_error': verif['E2_error']
        }
        results.append(curve_result)
    
    # 9. Pooled Stouffer scores
    print(f"\n{'='*80}")
    print("POOLED STOUFFER SCORES")
    print(f"{'='*80}")
    
    z_T3_list = [r['z_T3'] for r in results]
    z_E2_list = [r['z_E2'] for r in results]
    
    Z_pool_T3 = sum(z_T3_list) / math.sqrt(6)
    Z_pool_E2 = sum(z_E2_list) / math.sqrt(6)
    
    print(f"Per-curve z(T3): {[f'{z:.6f}' for z in z_T3_list]}")
    print(f"Per-curve z(E2): {[f'{z:.6f}' for z in z_E2_list]}")
    print(f"Z_pool(T3) = (1/√6) * Σ z_i = {Z_pool_T3:.6f}")
    print(f"Z_pool(E2) = (1/√6) * Σ z_i = {Z_pool_E2:.6f}")
    
    # 10. Final verdict
    print(f"\n{'='*80}")
    print("FINAL VERDICT")
    print(f"{'='*80}")
    
    # Check per-curve thresholds: |z_i| ≤ 3.0
    per_curve_T3_ok = all(abs(z) <= 3.0 for z in z_T3_list)
    per_curve_E2_ok = all(abs(z) <= 3.0 for z in z_E2_list)
    
    # Check pooled thresholds: |Z_pool| ≤ 2.5
    pooled_T3_ok = abs(Z_pool_T3) <= 2.5
    pooled_E2_ok = abs(Z_pool_E2) <= 2.5
    
    print(f"Per-curve |z_i(T3)| ≤ 3.0: {per_curve_T3_ok}")
    for i, z in enumerate(z_T3_list):
        print(f"  Curve {i+1}: z={z:.6f} {'OK' if abs(z) <= 3.0 else 'FAIL'}")
    
    print(f"Per-curve |z_i(E2)| ≤ 3.0: {per_curve_E2_ok}")
    for i, z in enumerate(z_E2_list):
        print(f"  Curve {i+1}: z={z:.6f} {'OK' if abs(z) <= 3.0 else 'FAIL'}")
    
    print(f"Pooled |Z_pool(T3)| ≤ 2.5: {pooled_T3_ok} (Z={Z_pool_T3:.6f})")
    print(f"Pooled |Z_pool(E2)| ≤ 2.5: {pooled_E2_ok} (Z={Z_pool_E2:.6f})")
    
    all_ok = per_curve_T3_ok and per_curve_E2_ok and pooled_T3_ok and pooled_E2_ok
    
    if all_ok:
        verdict = "SUPPORTED"
        print(f"\n>>> HYPOTHESIS {verdict} <<<")
    else:
        verdict = "REFUTED"
        print(f"\n>>> HYPOTHESIS {verdict} <<<")
    
    # 11. Output JSON result
    output = {
        'task': 'T-10777',
        'outcome': verdict.lower(),
        'curves': results,
        'pooled': {
            'Z_pool_T3': Z_pool_T3,
            'Z_pool_E2': Z_pool_E2,
            'per_curve_z_T3': z_T3_list,
            'per_curve_z_E2': z_E2_list,
            'per_curve_T3_ok': per_curve_T3_ok,
            'per_curve_E2_ok': per_curve_E2_ok,
            'pooled_T3_ok': pooled_T3_ok,
            'pooled_E2_ok': pooled_E2_ok
        },
        'verdict': verdict,
        'all_thresholds_met': all_ok
    }
    
    # Save detailed results
    with open('verify_results.json', 'w') as f:
        json.dump(output, f, indent=2)
    
    print(f"\nDetailed results saved to verify_results.json")
    print(json.dumps(output, ensure_ascii=False))
    
    return 0 if all_ok else 1

if __name__ == "__main__":
    sys.exit(main())