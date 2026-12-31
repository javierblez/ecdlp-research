#!/usr/bin/env python3
"""
Verification script for T-10584: Frobenius-orbit invariance of prime-division 
preimage polynomials on prime-order E(F_p)
"""

import sys
from math import gcd, lcm

# Curve parameters: p, a=1, b, r (prime order), t_p
CURVES = [
    (1009, 1, 14, 1013, -3),
    (2003, 1, 20, 2083, -79),
    (4001, 1, 27, 4019, -17),
    (8009, 1, 77, 7919, 91),
    (16001, 1, 26, 15859, 143),
]

L_VALUES = [3, 5, 7]
M = 20

# ============================================================
# Polynomial arithmetic over F_p
# ============================================================

def poly_trim(poly, p):
    """Remove leading zeros."""
    while len(poly) > 1 and poly[-1] % p == 0:
        poly.pop()
    return poly

def poly_add(a, b, p):
    n = max(len(a), len(b))
    res = [(0 if i >= len(a) else a[i]) + (0 if i >= len(b) else b[i]) for i in range(n)]
    return [c % p for c in poly_trim(res, p)]

def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [(0 if i >= len(a) else a[i]) - (0 if i >= len(b) else b[i]) for i in range(n)]
    return [c % p for c in poly_trim(res, p)]

def poly_mul(a, b, p):
    if len(a) == 1 and a[0] == 0:
        return [0]
    if len(b) == 1 and b[0] == 0:
        return [0]
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            res[i+j] = (res[i+j] + ai * bj) % p
    return poly_trim(res, p)

def poly_scalar_mul(a, c, p):
    return [(ai * c) % p for ai in a]

def poly_pow(a, n, p):
    """Exponentiation by squaring."""
    if n == 0:
        return [1]
    res = [1]
    base = a[:]
    while n > 0:
        if n & 1:
            res = poly_mul(res, base, p)
        base = poly_mul(base, base, p)
        n >>= 1
    return res

def poly_divmod(a, b, p):
    """Polynomial long division over F_p. Returns (q, r) where a = q*b + r."""
    a = a[:]
    b = b[:]
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError
    deg_a = len(a) - 1
    deg_b = len(b) - 1
    if deg_a < deg_b:
        return [0], a
    lc_b = b[-1]
    lc_b_inv = pow(lc_b, p-2, p)
    q = [0] * (deg_a - deg_b + 1)
    while deg_a >= deg_b and not (len(a) == 1 and a[0] == 0):
        lc_a = a[-1]
        factor = (lc_a * lc_b_inv) % p
        deg_diff = deg_a - deg_b
        q[deg_diff] = factor
        for i in range(deg_b + 1):
            a[deg_diff + i] = (a[deg_diff + i] - factor * b[i]) % p
        a = poly_trim(a, p)
        deg_a = len(a) - 1
    return poly_trim(q, p), a

def poly_gcd(a, b, p):
    """GCD of polynomials over F_p."""
    a = poly_trim(a[:], p)
    b = poly_trim(b[:], p)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if len(a) > 0 and a[-1] != 1:
        inv = pow(a[-1], p-2, p)
        a = poly_scalar_mul(a, inv, p)
    return a

def poly_derivative(a, p):
    if len(a) <= 1:
        return [0]
    return [(i * a[i]) % p for i in range(1, len(a))]

def poly_is_squarefree(f, p):
    """Check if polynomial is squarefree over F_p."""
    f = poly_trim(f[:], p)
    if len(f) <= 1:
        return True
    df = poly_derivative(f, p)
    g = poly_gcd(f, df, p)
    return len(g) == 1 and g[0] == 1

def poly_eval(f, x, p):
    """Evaluate polynomial at x."""
    res = 0
    for c in reversed(f):
        res = (res * x + c) % p
    return res

def poly_pow_mod(base, exp, mod, p):
    """Modular exponentiation of polynomials."""
    result = [1]
    base = base[:]
    while exp > 0:
        if exp & 1:
            result = poly_mul(result, base, p)
            _, result = poly_divmod(result, mod, p)
        base = poly_mul(base, base, p)
        _, base = poly_divmod(base, mod, p)
        exp >>= 1
    return result

def poly_factor_distinct_degree(f, p):
    """
    Distinct-degree factorization over F_p.
    Returns a dict mapping degree -> list of irreducible factors of that degree.
    """
    f = poly_trim(f[:], p)
    if len(f) <= 1:
        return {}
    factors = {}
    if f[-1] != 1:
        inv = pow(f[-1], p-2, p)
        f = poly_scalar_mul(f, inv, p)
    x_poly = [0, 1]  # x
    g = f[:]
    x_power = x_poly[:]
    for d in range(1, len(f)):
        if d == 1:
            x_power = poly_pow_mod(x_poly, p, g, p)
        else:
            x_power = poly_pow_mod(x_power, p, g, p)
        h = poly_sub(x_power, x_poly, p)
        h = poly_gcd(g, h, p)
        if len(h) > 1 or (len(h) == 1 and h[0] != 1):
            factors[d] = factors.get(d, []) + [h]
            g, _ = poly_divmod(g, h, p)
            g = poly_trim(g, p)
            if len(g) <= 1:
                break
    if len(g) > 1:
        factors[len(g)] = factors.get(len(g), []) + [g]
    return factors

def poly_equal_degree_factor(f, d, p):
    """Factor a polynomial known to be product of irreducibles of degree d."""
    f = poly_trim(f[:], p)
    if len(f) == d + 1:
        return [f]
    if d == 1:
        roots = []
        for x in range(p):
            if poly_eval(f, x, p) == 0:
                roots.append(x)
        return [[(-r) % p, 1] for r in roots]
    # For d > 1, use Cantor-Zassenhaus
    import random
    while True:
        deg_f = len(f) - 1
        g = [random.randrange(p) for _ in range(deg_f)]
        g = poly_trim(g, p)
        if len(g) <= 1:
            continue
        h = poly_pow_mod(g, (p**d - 1) // 2, f, p)
        h = poly_sub(h, [1], p)
        h = poly_gcd(f, h, p)
        if len(h) > 1 and len(h) < len(f):
            f1 = h
            f2, _ = poly_divmod(f, h, p)
            f2 = poly_trim(f2, p)
            return poly_equal_degree_factor(f1, d, p) + poly_equal_degree_factor(f2, d, p)

def poly_factor_irreducible(f, p):
    """Full factorization into irreducibles."""
    f = poly_trim(f[:], p)
    if len(f) <= 1:
        return []
    ddf = poly_factor_distinct_degree(f, p)
    result = []
    for d, factors in ddf.items():
        for factor in factors:
            irreducibles = poly_equal_degree_factor(factor, d, p)
            for irr in irreducibles:
                result.append(irr)
    return result

def get_degree_multiset(f, p):
    """Get multiset of irreducible factor degrees of f over F_p."""
    factors = poly_factor_irreducible(f, p)
    degrees = sorted([len(fac) - 1 for fac in factors])
    return tuple(degrees)

def count_fp_roots(f, p):
    """Count number of roots in F_p."""
    f = poly_trim(f[:], p)
    if len(f) <= 1:
        return 0
    count = 0
    for x in range(p):
        if poly_eval(f, x, p) == 0:
            count += 1
    return count

# ============================================================
# Elliptic curve arithmetic
# ============================================================

def ec_add(P, Q, a, p):
    """Add two points on y^2 = x^3 + ax + b."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2 and y1 == y2:
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, p-2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p-2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(P, n, a, p):
    """Scalar multiplication."""
    if n == 0:
        return None
    if n < 0:
        return ec_mul((P[0], (-P[1]) % p), -n, a, p)
    result = None
    addend = P
    while n > 0:
        if n & 1:
            result = ec_add(result, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        n >>= 1
    return result

def find_generator(p, a, b):
    """Find the lexicographically smallest affine point."""
    for x in range(p):
        rhs = (x*x*x + a*x + b) % p
        if rhs == 0:
            return (x, 0)
        ls = pow(rhs, (p-1)//2, p)
        if ls == 1:
            for y in range(1, p):
                if (y * y) % p == rhs:
                    return (x, y)
    return None

# ============================================================
# Division polynomials (corrected recurrence)
# ============================================================

def division_polynomials(l, a, b, p):
    """
    Compute division polynomials f_1 through f_{l+1} for y^2 = x^3 + ax + b.
    f_n = psi_n for odd n, f_n = psi_n/y for even n.
    All f_n are polynomials in x only.
    """
    f = {}
    # f_1 = 1
    f[1] = [1]
    # f_2 = 2
    f[2] = [2]
    # f_3 = 3x^4 + 6ax^2 + 12bx - a^2
    # Coefficients: constant, x, x^2, x^3, x^4
    f[3] = poly_trim([(-a*a) % p, (12*b) % p, (6*a) % p, 0, 3], p)
    # f_4 = 4(x^6 + 5ax^4 + 20bx^3 - 5a^2x^2 - 4abx - 8b^2 - a^3)
    # Coefficients: x^0, x^1, x^2, x^3, x^4, x^5, x^6
    f[4] = poly_trim([
        (-8*b*b - a*a*a) % p,   # x^0: -8b^2 - a^3
        (-4*a*b) % p,           # x^1: -4ab
        (-5*a*a) % p,           # x^2: -5a^2
        (20*b) % p,             # x^3: 20b
        (5*a) % p,              # x^4: 5a
        0,                      # x^5: 0
        1                       # x^6: 1
    ], p)
    f[4] = poly_scalar_mul(f[4], 4, p)
    
    # y^2 = x^3 + ax + b
    y2 = [b % p, a % p, 0, 1]
    y2_sq = poly_pow(y2, 2, p)  # (x^3 + ax + b)^2
    
    inv2 = pow(2, p-2, p)
    
    # Recurrence:
    # For odd 2n+1:
    #   if n even: f_{2n+1} = y2_sq * f_{n+2} * f_n^3 - f_{n-1} * f_{n+1}^3
    #   if n odd:  f_{2n+1} = f_{n+2} * f_n^3 - y2_sq * f_{n-1} * f_{n+1}^3
    # For even 2n:
    #   f_{2n} = (f_n / 2) * (f_{n+2} * f_{n-1}^2 - f_{n-2} * f_{n+1}^2)
    
    # Compute sequentially up to l+1
    for n in range(3, l+2):
        if n in f:
            continue
        if n % 2 == 1:
            # n = 2m+1, so m = (n-1)/2
            m = (n - 1) // 2
            # f_{2m+1} = ...
            if m % 2 == 0:  # m even
                term1 = poly_mul(y2_sq, poly_mul(f[m+2], poly_pow(f[m], 3, p), p), p)
                term2 = poly_mul(f[m-1], poly_pow(f[m+1], 3, p), p)
            else:  # m odd
                term1 = poly_mul(f[m+2], poly_pow(f[m], 3, p), p)
                term2 = poly_mul(y2_sq, poly_mul(f[m-1], poly_pow(f[m+1], 3, p), p), p)
            f[n] = poly_sub(term1, term2, p)
        else:
            # n = 2m, so m = n/2
            m = n // 2
            term1 = poly_mul(f[m+2], poly_pow(f[m-1], 2, p), p)
            term2 = poly_mul(f[m-2], poly_pow(f[m+1], 2, p), p)
            diff = poly_sub(term1, term2, p)
            f[n] = poly_scalar_mul(diff, inv2, p)
            f[n] = poly_mul(f[n], f[m], p)
    
    return [f[i] for i in range(1, l+2)]

def phi_polynomial(l, a, b, p):
    """Compute phi_l(x) = x*f_l^2 - f_{l-1}*f_{l+1} * (y^2 if l even else 1)?
    
    Wait: phi_l(x) = x * psi_l(x)^2 - psi_{l-1}(x) * psi_{l+1}(x)
    
    For odd l: psi_l = f_l, psi_{l-1} = y * f_{l-1}, psi_{l+1} = y * f_{l+1}
    So psi_{l-1} * psi_{l+1} = y^2 * f_{l-1} * f_{l+1} = (x^3+ax+b) * f_{l-1} * f_{l+1}
    
    For even l: psi_l = y * f_l, psi_{l-1} = f_{l-1}, psi_{l+1} = f_{l+1}
    So psi_{l-1} * psi_{l+1} = f_{l-1} * f_{l+1}
    And psi_l^2 = y^2 * f_l^2 = (x^3+ax+b) * f_l^2
    """
    f = division_polynomials(l, a, b, p)
    y2 = [b % p, a % p, 0, 1]  # x^3 + ax + b
    
    if l % 2 == 1:  # l odd
        psi_l = f[l-1]
        psi_l_sq = poly_pow(psi_l, 2, p)
        term1 = poly_mul([0, 1], psi_l_sq, p)  # x * psi_l^2
        term2 = poly_mul(y2, poly_mul(f[l-2], f[l], p), p)  # y^2 * f_{l-1} * f_{l+1}
    else:  # l even
        psi_l = f[l-1]
        psi_l_sq = poly_mul(y2, poly_pow(psi_l, 2, p), p)  # y^2 * f_l^2
        term1 = poly_mul([0, 1], psi_l_sq, p)  # x * psi_l^2
        term2 = poly_mul(f[l-2], f[l], p)  # f_{l-1} * f_{l+1}
    
    return poly_sub(term1, term2, p)

def get_psi_l_and_psi_l_sq(l, a, b, p):
    """Get psi_l and psi_l^2 for use in F_{l,Q}(x)."""
    f = division_polynomials(l, a, b, p)
    y2 = [b % p, a % p, 0, 1]
    if l % 2 == 1:
        psi_l = f[l-1]
        psi_l_sq = poly_pow(psi_l, 2, p)
    else:
        psi_l = poly_mul(y2, f[l-1], p)  # psi_l = y * f_l
        psi_l_sq = poly_mul(y2, poly_pow(f[l-1], 2, p), p)  # psi_l^2 = y^2 * f_l^2
    return psi_l, psi_l_sq

# ============================================================
# Main verification
# ============================================================

def verify_curve(p, a, b, r, t_p):
    print(f"\n{'='*60}")
    print(f"Verifying curve: p={p}, a={a}, b={b}, r={r}, t_p={t_p}")
    print(f"{'='*60}")
    
    P = find_generator(p, a, b)
    print(f"Generator P = {P}")
    
    P_r = ec_mul(P, r, a, p)
    assert P_r is None, f"P does not have order r: {P_r}"
    print(f"Verified: P has order {r}")
    
    results = {}
    
    for l in L_VALUES:
        print(f"\n  l = {l}")
        
        phi_l = phi_polynomial(l, a, b, p)
        psi_l, psi_l_sq = get_psi_l_and_psi_l_sq(l, a, b, p)
        print(f"    deg(phi_l) = {len(phi_l)-1} (expected {l*l})")
        assert len(phi_l) - 1 == l*l, f"deg(phi_l)={len(phi_l)-1} != {l*l}"
        print(f"    deg(psi_l) = {len(psi_l)-1} (expected {(l*l-1)//2})")
        
        inv_l_mod_r = pow(l, r-2, r)
        print(f"    l^(-1) mod r = {inv_l_mod_r}")
        
        degree_multisets = []
        fp_root_counts = []
        all_squarefree = True
        all_vanish = True
        
        for k in range(1, M+1):
            Q_k = ec_mul(P, k, a, p)
            x_Qk = Q_k[0]
            
            # F_{l,Q_k}(x) = phi_l(x) - x_Qk * psi_l(x)^2
            F = poly_sub(phi_l, poly_scalar_mul(psi_l_sq, x_Qk, p), p)
            
            assert len(F) - 1 == l*l, f"deg(F) = {len(F)-1}, expected {l*l}"
            
            if not poly_is_squarefree(F, p):
                all_squarefree = False
                print(f"    k={k}: F is NOT squarefree!")
            
            # x_k = x([l^{-1} mod r] Q_k)
            P_k = ec_mul(P, (k * inv_l_mod_r) % r, a, p)
            x_k = P_k[0]
            
            if poly_eval(F, x_k, p) != 0:
                all_vanish = False
                print(f"    k={k}: F(x_k) != 0! x_k={x_k}, F(x_k)={poly_eval(F, x_k, p)}")
            
            # G = F / (x - x_k)
            G, rem = poly_divmod(F, [(-x_k) % p, 1], p)
            assert rem == [0], f"Remainder not zero: {rem}"
            assert len(G) - 1 == l*l - 1, f"deg(G) = {len(G)-1}, expected {l*l-1}"
            
            deg_multiset = get_degree_multiset(G, p)
            degree_multisets.append(deg_multiset)
            
            fp_roots = count_fp_roots(G, p)
            fp_root_counts.append(fp_roots)
            
            if k <= 3:
                print(f"    k={k}: Q_k=({x_Qk},...), x_k={x_k}, deg_multiset={deg_multiset}, F_p-roots={fp_roots}")
        
        invariant = all(dm == degree_multisets[0] for dm in degree_multisets)
        roots_invariant = all(rc == fp_root_counts[0] for rc in fp_root_counts)
        
        print(f"    Degree multiset: {degree_multisets[0]}")
        print(f"    Invariant across k: {invariant}")
        print(f"    F_p-root count: {fp_root_counts[0]} (invariant: {roots_invariant})")
        print(f"    All squarefree: {all_squarefree}")
        print(f"    All vanish at x_k: {all_vanish}")
        
        # Theoretical prediction
        delta_l = (t_p * t_p - 4 * p) % l
        legendre = pow(delta_l, (l-1)//2, l) if delta_l % l != 0 else 0
        if legendre == l-1:
            legendre = -1
        
        print(f"    t_p mod l = {t_p % l}, Delta_l mod l = {delta_l}, (Delta_l/l) = {legendre}")
        
        if delta_l % l == 0:
            # Ramified case
            eig = (t_p * pow(2, l-2, l)) % l
            d = 1
            cur = eig
            while cur != 1:
                cur = (cur * eig) % l
                d += 1
            print(f"    Ramified: eigenvalue={eig}, order d={d}")
            # Two subcases possible
            # Case A: (l^2-1)/d factors of degree d
            # Case B: (l-1)/d of degree d plus (l-1)/d of degree l*d
            expected_A = [d] * ((l*l-1)//d)
            expected_B = [d] * ((l-1)//d) + [l*d] * ((l-1)//d)
            expected_A.sort()
            expected_B.sort()
            matches = tuple(expected_A) == degree_multisets[0] or tuple(expected_B) == degree_multisets[0]
            print(f"    Expected (A): {tuple(expected_A)}")
            print(f"    Expected (B): {tuple(expected_B)}")
        elif legendre == 1:
            # Elkies case
            disc = delta_l
            sqrt_disc = None
            for s in range(l):
                if (s*s) % l == disc:
                    sqrt_disc = s
                    break
            lam1 = (t_p + sqrt_disc) * pow(2, l-2, l) % l
            lam2 = (t_p - sqrt_disc) * pow(2, l-2, l) % l
            def order_in_fl(x, l):
                if x == 0:
                    return 0
                d = 1
                cur = x
                while cur != 1:
                    cur = (cur * x) % l
                    d += 1
                return d
            d1 = order_in_fl(lam1, l)
            d2 = order_in_fl(lam2, l)
            print(f"    Elkies: lambda1={lam1} (ord={d1}), lambda2={lam2} (ord={d2})")
            expected_degrees = []
            expected_degrees += [d1] * ((l-1)//d1)
            expected_degrees += [d2] * ((l-1)//d2)
            expected_degrees += [lcm(d1,d2)] * ((l-1)*(l-1)//lcm(d1,d2))
            expected_degrees.sort()
            print(f"    Expected degree multiset: {tuple(expected_degrees)}")
            matches = tuple(expected_degrees) == degree_multisets[0]
        else:
            # Atkin case
            l2_minus_1 = l*l - 1
            poly_char = [p % l, (-t_p) % l, 1]
            divisors = [d for d in range(1, l2_minus_1+1) if l2_minus_1 % d == 0]
            d_found = None
            for d in sorted([d for d in divisors if (l-1) % d != 0]):
                # d divides l^2-1 but does not divide l-1
                x_d = poly_pow_mod([0, 1], d, poly_char, l)
                x_d = poly_sub(x_d, [1], l)
                if poly_trim(x_d, l) == [0]:
                    d_found = d
                    break
            if d_found is None:
                d_found = l2_minus_1
            print(f"    Atkin: Frobenius order d = {d_found}")
            expected_degrees = [d_found] * (l2_minus_1 // d_found)
            expected_degrees.sort()
            print(f"    Expected degree multiset: {tuple(expected_degrees)}")
            matches = tuple(expected_degrees) == degree_multisets[0]
        
        print(f"    Matches theory: {matches}")
        
        # Check F_p-root count condition
        cond = (p + 1 + t_p) % l == 0
        expected_roots = l - 1 if cond else 0
        actual_roots = fp_root_counts[0]
        roots_match = actual_roots == expected_roots
        print(f"    l | (p+1+t_p)? {cond} -> expected F_p-roots: {expected_roots}, actual: {actual_roots}, match: {roots_match}")
        
        results[l] = {
            'degree_multiset': degree_multisets[0],
            'invariant': invariant,
            'fp_roots': fp_root_counts[0],
            'roots_invariant': roots_invariant,
            'all_squarefree': all_squarefree,
            'all_vanish': all_vanish,
            'theory_match': matches,
            'roots_condition_match': roots_match,
        }
    
    return results

def main():
    all_results = {}
    all_pass = True
    
    for p, a, b, r, t_p in CURVES:
        results = verify_curve(p, a, b, r, t_p)
        all_results[p] = results
        
        for l in L_VALUES:
            r_res = results[l]
            if not (r_res['invariant'] and r_res['roots_invariant'] and r_res['all_squarefree'] and r_res['all_vanish'] and r_res['theory_match'] and r_res['roots_condition_match']):
                all_pass = False
    
    print("\n" + "="*60)
    print("SUMMARY")
    print("="*60)
    for p, a, b, r, t_p in CURVES:
        print(f"\np={p}, b={b}, r={r}, t_p={t_p}")
        for l in L_VALUES:
            r_res = all_results[p][l]
            status = "PASS" if (r_res['invariant'] and r_res['roots_invariant'] and r_res['all_squarefree'] and r_res['all_vanish'] and r_res['theory_match'] and r_res['roots_condition_match']) else "FAIL"
            print(f"  l={l}: {status}  multiset={r_res['degree_multiset']}  Fp-roots={r_res['fp_roots']}  inv={r_res['invariant']}  theory={r_res['theory_match']}  roots_cond={r_res['roots_condition_match']}")
    
    if all_pass:
        print("\n*** ALL TESTS PASSED ***")
        return 0
    else:
        print("\n*** SOME TESTS FAILED ***")
        return 1

if __name__ == "__main__":
    sys.exit(main())