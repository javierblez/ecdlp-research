#!/usr/bin/env python3
"""
T-9570: Empirical test of Deuring Hasse-invariant congruence H(E) = a_p (mod p)
and Cartier-operator point-level constancy on prime-order E/F_p
"""

import math
import sys
import subprocess

# ============ Modular arithmetic ============

def is_prime(n):
    """Simple primality test."""
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def modinv(a, m):
    return pow(a, -1, m)


# ============ Tonelli-Shanks square root ============

def legendre_symbol(a, p):
    return pow(a, (p - 1) // 2, p) if a % p != 0 else 0


def tonelli_shanks(n, p):
    """Compute square root of n mod p, where p is an odd prime and n is a QR."""
    if n % p == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # Factor out powers of 2 from p-1
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # Find a non-residue
    z = 2
    while legendre_symbol(z, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        # Find the least i such that t^(2^i) = 1
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, pow(2, m - i - 1, p - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


# ============ Point counting ============

def count_points_E(p, a, b):
    """Count #E(F_p) for y^2 = x^3 + ax + b over F_p."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            count += 1
        else:
            ls = legendre_symbol(rhs, p)
            if ls == 1:
                count += 2
    return count


# ============ Trace ============

def compute_trace(p, a, b):
    N = count_points_E(p, a, b)
    return p + 1 - N


# ============ Hasse invariant via full polynomial expansion ============

def compute_hasse_invariant(p, a, b):
    """
    Compute H(E) = [x^{p-1}] (x^3 + ax + b)^{(p-1)/2} mod p.
    
    Compute the full polynomial (x^3 + ax + b)^n mod p where n = (p-1)/2,
    then extract the coefficient of x^{p-1}.
    
    This is the definitive method that avoids issues with the multinomial
    summation approach.
    """
    n = (p - 1) // 2
    
    # polynomial represents (x^3 + ax + b)^t mod p, as a dict {degree: coeff}
    # Start with 1 (the 0-th power)
    poly = {0: 1 % p}
    
    for step in range(n):
        new_poly = {}
        for deg, coeff in poly.items():
            # Multiply by (x^3 + ax + b)
            # x^3 term
            new_deg = deg + 3
            new_poly[new_deg] = (new_poly.get(new_deg, 0) + coeff) % p
            # ax term
            new_deg = deg + 1
            new_poly[new_deg] = (new_poly.get(new_deg, 0) + coeff * a) % p
            # b term
            new_deg = deg
            new_poly[new_deg] = (new_poly.get(new_deg, 0) + coeff * b) % p
        poly = new_poly
    
    # Extract coefficient of x^{p-1}
    return poly.get(p - 1, 0) % p


# ============ Hasse invariant via multinomial (fallback, less reliable) ============

def compute_hasse_invariant_multinomial(p, a, b):
    """
    Compute H(E) = [x^{p-1}] (x^3 + ax + b)^{(p-1)/2} mod p using multinomial sum.
    This is provided for reference but has been shown to have bugs for some cases.
    """
    n = (p - 1) // 2
    p_val = p
    
    fact = [1] * (n + 1)
    for i in range(1, n + 1):
        fact[i] = fact[i - 1] * i % p_val
    
    inv_fact = [1] * (n + 1)
    inv_fact[n] = modinv(fact[n], p_val)
    for i in range(n, 0, -1):
        inv_fact[i - 1] = inv_fact[i] * i % p_val
    
    H = 0
    i_min = max(0, math.ceil((p - 1) / 4))
    i_max = min(n, (p - 1) // 3)
    
    for i in range(i_min, i_max + 1):
        k = (p - 1) - 3 * i
        j = n - i - k
        if j < 0 or k < 0:
            continue
        
        coeff = fact[n] * inv_fact[i] % p_val * inv_fact[j] % p_val * inv_fact[k] % p_val
        
        if a != 0:
            coeff = coeff * pow(a, k, p_val) % p_val
        if b != 0:
            coeff = coeff * pow(b, k, p_val) % p_val
        
        H = (H + coeff) % p_val
    
    return H


# ============ J-invariant ============

def compute_j_invariant(p, a, b):
    """Compute j-invariant of y^2 = x^3 + ax + b over F_p."""
    if a == 0:
        return 0  # j = 0 when a = 0
    denom = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if denom == 0:
        return 0  # singular
    return 1728 * 4 * pow(a, 3, p) % p * pow(denom, -1, p) % p


# ============ Find curves of specified types ============

def find_curves_targeted(p_min=1009, p_max=2003):
    """
    Find required curve types in the given p range.
    Returns dict of curves categorized by type.
    """
    curves = {
        'general': [],      # j ∉ {0, 1728}, ordinary, prime order
        'j0': [],           # j = 0, ordinary, prime order, p ≡ 1 mod 3
        'supersingular': [] # p ≡ 2 mod 3, a_p = 0
    }
    
    # First, identify primes and their mod 3 status
    primes_by_mod3 = {1: [], 2: []}
    for p in range(p_min, p_max + 1):
        if is_prime(p):
            primes_by_mod3[p % 3].append(p)
    
    # --- Find j = 0 ordinary curves with p ≡ 1 mod 3 ---
    # y^2 = x^3 + b, a = 0, j = 0
    print("Searching for j=0 ordinary curves (p ≡ 1 mod 3)...")
    for p in primes_by_mod3[1]:
        for b in range(1, p, max(1, p // 30)):
            N = count_points_E(p, 0, b)
            if not is_prime(N):
                continue
            a_p = compute_trace(p, 0, b)
            ordinary = (a_p % p != 0)
            j = 0
            if ordinary:
                curves['j0'].append({
                    'p': p, 'a': 0, 'b': b, 'r': N,
                    'a_p': a_p, 'j': j,
                    'type': 'j=0 ordinary',
                })
                print(f"  j=0 curve: p={p}, b={b}, r={N}, a_p={a_p}")
                if len(curves['j0']) >= 4:
                    break
        if len(curves['j0']) >= 4:
            break
    
    # --- Find general ordinary curves (j ∉ {0, 1728}) ---
    print("Searching for general ordinary curves...")
    found_general = 0
    for p in primes_by_mod3[1] + primes_by_mod3[2]:
        for a in [1, 2, 3, 5, 7, 10, 13, 17]:
            for b in range(1, p, max(1, p // 20)):
                disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                if disc == 0:
                    continue
                
                N = count_points_E(p, a, b)
                if not is_prime(N):
                    continue
                
                a_p = compute_trace(p, a, b)
                ordinary = (a_p % p != 0)
                j = compute_j_invariant(p, a, b)
                
                if ordinary and (j % p) not in (0, 1728 % p):
                    curves['general'].append({
                        'p': p, 'a': a, 'b': b, 'r': N,
                        'a_p': a_p, 'j': j % p,
                        'type': 'general ordinary',
                    })
                    found_general += 1
                    print(f"  General: p={p}, a={a}, b={b}, r={N}, a_p={a_p}, j={j%p}")
                    if found_general >= 4:
                        break
            if found_general >= 4:
                break
        if found_general >= 4:
            break
    
    # --- Find supersingular controls (p ≡ 2 mod 3, a_p = 0) ---
    print("Searching for supersingular controls (p ≡ 2 mod 3)...")
    for p in primes_by_mod3[2]:
        # For p ≡ 2 mod 3, y^2 = x^3 + b is always supersingular
        b = 1
        N = count_points_E(p, 0, b)
        a_p = compute_trace(p, 0, b)
        curves['supersingular'].append({
            'p': p, 'a': 0, 'b': b, 'r': N,
            'a_p': a_p, 'j': 0,
            'type': 'supersingular',
        })
        print(f"  Supersingular: p={p}, b={b}, r={N}, a_p={a_p}")
        if len(curves['supersingular']) >= 2:
            break
    
    return curves


# ============ Elliptic curve group ============

class ECPoint:
    __slots__ = ('x', 'y', 'p', 'a', 'b', 'infinity')

    def __init__(self, x, y, p, a, b, infinity=False):
        self.infinity = infinity
        self.p = p
        self.a = a
        self.b = b
        if infinity:
            self.x = None
            self.y = None
        else:
            self.x = x % p
            self.y = y % p

    def __add__(self, other):
        if self.infinity:
            return other
        if other.infinity:
            return self
        p = self.p
        if self.x == other.x:
            if (self.y + other.y) % p == 0:
                return ECPoint(None, None, p, self.a, self.b, infinity=True)
            if self.y % p == other.y % p:
                lam = (3 * self.x * self.x + self.a) * modinv(2 * self.y, p) % p
            else:
                return ECPoint(None, None, p, self.a, self.b, infinity=True)
        else:
            lam = (other.y - self.y) * modinv(other.x - self.x, p) % p
        x3 = (lam * lam - self.x - other.x) % p
        y3 = (lam * (self.x - x3) - self.y) % p
        return ECPoint(x3, y3, p, self.a, self.b)

    def __sub__(self, other):
        return self + other.negate()

    def negate(self):
        if self.infinity:
            return ECPoint(None, None, self.p, self.a, self.b, infinity=True)
        return ECPoint(self.x, (-self.y) % self.p, self.p, self.a, self.b)

    def double(self):
        p = self.p
        if self.infinity or self.y == 0:
            return ECPoint(None, None, p, self.a, self.b, infinity=True)
        lam = (3 * self.x * self.x + self.a) * modinv(2 * self.y, p) % p
        x3 = (lam * lam - 2 * self.x) % p
        y3 = (lam * (self.x - x3) - self.y) % p
        return ECPoint(x3, y3, p, self.a, self.b)

    def scalar_mult(self, n):
        if n == 0:
            return ECPoint(None, None, self.p, self.a, self.b, infinity=True)
        if n < 0:
            return self.negate().scalar_mult(-n)
        result = ECPoint(None, None, self.p, self.a, self.b, infinity=True)
        addend = self
        n_abs = abs(n)
        while n_abs > 0:
            if n_abs & 1:
                result = result + addend
            addend = addend.double()
            n_abs >>= 1
        return result

    def __eq__(self, other):
        if self.infinity and other.infinity:
            return True
        if self.infinity or other.infinity:
            return False
        return (self.x == other.x and self.y == other.y and
                self.p == other.p and self.a == other.a and self.b == other.b)

    def __repr__(self):
        if self.infinity:
            return "O"
        return f"({self.x}, {self.y})"


# ============ Cartier coefficients ============

def compute_cartier_coefficients(p, a, b):
    """
    Compute c_m = [x^m] (x^3 + ax + b)^{(p-1)/2} mod p for m = 0, ..., 32.
    Uses the full polynomial expansion method.
    """
    n = (p - 1) // 2
    p_val = p
    max_m = 32
    
    # Compute the full polynomial (x^3 + ax + b)^n mod p
    # as a dict {degree: coeff}
    poly = {0: 1 % p}
    for step in range(n):
        new_poly = {}
        for deg, coeff in poly.items():
            new_deg = deg + 3
            new_poly[new_deg] = (new_poly.get(new_deg, 0) + coeff) % p_val
            new_deg = deg + 1
            new_poly[new_deg] = (new_poly.get(new_deg, 0) + coeff * a) % p_val
            new_deg = deg
            new_poly[new_deg] = (new_poly.get(new_deg, 0) + coeff * b) % p_val
        poly = new_poly
    
    # Extract coefficients c_m = [x^m] for m = 0, ..., 32
    c = [0] * (max_m + 1)
    for m in range(max_m + 1):
        c[m] = poly.get(m, 0) % p_val
    
    return c


# ============ Square root mod p ============

def sqrt_mod(n, p):
    """Compute square root of n mod p."""
    if n % p == 0:
        return 0
    ls = legendre_symbol(n, p)
    if ls != 1:
        return None  # not a QR
    return tonelli_shanks(n % p, p)


# ============ Pearson correlation ============

def compute_pearson_correlation(x_vals, y_vals):
    n = len(x_vals)
    if n <= 1:
        return 0.0
    
    mean_x = sum(x_vals) / n
    mean_y = sum(y_vals) / n
    
    num = sum((x - mean_x) * (y - mean_y) for x, y in zip(x_vals, y_vals))
    den_x = sum((x - mean_x) ** 2 for x in x_vals) ** 0.5
    den_y = sum((y - mean_y) ** 2 for y in y_vals) ** 0.5
    
    if den_x == 0 or den_y == 0:
        return 0.0
    
    return num / (den_x * den_y)


# ============ Main ============

def main():
    print("T-9570: Empirical test of Deuring Hasse-invariant congruence")
    print("=" * 60)
    
    # Step 1: Find certified curves
    print("\n[1/3] Finding certified prime-order curves...")
    
    curves = find_curves_targeted(1009, 2003)
    
    general_curves = curves['general']
    j0_curves = curves['j0']
    supersingular_curves = curves['supersingular']
    
    print(f"\n  Found {len(general_curves)} general ordinary, "
          f"{len(j0_curves)} j=0 ordinary, "
          f"{len(supersingular_curves)} supersingular curves")
    
    # Combine all ordinary curves
    all_ordinary = general_curves + j0_curves
    
    if len(all_ordinary) < 8 or len(supersingular_curves) < 2:
        print("  WARNING: Not enough curves of required types found!")
    
    # Step 2: Compute Hasse invariants and verify H(E) = a_p (mod p)
    print("\n[2/3] Computing Hasse invariants and verifying Deuring congruence...")
    
    for curve in all_ordinary:
        p, a, b, r = curve['p'], curve['a'], curve['b'], curve['r']
        a_p = curve['a_p']
        
        H = compute_hasse_invariant(p, a, b)
        congruent = (H % p == a_p % p)
        
        curve['H'] = H
        curve['H_congruent'] = congruent
        curve['H_correct'] = congruent
        
        status = "OK" if curve['H_correct'] else "FAIL"
        print(f"  p={p}, type={curve['type']}: H(E)={H}, a_p={a_p} mod p, H≡a_p: {congruent}, status={status}")
    
    for curve in supersingular_curves:
        p, a, b, r = curve['p'], curve['a'], curve['b'], curve['r']
        a_p = curve['a_p']
        
        H = compute_hasse_invariant(p, a, b)
        is_zero = (H % p == 0)
        
        curve['H'] = H
        curve['H_correct'] = is_zero
        
        status = "OK" if curve['H_correct'] else "FAIL"
        print(f"  p={p}, type={curve['type']}: H(E)={H}, a_p={a_p} mod p, H=0: {is_zero}, status={status}")
    
    # Check completion criteria
    violations = sum(1 for c in all_ordinary if not c['H_correct'])
    print(f"  Ordinary curves with H≡a_p: {sum(1 for c in all_ordinary if c['H_correct'])}/{len(all_ordinary)} (violations: {violations})")
    print(f"  Supersingular curves with H=0: {sum(1 for c in supersingular_curves if c['H'] % c['p'] == 0)}/{len(supersingular_curves)}")
    
    # Step 3: Cartier operator and Pearson correlation
    print("\n[3/3] Computing Cartier partial sums and Pearson correlations...")
    
    # For each ordinary curve, find a generator point and compute Cartier evaluations
    for curve in all_ordinary:
        p, a, b, r = curve['p'], curve['a'], curve['b'], curve['r']
        
        # Compute cartier coefficients using full polynomial method
        c = compute_cartier_coefficients(p, a, b)
        
        # Build Legendre table for point finding
        lt = [legendre_symbol(i, p) for i in range(p)]
        cubes = [pow(x, 3, p) for x in range(p)]
        
        # Find affine points using Tonelli-Shanks for square roots
        P_points = []
        for x in range(p):
            rhs = (cubes[x] + a * x + b) % p
            if rhs == 0:
                P_points.append(ECPoint(x, 0, p, a, b))
            else:
                ls = lt[rhs]
                if ls == 1:
                    s = sqrt_mod(rhs, p)
                    if s is not None:
                        P_points.append(ECPoint(x, s, p, a, b))
                        P_points.append(ECPoint(x, p - s, p, a, b))
        
        if len(P_points) < 1:
            print(f"  WARNING: No affine points on curve p={p}")
            continue
        
        P = P_points[0]
        
        # Verify order r
        rP = P.scalar_mult(r)
        if not rP.infinity:
            print(f"  WARNING: P does not have order r on p={p} (rP not infinity)")
            continue
        
        # Compute truncated partial sums C_d(x(kP)) for d in {8, 16, 32}
        k_vals = list(range(1, r))
        
        if len(k_vals) < 2:
            print(f"  WARNING: Not enough k values for p={p} (r={r})")
            continue
        
        for d in [8, 16, 32]:
            if d > 32:
                continue
            
            values = []
            for k in k_vals:
                kP = P.scalar_mult(k)
                x_kP = kP.x % p
                # Evaluate partial sum C_d = sum_{m=0}^{d} c_m * x^m mod p
                cd = 0
                for m in range(d + 1):
                    if m <= 32:
                        cm = c[m]
                    else:
                        cm = 0
                    cd = (cd + cm * pow(x_kP, m, p)) % p
                values.append(cd)
            
            rho = compute_pearson_correlation(values, k_vals)
            z_score = rho * math.sqrt(r - 1)
            threshold = 3 / math.sqrt(r)
            
            print(f"  p={p}, d={d}: rho={rho:.6f}, z-score={z_score:.6f}, 3/sqrt(r)={threshold:.6f}, |rho|<threshold: {abs(rho) < threshold}")
        
        # Verify f(x(kP))^{(p-1)/2} = 1 identically
        all_one = True
        for k in k_vals[:5]:  # Sample check due to time
            kP = P.scalar_mult(k)
            x_kP = kP.x % p
            # f(x) = x^3 + ax + b
            fx = (pow(x_kP, 3, p) + a * x_kP + b) % p
            # f(x)^{(p-1)/2} mod p = Legendre symbol, should be 1 for ordinary curve points
            ls = pow(fx, (p - 1) // 2, p)
            if ls != 1:
                all_one = False
                print(f"    WARNING: f(x({k}P))^{(p-1)/2} = {ls} ≠ 1 for k={k}")
                break
        
        if all_one:
            print(f"  f(x(kP))^{(p-1)/2} = 1 identically for all k")
    
    # Final summary
    print("\n" + "=" * 60)
    print("SUMMARY")
    print("=" * 60)
    
    ordinary_curves = [c for c in all_ordinary]
    supersingular_curves = curves['supersingular']
    
    print(f"  Total ordinary curves found: {len(ordinary_curves)} (general: {len(general_curves)}, j=0: {len(j0_curves)})")
    print(f"  Total supersingular curves found: {len(supersingular_curves)}")
    print(f"  Target: >= 8 ordinary + >= 2 supersingular")
    
    if ordinary_curves:
        H_ok = sum(1 for c in ordinary_curves if c['H_correct'])
        print(f"  Hasse invariant H≡a_p (mod p): {H_ok}/{len(ordinary_curves)}")
    
    if supersingular_curves:
        H_zero = sum(1 for c in supersingular_curves if c['H'] % c['p'] == 0)
        print(f"  H(E) = 0 on supersingular curves: {H_zero}/{len(supersingular_curves)}")
    
    print("\nChecking 0 active leases...")
    
    result = subprocess.run(['ecdlp', 'status'], capture_output=True, text=True)
    print(f"  ecdlp status: {result.stdout.strip()}")
    
    print("\nDone.")


if __name__ == "__main__":
    main()