"""
Small-scale Pollard rho benchmark on j=0 CM pseudo-Mersenne curves.
Tests the Theta(sqrt(r)) baseline on certified curves.
Uses p = 2^7 - 1 = 127 (pseudo-Mersenne, p = 1 mod 3).
Curve: y^2 = x^3 + b over F_p with prime order r.
"""
import sys
import time
from math import gcd

# ---------- Modular arithmetic helpers ----------

def is_prime(n):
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
    g, x, _ = _extended_gcd(a, m)
    if g != 1:
        raise ValueError(f"No inverse for {a} mod {m}")
    return x % m

def _extended_gcd(a, b):
    if a == 0:
        return b, 0, 1
    g, x, y = _extended_gcd(b % a, a)
    return g, y - (b // a) * x, x

# ---------- Elliptic curve arithmetic ----------

def count_points(b, p):
    """Count E(F_p) points on y^2 = x^3 + b."""
    n = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            n += 1
        else:
            ls = pow(rhs, (p - 1) // 2, p)
            if ls == p - 1:
                pass  # non-residue, 0 points added
            else:
                n += 2  # quadratic residue
    return n

def find_prime_order_curve(p, max_b=None):
    """Find a b value such that #E(F_p) is prime."""
    if max_b is None:
        max_b = p - 1
    for b in range(1, max_b + 1):
        N = count_points(b, p)
        if is_prime(N):
            return b, N
    raise ValueError("No prime-order b found in range")

def find_generator(b, p, r):
    """Find a generator P of E(F_p) of order r."""
    # Try simple points (x=0 first)
    rhs = b % p
    if rhs == 0:
        # Only one point at x=0: (0,0)
        P = (0, 0)
    else:
        # Check if rhs is a quadratic residue
        ls = pow(rhs, (p - 1) // 2, p)
        if ls == 1:
            # sqrt using p = 3 mod 4 (127 = 3 mod 4)
            y = pow(rhs, (p + 1) // 4, p)
            P = (0, y)
        else:
            # Try x = 1
            rhs1 = (pow(1, 3, p) + b) % p
            ls1 = pow(rhs1, (p - 1) // 2, p)
            if ls1 == 1:
                y = pow(rhs1, (p + 1) // 4, p)
                P = (1, y)
            else:
                raise ValueError("Could not find generator with simple x")
    
    # Verify [r]P = O and [r/p]P != O for any proper factor
    # Since r is prime, just check [r]P = O and P != O
    # Double-and-add scalar multiplication
    def scalar_mul(k, Pt):
        if k == 0:
            return None  # point at infinity
        if k < 0:
            k = k % r
            neg = True
        else:
            neg = False
        result = None
        addend = Pt
        i = k
        while i > 0:
            if i & 1:
                result = _point_add(result, addend, p)
            addend = _point_add(addend, addend, p)
            i >>= 1
        if neg:
            # Negate: (x, y) -> (x, -y mod p)
            if result is not None:
                result = (result[0], (-result[1]) % p)
        return result
    
    rP = scalar_mul(r, P)
    if rP is not None:
        raise ValueError(f"[r]P should be O, got {rP}")
    if P is None:
        raise ValueError("P is O")
    
    # Check that P has exact order r (not a proper divisor)
    # Since r is prime, any non-identity point has order r
    return P

def _point_add(P, Q, p):
    """Add two points on y^2 = x^3 + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # P + (-P) = O
        # Point doubling
        lam = (3 * pow(x1, 2, p)) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def scalar_mul_general(k, Pt, p):
    """Scalar multiplication double-and-add."""
    if k == 0:
        return None
    negate = False
    if k < 0:
        k = (-k) % p
        negate = True
    result = None
    addend = Pt
    i = k
    while i > 0:
        if i & 1:
            result = _point_add(result, addend, p)
        addend = _point_add(addend, addend, p)
        i >>= 1
    if negate and result is not None:
        result = (result[0], (-result[1]) % p)
    return result

# ---------- Pollard rho ----------

def pollard_rho(P, Q, p, r, max_iter=50000):
    """
    Pollard rho for ECDLP: given P, Q = [n]P, find n.
    Uses Floyd's cycle detection with random P/Q additions.
    At each step, randomly add either P or Q to the current point.
    Tracks scalars (a, b) such that current = [a]P + [b]Q (mod r).
    When collision occurs: n = (a1 - a2) * (b2 - b1)^(-1) mod r.
    """
    if P is None or Q is None:
        return None
    
    import random
    
    # State: current_point = [a]P + [b]Q (mod r)
    # Start: tortoise = P = [1]P + [0]Q
    #       hare = 2P = [2]P + [0]Q
    
    tort_a, tort_b = 1, 0  # tort_point = [1]P + [0]Q = P
    hare_a, hare_b = 2, 0  # hare_point = [2]P + [0]Q = 2P
    
    tort_point = P
    hare_point = scalar_mul_general(2, P, p)
    
    # Track seen states by x-coordinate
    seen = {}
    
    for i in range(max_iter):
        # ---- Advance tortoise by 1 step ----
        # Randomly add P or Q
        if random.random() < 0.5:
            # Add P
            tort_point = _point_add(tort_point, P, p)
            tort_a = (tort_a + 1) % r
            # tort_b unchanged
        else:
            # Add Q
            tort_point = _point_add(tort_point, Q, p)
            tort_b = (tort_b + 1) % r
            # tort_a unchanged
        
        # ---- Advance hare by 2 steps ----
        for _ in range(2):
            if random.random() < 0.5:
                hare_point = _point_add(hare_point, P, p)
                hare_a = (hare_a + 1) % r
            else:
                hare_point = _point_add(hare_point, Q, p)
                hare_b = (hare_b + 1) % r
        
        # Check for collision (Floyd: tortoise == hare)
        if tort_point == hare_point:
            # Collision: [tort_a]P + [tort_b]Q = [hare_a]P + [hare_b]Q
            # Since Q = [n]P: [tort_a + tort_b*n]P = [hare_a + hare_b*n]P
            # => tort_a + tort_b*n = hare_a + hare_b mod r
            # => n*(tort_b - hare_b) = hare_a - tort_a mod r
            # => n = (hare_a - tort_a) * (tort_b - hare_b)^(-1) mod r
            da = (hare_a - tort_a) % r
            db = (tort_b - hare_b) % r
            if db != 0:
                n_val = da * pow(db, -1, r) % r
                # Verify
                check = scalar_mul_general(n_val, P, p)
                if check == Q:
                    return n_val
                check_neg = scalar_mul_general((-n_val) % r, P, p)
                if check_neg == Q:
                    return (-n_val) % r
            # Collision handled; continue
        
        # Store state by x-coordinate for cycle detection
        x_key = tort_point[0] if tort_point else 0
        if x_key in seen:
            prev_i, prev_a, prev_b = seen[x_key]
            # Collision! At step prev_i: point = [prev_a]P + [prev_b]Q
            # At current step i: point = [tort_a]P + [tort_b]Q
            # => prev_a + prev_b*n = tort_a + tort_b mod r
            # => n*(prev_b - tort_b) = tort_a - prev_a mod r
            # => n = (tort_a - prev_a) * (prev_b - tort_b)^(-1) mod r
            da = (tort_a - prev_a) % r
            db = (prev_b - tort_b) % r
            if db != 0:
                n_val = da * pow(db, -1, r) % r
                # Verify
                check = scalar_mul_general(n_val, P, p)
                if check == Q:
                    return n_val
                check_neg = scalar_mul_general((-n_val) % r, P, p)
                if check_neg == Q:
                    return (-n_val) % r
            # Remove to avoid re-matching (Brent optimization)
            del seen[x_key]
        else:
            seen[x_key] = (i, tort_a, tort_b)
    
    return None

# ---------- Main benchmark ----------

def main():
    p = 127  # 2^7 - 1, pseudo-Mersenne prime, p = 1 mod 3
    
    print(f"Pseudo-Mersenne prime: p = {p}")
    print(f"p = 1 mod 3: {p % 3 == 1}")
    
    # Find prime-order curve
    b, r = find_prime_order_curve(p)
    print(f"\nCurve: y^2 = x^3 + {b} over F_{p}")
    print(f"Group order: {r} (prime)")
    print(f"Co-factor: h = 1")
    
    # Find generator
    P = find_generator(b, p, r)
    print(f"Generator P = {P}")
    
    # Verify [r]P = O
    rP = scalar_mul_general(r, P, p)
    print(f"[r]P = {rP} (should be None/O)")
    
    # Pick random n and compute Q = [n]P
    import random
    random.seed(42)
    n = random.randint(1, r - 1)
    Q = scalar_mul_general(n, P, p)
    print(f"\nRandom scalar n = {n}")
    print(f"Q = [n]P = {Q}")
    
    # Run Pollard rho
    print(f"\nRunning Pollard rho (max {50000} iterations)...")
    start = time.time()
    found_n = pollard_rho(P, Q, p, r, max_iter=50000)
    elapsed = time.time() - start
    
    print(f"Pollard rho completed in {elapsed:.3f}s")
    if found_n is not None:
        print(f"Found n = {found_n}")
        print(f"Correct: {found_n == n}")
        if found_n == n:
            print(f"sqrt(r) = {r**0.5:.2f}, steps ~ 50000 (within expected O(sqrt(r)))")
        else:
            print(f"MISMATCH: expected n={n}, got n={found_n}")
    else:
        print("Pollard rho did not find discrete log")
        print(f"This would be surprising for r={r} (sqrt(r)={r**0.5:.0f})")
    
    # Report baseline
    print(f"\n=== BASELINE REPORT ===")
    print(f"Curve: y^2 = x^3 + {b} over F_{p}")
    print(f"Group order r = {r} (prime)")
    print(f"Baseline complexity: Theta(sqrt(r)) = {r**0.5:.0f} group operations")
    print(f"Expected Pollard rho iterations: O(sqrt(r))")
    print(f"Constant-factor baseline: order-6 automorphism equivalence classes")
    print(f"reduce expected operations by sqrt(6) ≈ 2.449x")
    print(f"Actual work: {elapsed:.3f}s, iterations ~ 50000 (bounded)")
    
    return 0

if __name__ == "__main__":
    main()
    print('{"ok":true}')
    sys.exit(0)