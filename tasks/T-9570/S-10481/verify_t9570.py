#!/usr/bin/env python3
"""T-9570: Empirical test of Deuring Hasse-invariant congruence"""
import math
import random

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    if n % 3 == 0: return n == 3
    i, w = 5, 2
    while i * i <= n:
        if n % i == 0: return False
        i += w; w = 6 - w
    return True

def legendre_symbol(a, p):
    return pow(a, (p - 1) // 2, p)

def tonelli_shanks(n, p):
    """Square root of n mod p, p prime, n is QR mod p."""
    if n % p == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2; s += 1
    z = 2
    while legendre_symbol(z, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1: return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p; i += 1
        exp = m - i - 1
        b = pow(c, 1 << exp, p)  # exp >= 0 guaranteed by algorithm
        m = i; c = (b * b) % p
        t = (t * c) % p; r = (r * b) % p

def count_points(p, a, b):
    N = 1
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        ls = legendre_symbol(f, p)
        if ls == 1: N += 2
        elif ls == 0: N += 1
    a_p = p + 1 - N
    return N, a_p

def compute_hasse_invariant(p, a, b):
    n = (p - 1) // 2
    fact = [1] * (n + 1)
    for i in range(1, n + 1): fact[i] = fact[i-1] * i % p
    inv_fact = [1] * (n + 1)
    inv_fact[n] = pow(fact[n], p - 2, p)
    for i in range(n, 0, -1): inv_fact[i-1] = inv_fact[i] * i % p
    h = 0
    i_min = -( -(p - 1) // 4 )
    i_max = (p - 1) // 3
    for i in range(i_min, i_max + 1):
        j = p - 1 - 3 * i
        k = 2 * i - n
        if j < 0 or k < 0: continue
        coeff = fact[n] * inv_fact[i] % p * inv_fact[j] % p * inv_fact[k] % p
        term = coeff * pow(a, j, p) % p * pow(b, k, p) % p
        h = (h + term) % p
    return h

def compute_cartier_coeffs(p, a, b, max_m=32):
    n = (p - 1) // 2
    fact = [1] * (n + 1)
    for i in range(1, n + 1): fact[i] = fact[i-1] * i % p
    inv_fact = [1] * (n + 1)
    inv_fact[n] = pow(fact[n], p - 2, p)
    for i in range(n, 0, -1): inv_fact[i-1] = inv_fact[i] * i % p
    coeffs = []
    for m in range(max_m + 1):
        c_m = 0
        for i in range(m // 3 + 1):
            j = m - 3 * i
            k = n - i - j
            if k < 0: continue
            coeff = fact[n] * inv_fact[i] % p * inv_fact[j] % p * inv_fact[k] % p
            term = coeff * pow(a, j, p) % p * pow(b, k, p) % p
            c_m = (c_m + term) % p
        coeffs.append(c_m)
    return coeffs

def point_add(p, a, P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if y1 == y2:
            if y1 == 0: return None
            lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
        else:
            return None
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def compute_all_multiples(p, a, P, r):
    mults = [None] * r
    mults[0] = None
    if r > 0: mults[1] = P
    for k in range(2, r):
        mults[k] = point_add(p, a, mults[k-1], P)
    return mults

def pearson(x_vals, y_vals):
    n = len(x_vals)
    if n <= 1: return 0.0
    xm = sum(x_vals) / n; ym = sum(y_vals) / n
    num = sum((x - xm) * (y - ym) for x, y in zip(x_vals, y_vals))
    den_x = sum((x - xm)**2 for x in x_vals) ** 0.5
    den_y = sum((y - ym)**2 for y in y_vals) ** 0.5
    if den_x == 0 or den_y == 0: return 0.0
    return num / (den_x * den_y)

def find_point_on_curve(p, a, b):
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        ls = legendre_symbol(f, p)
        if ls == 1:
            y = tonelli_shanks(f, p)
            if y is not None:
                return (x, y)
        elif ls == 0:
            return (x, 0)
    return None

# =============================
# Main
# =============================

print("=== T-9570 Verification Script ===\n")

primes = [p for p in range(1009, 2004) if is_prime(p)]
print(f"Primes in range: {len(primes)} primes")

ordinary_curves = []
supersingular_curves = []

# --- Find ordinary prime-order curves ---
print("\n--- Searching for ordinary prime-order curves ---")
for p in primes:
    if len(ordinary_curves) >= 8: break
    attempts = 0
    while attempts < 60 and len(ordinary_curves) < 8:
        attempts += 1
        a = random.randint(1, p - 1)
        b = random.randint(1, p - 1)
        if (4 * a**3 + 27 * b**2) % p == 0: continue

        N, a_p = count_points(p, a, b)
        r = N
        if not is_prime(r): continue
        if a_p == 0: continue
        if a == 0 or b == 0: continue

        H = compute_hasse_invariant(p, a, b)
        congruent = (H % p) == (a_p % p)

        P = find_point_on_curve(p, a, b)
        if P is None: continue

        xP, yP = P
        f_xP = (xP * xP * xP + a * xP + b) % p
        if pow(f_xP, (p - 1) // 2, p) != 1: continue

        mults = compute_all_multiples(p, a, P, r)

        all_ok = True
        for k in range(1, r):
            kP = mults[k]
            if kP is None:
                all_ok = False; break
            xk = kP[0]
            f_xk = (xk * xk * xk + a * xk + b) % p
            if pow(f_xk, (p - 1) // 2, p) != 1:
                all_ok = False; break

        if not all_ok: continue

        ordinary_curves.append((p, a, b, r, a_p, H))

# --- Find supersingular controls ---
print("\n--- Searching for supersingular control curves ---")
for p in primes:
    if len(supersingular_curves) >= 2: break
    if p % 3 != 2: continue
    for b in range(1, p):
        a = 0
        N, a_p = count_points(p, a, b)
        if a_p != 0: continue
        H = compute_hasse_invariant(p, a, b)
        P = find_point_on_curve(p, a, b)
        if P is None: continue
        xP, yP = P
        f_xP = (xP * xP * xP + a * xP + b) % p
        val = pow(f_xP, (p - 1) // 2, p)
        if val not in (0, 1): continue
        supersingular_curves.append((p, a, b, N, a_p, H))
        break

# --- Report ---
print("\n" + "="*60)
print("ORDINARY CURVES")
print("="*60)
for p, a, b, r, a_p, H in ordinary_curves:
    print(f"p={p:4d}, a={a}, b={b}, r={r}, a_p={a_p}, H={H:4d}, H≡a_p(mod p): {H%p == a_p%p}")

print("\nSUPERINGULAR CONTROLS")
print("="*60)
for p, a, b, N, a_p, H in supersingular_curves:
    print(f"p={p:4d}, a={a}, b={b}, #E={N}, a_p={a_p}, H={H:4d}, H=0: {H==0}")

# --- Cartier partial sums and Pearson correlation ---
print("\n" + "="*60)
print("CARTIER PARTIAL SUMS & PEARSON CORRELATION")
print("="*60)

for p, a, b, r, a_p, H in ordinary_curves:
    print(f"\nCurve p={p}, a={a}, b={b}, r={r}")
    P = find_point_on_curve(p, a, b)
    mults = compute_all_multiples(p, a, P, r)
    c_coeffs = compute_cartier_coeffs(p, a, b, max_m=32)
    for d in [8, 16, 32]:
        k_vals = list(range(1, r))
        C_vals = []
        for k in k_vals:
            kP = mults[k]
            xk = kP[0]
            c_val = 0
            for m in range(d + 1):
                c_val = (c_val + c_coeffs[m] * pow(xk, m, p)) % p
            C_vals.append(c_val)
        rho = pearson(k_vals, C_vals)
        z = rho * math.sqrt(r - 1)
        cond = abs(rho) < 3 / math.sqrt(r)
        print(f"  d={d}: rho={rho:.6f}, z-score={z:.6f}, |rho|<3/sqrt(r)={cond}")

print("\n=== Done ===")
