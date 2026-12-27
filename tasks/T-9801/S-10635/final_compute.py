"""
Final computation of z_rho for T-9801.
c(P) = x([2]P), the x-coordinate of P doubled.
"""

import math


def legendre_symbol(a, p):
    if a % p == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    if ls == p - 1:
        return -1
    return 1


def tonelli_shanks(n, p):
    if n % p == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    while True:
        if t == 1 % p:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1 % p:
            temp = (temp * temp) % p
            i += 1
        exp = 2 ** (m - i - 1)
        b = pow(c, exp, p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


class EC:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            if y1 == 0:
                return None
            lam = (3 * pow(x1, 2, p) + self.a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def double(self, P):
        if P is None:
            return None
        x1, y1 = P
        p = self.p
        if y1 == 0:
            return None
        lam = (3 * pow(x1, 2, p) + self.a) * pow(2 * y1, -1, p) % p
        x3 = (lam * lam - 2 * x1) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def find_affine_points(self):
        points = []
        p = self.p
        a = self.a
        b = self.b
        for x in range(p):
            rhs = (pow(x, 3, p) + a * x + b) % p
            ls = legendre_symbol(rhs, p)
            if ls == 1:
                y = tonelli_shanks(rhs, p)
                points.append((x, y))
                if y != 0 and y != p - y:
                    points.append((x, p - y))
        return points


curves = [
    {"id": 1, "p": 4001, "a": 1, "b": 27},
    {"id": 2, "p": 8009, "a": 1, "b": 77},
    {"id": 3, "p": 12007, "a": 1, "b": 28},
    {"id": 4, "p": 16001, "a": 1, "b": 26},
]


def pearson_z(x_vals, c_vals):
    n = len(x_vals)
    if n < 2:
        return float('nan')
    mean_x = sum(x_vals) / n
    mean_c = sum(c_vals) / n
    num = sum((x - mean_x) * (c - mean_c) for x, c in zip(x_vals, c_vals))
    den_x = math.sqrt(sum((x - mean_x) ** 2 for x in x_vals))
    den_c = math.sqrt(sum((c - mean_c) ** 2 for c in c_vals))
    if den_x == 0 or den_c == 0:
        return float('nan')
    rho = num / (den_x * den_c)
    if abs(rho) >= 1.0:
        return 0 if rho == 1 else float('nan')
    z = rho * math.sqrt(n - 2) / math.sqrt(1 - rho ** 2)
    return z


results = []
for curve_info in curves:
    idx = curve_info["id"]
    p = curve_info["p"]
    a = curve_info["a"]
    b = curve_info["b"]
    
    print(f"=== Curve {idx}: y^2 = x^3 + x + {b} over F_{p} ===")
    
    ec = EC(p, a, b)
    points = ec.find_affine_points()
    
    x_vals = []
    c_vals = []
    for P in points:
        P2 = ec.double(P)
        if P2 is not None:
            x_vals.append(P[0])
            c_vals.append(P2[0])
    
    z_rho = pearson_z(x_vals, c_vals)
    n = len(x_vals)
    rho = (z_rho / math.sqrt(n - 2)) / math.sqrt(1 + (z_rho ** 2) / (n - 2))  # inverse formula
    
    abs_z = abs(z_rho)
    meets_criteria = abs_z <= 3
    
    print(f"  Affine points: {len(points)}, Points with valid double: {n}")
    print(f"  Pearson rho: {rho:.6f}")
    print(f"  z_rho: {z_rho:.6f}")
    print(f"  |z_rho|: {abs_z:.6f}")
    print(f"  |z_rho| <= 3? {meets_criteria}")
    
    results.append({
        "curve": idx,
        "p": p,
        "b": b,
        "n_affine": len(points),
        "n_valid": n,
        "rho": rho,
        "z_rho": z_rho,
        "abs_z_rho": abs_z,
        "meets_criteria": meets_criteria,
    })

print("\n=== SUMMARY ===")
support_count = sum(1 for r in results if r["meets_criteria"])
print(f"Curves with |z_rho| <= 3: {support_count} / 4")
print(f"Curves with |z_rho| > 3: {4 - support_count} / 4")

if support_count >= 3:
    print("CONCLUSION: Hypothesis SUPPORTED (at most one curve has |z_rho| > 3)")
else:
    print("CONCLUSION: Hypothesis REFUTED (at least two curves have |z_rho| > 3)")

for r in results:
    print(f"  Curve {r['curve']} (p={r['p']}, b={r['b']}): |z_rho| = {r['abs_z_rho']:.6f}, meets criteria = {r['meets_criteria']}")
