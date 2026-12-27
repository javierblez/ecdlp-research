#!/usr/bin/env python3
"""
T-9788: Test Legendre-symbol bias of the reduced 4-division polynomial
conditioned on k mod 4 along scalar orbits.

Four prime-order curves y^2 = x^3 + x + b over F_p.

Output:
 - base point P (smallest x>=0, 0<y<p/2, order r)
 - exact mu_{0}, mu_{non0}, per-residue means for k mod 4 in {0,1,2,3}
 - z-score z_i for each curve
 - verdict: supports if >=3 curves have |z_i| > 3, else falsifies.
"""

import math
from collections import defaultdict

# ----------------------------
# Modular utilities
# ----------------------------


def legendre_symbol(a, p):
    """Euler's criterion: returns 1 if QR, -1 if QNR, 0 if p|a."""
    if a % p == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    if ls == p - 1:
        return -1
    return 1


def tonelli_shanks(n, p):
    """Compute a square root of n modulo p. p prime. Returns root in [0, p-1]."""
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


# ----------------------------
# Elliptic curve arithmetic (short Weierstrass y^2 = x^3 + a*x + b over Fp)
# ----------------------------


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

    def mul(self, k, P):
        if k == 0:
            return None
        result = None
        addend = P
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return result


# ----------------------------
# Curve data
# ----------------------------


curve_infos = [
    {"id": 1, "p": 4001, "a": 1, "b": 27, "r": 4019},
    {"id": 2, "p": 8009, "a": 1, "b": 77, "r": 7919},
    {"id": 3, "p": 12007, "a": 1, "b": 28, "r": 12043},
    {"id": 4, "p": 16001, "a": 1, "b": 26, "r": 15859},
]


# ----------------------------
# Find base point P for each curve
# ----------------------------


def find_base_point(curve_info):
    p = curve_info["p"]
    a = curve_info["a"]
    b = curve_info["b"]
    r = curve_info["r"]
    ec = EC(p, a, b)
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 1:
            y = tonelli_shanks(rhs, p)
            # adjust y to be in (0, p/2)
            if y > p // 2:
                y = p - y
            if y == 0:
                continue
            P = (x, y)
            Q = ec.mul(r, P)
            if Q is None:
                return P
    return None


# Find base points
base_points = []
for info in curve_infos:
    P = find_base_point(info)
    base_points.append(P)
    print(f"Curve {info['id']}: p={info['p']}, base point P = {P}")
    if P:
        x, y = P
        print(f"  y={y}, p/2={info['p']/2}, y<p/2={y < info['p']/2}")


# Reduced 4-division polynomial ψ̃4(x) = 2x^6 + 10a x^4 + 40b x^3 - 10a^2 x^2 - 8ab x - 2a^3 - 16b^2, with a=1.
def psi_tilde_4(x, a, b, p):
    x = x % p
    term1 = (2 * pow(x, 6, p)) % p
    term2 = (10 * a * pow(x, 4, p)) % p
    term3 = (40 * b * pow(x, 3, p)) % p
    term4 = (10 * pow(a, 2, p) * pow(x, 2, p)) % p
    term5 = (8 * a * b * x) % p
    term6 = (2 * pow(a, 3, p)) % p
    term7 = (16 * pow(b, 2, p)) % p
    val = (term1 + term2 + term3 - term4 - term5 - term6 - term7) % p
    return val


# ----------------------------
# Main computation per curve
# ----------------------------


results = []

for idx, info in enumerate(curve_infos):
    p = info["p"]
    a = info["a"]
    b = info["b"]
    r = info["r"]
    P = base_points[idx]

    ec = EC(p, a, b)

    # Compute Legendre symbol chi(k) for each k = 1 .. r-1
    chi = {}
    for k in range(1, r):
        Q = ec.mul(k, P)
        if Q is None:
            # should not happen as P has order r and k<r
            print(f"Curve {info['id']}: Q is None for k={k}")
            break
        xk = Q[0]
        v = psi_tilde_4(xk, a, b, p)
        if v == 0:
            print(f"Curve {info['id']}: v_k == 0 mod p for k={k} (x={xk})")
        ls = legendre_symbol(v, p)
        chi[k] = ls  # +1 or -1

    # Partition k into S0 = k % 4 == 0, S_non0 = k % 4 != 0
    S0 = [k for k in range(1, r) if k % 4 == 0]
    Snon0 = [k for k in range(1, r) if k % 4 != 0]

    n0 = len(S0)
    nnon0 = len(Snon0)

    # Compute means
    mu0 = sum(chi[k] for k in S0) / n0 if n0 > 0 else float('nan')
    mu_non0 = sum(chi[k] for k in Snon0) / nnon0 if nnon0 > 0 else float('nan')

    # Per-residue means for k mod 4 in {0,1,2,3}
    residue_means = {}
    for residue in [0, 1, 2, 3]:
        Sk = [k for k in range(1, r) if k % 4 == residue]
        if len(Sk) > 0:
            residue_means[residue] = sum(chi[k] for k in Sk) / len(Sk)
        else:
            residue_means[residue] = float('nan')

    # Compute z-score: (mu0 - mu_non0) / sqrt(1/n0 + 1/nnon0)
    if n0 > 0 and nnon0 > 0:
        denom = math.sqrt(1/n0 + 1/nnon0)
        z = (mu0 - mu_non0) / denom
    else:
        z = float('nan')

    print(f"\nCurve {info['id']}: p={p}, r={r}")
    print(f"  n0 (k%4==0) = {n0}, nnon0 = {nnon0}")
    print(f"  mu0 = {mu0:.6f}, mu_non0 = {mu_non0:.6f}")
    print(f"  z-score z_i = {z:.6f}")
    print(f"  |z_i| > 3 ? {abs(z) > 3}")
    print(f"  per-residue means: {residue_means}")

    results.append({
        "id": info["id"],
        "p": p,
        "r": r,
        "n0": n0,
        "nnon0": nnon0,
        "mu0": mu0,
        "mu_non0": mu_non0,
        "z": z,
        "residue_means": residue_means,
    })

# ----------------------------
# Verdict
# ----------------------------


support_count = sum(1 for r in results if abs(r["z"]) > 3)
print(f"\n=== FINAL VERDICT ===")
print(f"Curves with |z_i| > 3: {support_count} / 4")
if support_count >= 3:
    print("VERDICT: Supports hypothesis (>=3 curves show significant bias).")
else:
    print("VERDICT: Falsifies hypothesis (fewer than 3 curves exceed threshold).")
