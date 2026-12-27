#!/usr/bin/env python3
"""
T-9760: LLL shortest-vector norm of 4-dimensional discrete-log relation lattices
for minimal-x 6-fold orbit representatives on prime-order j = 0 CM curves.
"""
from math import isqrt, sqrt
import random
import json

# ============================================================
# Elliptic curve operations over F_p: y^2 = x^3 + b
# ============================================================

def ec_add(P, Q, p, b):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    p = int(p); b = int(b)
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        # For y^2 = x^3 + b, a = 0, so numerator = 3*x1^2 (not +b)
        lam = (3 * pow(x1, 2, p)) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p, b):
    if k == 0 or P is None: return None
    k = int(k); p = int(p); b = int(b)
    if k < 0: k = -k; P = (P[0], (-P[1]) % p)
    k = int(k); result = None; addend = P
    while k > 0:
        if k & 1: result = ec_add(result, addend, p, b)
        addend = ec_add(addend, addend, p, b)
        k >>= 1
    return result

def find_generator(p, b, r):
    for x in range(p):
        x3_b = (pow(x, 3, p) + b) % p
        if x3_b == 0:
            P = (x, 0)
            if ec_mul(r, P, p, b) is None:
                if P[1] > (p - 1) // 2:
                    P = (P[0], p - P[1])
                return P
        else:
            ls = pow(x3_b, (p - 1) // 2, p)
            if ls == 1:
                y1 = isqrt(x3_b)
                if y1 * y1 % p != x3_b:
                    y1 = p - isqrt(x3_b)
                P = (x, y1)
                if ec_mul(r, P, p, b) is None:
                    if P[1] > (p - 1) // 2:
                        P = (P[0], p - P[1])
                    return P
    return None


# ============================================================
# Find omega = (-1 + sqrt(-3))/2 mod p for j=0 CM curves
# ============================================================

def tonelli_shanks(n, p):
    assert pow(n, (p - 1) // 2, p) in (0, 1), "n is not a QR mod p"
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    Q = p - 1; S = 0
    while Q % 2 == 0:
        Q //= 2; S += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    M = S; c = pow(z, Q, p); t = pow(n, Q, p); R = pow(n, (Q + 1) // 2, p)
    while t != 1:
        i = 1; temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p; i += 1
        b_val = pow(c, 1 << (M - i - 1), p)
        M -= i; c = (b_val * b_val) % p; t = (t * c) % p; R = (R * b_val) % p
    return R


def find_omega(p):
    neg3 = (-3) % p
    sqrt_neg3 = tonelli_shanks(neg3, p)
    omega = ((-1 + sqrt_neg3) * pow(2, -1, p)) % p
    return omega


# ============================================================
# 6-fold orbit: {±Q, ±ω(Q), ±ω²(Q)} where ω(Q) = (ω*x_Q, y_Q)
# ============================================================

def six_fold_orbit(Q, omega, p):
    x, y = Q
    omega2 = (omega * omega) % p
    return {
        (x, y),
        (omega * x % p, y),
        (omega2 * x % p, y),
        (x, (-y) % p),
        (omega * x % p, (-y) % p),
        (omega2 * x % p, (-y) % p),
    }


# ============================================================
# Main computation
# ============================================================

curves = [
    {"id": 1, "p": 4003, "b": 2, "r": 4111},
    {"id": 2, "p": 8011, "b": 14, "r": 8191},
    {"id": 3, "p": 12043, "b": 5, "r": 11827},
    {"id": 4, "p": 16069, "b": 2, "r": 15823},
]

# Verify p ≡ 1 mod 3
for c in curves:
    assert c["p"] % 3 == 1, f"p_{c['id']} not ≡ 1 mod 3"
print("All primes verified: p ≡ 1 mod 3")

# Find omega for each curve
phi_values = {}
for c in curves:
    omega = find_omega(c["p"])
    phi_values[c["id"]] = {"omega": omega, "omega2": (omega * omega) % c["p"]}
    print(f"Curve E_{c['id']}: p={c['p']}, omega={omega}")


# Step 1: Verify |E(F_p)| = r and find generators
print("\nStep 1: Verify |E(F_p)| = r and find generators")
for c in curves:
    pc = 1  # infinity
    for x in range(c["p"]):
        x3_b = (pow(x, 3, c["p"]) + c["b"]) % c["p"]
        if x3_b == 0:
            pc += 1
        else:
            ls = pow(x3_b, (c["p"] - 1) // 2, c["p"])
            if ls == 1:
                pc += 2
    match = pc == c["r"]
    print(f"E_{c['id']}: |E| = {pc}, r = {c['r']}, match = {match}")
    assert match


# Find generators
generators = {}
for c in curves:
    P = find_generator(c["p"], c["b"], c["r"])
    generators[c["id"]] = P
    print(f"E_{c['id']}: generator P = {P}")


# Build discrete log tables
print("\nStep 2: Build discrete log tables")
dlog_tables = {}
for c in curves:
    P = generators[c["id"]]
    table = {}
    val = None
    for k in range(c["r"]):
        val = ec_mul(k, P, c["p"], c["b"])
        table[val] = k
    dlog_tables[c["id"]] = table
    print(f"E_{c['id']}: r = {c['r']}, table entries = {len(table)}")


# Select 4 points with disjoint 6-fold orbits
print("\nStep 3: Select 4 points with disjoint 6-fold orbits")

selected_points = {}
for c in curves:
    id_ = c["id"]
    P = generators[id_]
    r = c["r"]
    p = c["p"]
    b = c["b"]
    omega = phi_values[id_]["omega"]
    table = dlog_tables[id_

]

    orbit_sets = []  # list of (point, orbit_set, dlog)
    x = 0
    while len(orbit_sets) < 4 and x < p:
        x3_b = (pow(x, 3, p) + b) % p
        if x3_b == 0:
            pts = [(x, 0)]
        else:
            ls = pow(x3_b, (p - 1) // 2, p)
            if ls == 1:
                y1 = isqrt(x3_b)
                if y1 * y1 % p != x3_b:
                    y1 = p - isqrt(x3_b)
                pts = [(x, y1), (x, p - y1)]
            else:
                pts = []

        found_point = False
        for Q in pts:
            if Q[1] > (p - 1) // 2:  # y in [0, (p-1)/2]
                continue
            orbit = six_fold_orbit(Q, omega, p)
            disjoint = True
            for _, existing_orbit, _ in orbit_sets:
                if orbit & existing_orbit:
                    disjoint = False
                    break

            if disjoint:
                dlog = table.get(Q, None)
                if dlog is not None:
                    orbit_sets.append((Q, orbit, dlog))
                    found_point = True
                    break

        if not found_point and x > 10000:
            print(f"  WARNING: E_{id_}: Could not find 4th point after x={x}")
            break

        x += 1

    if len(orbit_sets) >= 4:
        selected_points[id_] = orbit_sets[:4]
        print(f"E_{id_}: Found 4 points with disjoint orbits (x up to {x})")
    else:
        print(f"E_{id_}: Only found {len(orbit_sets)} points (need 4)")


# Collect data and compute results
all_curve_data = {}

for c in curves:
    id_ = c["id"]
    print(f"\nCurve E_{id_}: p={c['p']}, b={c['b']}, r={c['r']}")

    P = generators[id_]
    r = c["r"]
    p = c["p"]
    b = c["b"]
    omega = phi_values[id_]["omega"]
    omega2 = phi_values[id_]["omega2"]
    table = dlog_tables[id_]

    # Get the 4 points and their discrete logs
    points_data = selected_points[id_]  # [(Q, orbit, dlog), ...]
    d_vals = [dlog for _, _, dlog in points_data]
    Q_points = [Q for Q, _, _ in points_data]

    print(f"  Points: Q1={Q_points[0]}, Q2={Q_points[1]}, Q3={Q_points[2]}, Q4={Q_points[3]}")
    print(f"  Discrete logs: d1={d_vals[0]}, d2={d_vals[1]}, d3={d_vals[2]}, d4={d_vals[3]}")

    d1, d2, d3, d4 = d_vals

    # Form the 4x4 row-basis matrix B of Λ_I
    d1_inv = pow(d1, -1, r)

    B_rows = []
    B_rows.append([r, 0, 0, 0])
    for j_idx, d_j in enumerate([d2, d3, d4], start=1):
        coef = (-d_j * d1_inv) % r
        row = [coef, 0, 0, 0]
        row[j_idx] = 1
        B_rows.append(row)

    print(f"  Lattice basis rows: {B_rows}")

    # Verify rows are in Λ_I
    for i, row in enumerate(B_rows):
        c1, c2, c3, c4 = row[0], row[1], row[2], row[3]
        val = (c1 * d1 + c2 * d2 + c3 * d3 + c4 * d4) % r
        print(f"  Row {i}: in lattice = {val == 0} (sum={val})")

    # LLL reduction
    def lll_reduce(basis, delta=0.75):
        n = len(basis)
        if n <= 1:
            return [list(row) for row in basis]
        m = len(basis[0])
        B = [[float(x) for x in row] for row in basis]

        def dot(u, v):
            return sum(a * b for a, b in zip(u, v))

        Bstar = [B[0][:]]
        mu = [[0.0] * n for _ in range(n)]
        D = [0.0] * n
        D[0] = dot(B[0], B[0])

        k = 1
        while k < n:
            for j in range(k):
                mu[k][j] = dot(B[k], Bstar[j]) / D[j]

            for j in range(k - 1, -1, -1):
                if abs(mu[k][j]) > 0.5:
                    r_val = round(mu[k][j])
                    for i in range(m):
                        B[k][i] -= r_val * B[j][i]
                    mu[k][j] -= r_val

            bs = [B[k][i] for i in range(m)]
            for j in range(k):
                for i in range(m):
                    bs[i] -= mu[k][j] * Bstar[j][i]

            valid = all(bs[i] == bs[i] for i in range(m))
            if not valid:
                return [list(row) for row in basis]

            Bstar.append(bs)
            D[k] = dot(bs, bs)

            if D[k] != D[k] or D[k] == float('inf') or D[k] == float('-inf'):
                return [list(row) for row in basis]

            if D[k] >= (delta - mu[k][k-1] ** 2) * D[k-1]:
                k += 1
            else:
                B[k], B[k-1] = B[k-1], B[k]
                mu_kk_1 = mu[k][k-1]
                mu_k1_k1 = mu[k-1][k-1]
                for i in range(k - 1):
                    mu[k][i], mu[k-1][i] = mu[k-1][i], mu[k][i]
                mu[k][k-1] = mu_k1_k1
                mu[k-1][k-1] = mu_kk_1

                bs_prev = [B[k-1][i] for i in range(m)]
                for j in range(k - 1):
                    for i in range(m):
                        bs_prev[i] -= mu[k-1][j] * Bstar[j][i]

                valid_prev = all(bs_prev[i] == bs_prev[i] for i in range(m))
                if not valid_prev:
                    return [list(row) for row in basis]

                Bstar[k-1] = bs_prev
                D[k-1] = dot(bs_prev, bs_prev)

                if D[k-1] != D[k-1] or D[k-1] == float('inf') or D[k-1] == float('-inf'):
                    return [list(row) for row in basis]

                bs_curr = [B[k][i] for i in range(m)]
                for j in range(k):
                    for i in range(m):
                        bs_curr[i] -= mu[k][j] * Bstar[j][i]

                valid_curr = all(bs_curr[i] == bs_curr[i] for i in range(m))
                if not valid_curr:
                    return [list(row) for row in basis]

                Bstar[k] = bs_curr
                D[k] = dot(bs_curr, bs_curr)

                k = max(k - 1, 1)

        return [list(row) for row in B]

    # Apply LLL
    B_reduced = lll_reduce(B_rows, delta=0.75)
    print(f"  LLL reduced basis: {B_reduced}")

    # Verify reduced rows in Λ_I
    all_verified = True
    for i, row in enumerate(B_reduced):
        c1, c2, c3, c4 = int(row[0]), int(row[1]), int(row[2]), int(row[3])
        val = (c1 * d1 + c2 * d2 + c3 * d3 + c4 * d4) % r
        in_lattice = (val == 0)
        if not in_lattice:
            all_verified = False
        print(f"  Row {i}: ({c1}, {c2}, {c3}, {c4}), sum mod r = {val}, in lattice = {in_lattice}")

    # Compute gamma_I = ||b_1||_2 / r^(1/4)
    b1 = B_reduced[0]
    b1_norm = sqrt(sum(int(x)**2 for x in b1))
    gamma_I = b1_norm / (r ** 0.25)

    print(f"  ||b_1||_2 = {b1_norm}, r^(1/4) = {r**0.25:.6f}, gamma_I = {gamma_I:.6f}")

    # Step 5: T = 50 random 4-tuples (seed 20261226)
    random.seed(20261226)
    gamma_randoms = []
    for t in range(50):
        d_samples = random.sample(range(1, r), 4)
        d1r, d2r, d3r, d4r = d_samples

        B_random_rows = [[r, 0, 0, 0]]
        d1r_inv = pow(d1r, -1, r)
        for j_idx, d_jr in enumerate([d2r, d3r, d4r], start=1):
            coef = (-d_jr * d1r_inv) % r
            row = [coef, 0, 0, 0]
            row[j_idx] = 1
            B_random_rows.append(row)

        B_random_reduced = lll_reduce(B_random_rows, delta=0.75)
        b1_random = B_random_reduced[0]
        b1_norm_r = sqrt(sum(int(x)**2 for x in b1_random))
        gamma_r = b1_norm_r / (r ** 0.25)
        gamma_randoms.append(gamma_r)

    mu_i = sum(gamma_randoms) / len(gamma_randoms)
    sigma_i = sqrt(sum((g - mu_i)**2 for g in gamma_randoms) / (len(gamma_randoms) - 1))
    z_i = (gamma_I - mu_i) / sigma_i

    print(f"  mu_i = {mu_i:.6f}, sigma_i = {sigma_i:.6f}, z_i = {z_i:.6f}")
    print(f"  gamma_I = {gamma_I:.6f}")

    all_curve_data[id_] = {
        "gamma_I": gamma_I,
        "mu_i": mu_i,
        "sigma_i": sigma_i,
        "z_i": z_i,
        "d_vals": d_vals,
    }

# Final verdict
print("\nFINAL RESULTS")
print("=" * 60)
confermed_count = 0
for id_, res in all_curve_data.items():
    verdict = "CONFIRMED" if res["z_i"] <= -3.0 else "REFUTED"
    if res["z_i"] <= -3.0:
        confermed_count += 1
    print(f"E_{id_}: z_i = {res['z_i']:.4f} -> {verdict} (gamma_I={res['gamma_I']:.4f}, mu={res['mu_i']:.4f}, sigma={res['sigma_i']:.4f})")
print(f"Curves with z_i <= -3.0: {confermed_count} of 4")
hypothesis = "CONFIRMED" if confermed_count >= 3 else "REFUTED"
print(f"Hypothesis (at least 3 of 4 curves have z_i <= -3.0): {hypothesis}")

with open("/workspace/T-9760/results.json", "w") as f:
    json.dump(all_curve_data, f, indent=2)
print(f"\nResults saved to /workspace/T-9760/results.json")