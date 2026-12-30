#!/usr/bin/env python3
"""
T-10347: Test whether the Kummer-line degree gap reaches at least 14
on six next small primes p in {163,167,173,179,181,191}.

Two-phase approach:
Phase 1: Quick check at d = floor(N/2) - 14 for all scalars
Phase 2: Binary search for exact minimal d only for scalars passing phase 1
"""

import math
import json
import sys
import numpy as np

# ============ Finite field & elliptic curve ops ============

def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return n in (2, 3)
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return p - 1 if r == p - 1 else r

def count_points(a, b, p):
    count = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        lr = legendre(rhs, p)
        if lr == 0:
            count += 1
        elif lr == 1:
            count += 2
    return count

def modinv(x, p):
    return pow(x % p, p - 2, p)

def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        m = (y2 - y1) * modinv((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    result = None
    addend = P
    kk = k
    while kk > 0:
        if kk & 1:
            result = ec_add(result, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        kk >>= 1
    return result

def find_generator(a, b, r, p):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            P = (x, 0)
            if ec_mul(r, P, a, p) is None:
                return P
        else:
            for y in range(p):
                if (y * y) % p == rhs:
                    P = (x, y)
                    if ec_mul(r, P, a, p) is None:
                        return P
    return None

# ============ GF(p) matrix rank ============

def gf_rank(mat, p):
    """Rank over GF(p). mat is a list of lists, not modified."""
    if not mat or not mat[0]:
        return 0
    rows = len(mat)
    cols = len(mat[0])
    m = [[v % p for v in row] for row in mat]
    rank = 0
    for col in range(cols):
        pivot = -1
        for row in range(rank, rows):
            if m[row][col] != 0:
                pivot = row
                break
        if pivot == -1:
            continue
        m[rank], m[pivot] = m[pivot], m[rank]
        inv = modinv(m[rank][col], p)
        for c in range(cols):
            m[rank][c] = (m[rank][c] * inv) % p
        for row in range(rows):
            if row != rank and m[row][col] != 0:
                factor = m[row][col]
                for c in range(cols):
                    m[row][c] = (m[row][c] - factor * m[rank][c]) % p
        rank += 1
        if rank == rows:
            break
    return rank

def has_null_vector(matrix, p):
    if not matrix or not matrix[0]:
        return False
    cols = len(matrix[0])
    return gf_rank(matrix, p) < cols

# ============ Main computation ============

def find_curves(p):
    curves = []
    bound = math.sqrt(2 * p)
    for a in range(1, p):
        for b in range(1, p):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = count_points(a, b, p)
            if not is_prime(r):
                continue
            if abs(p + 1 - r) >= bound:
                continue
            curves.append((a, b, r))
            if len(curves) >= 2:
                return curves
    return curves

def compute_x_coords(P, N, a, p):
    xs = [0] * (N + 1)
    Q = None
    for k in range(1, N + 1):
        Q = ec_add(Q, P, a, p)
        xs[k] = Q[0]
    return xs

def compute_minimal_d(xs, sigmas, N, p, max_d):
    lo = 0
    hi = max_d
    ans = None
    while lo <= hi:
        mid = (lo + hi) // 2
        d = mid
        ncols = 2 * (d + 1)
        if ncols > N:
            ans = mid
            hi = mid - 1
            continue
        matrix = []
        for i in range(1, N + 1):
            xi = xs[i]
            si = sigmas[i]
            row = []
            pow_x = 1
            for j in range(d + 1):
                row.append(pow_x)
                pow_x = (pow_x * xi) % p
            pow_x = 1
            for j in range(d + 1):
                row.append((-si * pow_x) % p)
                pow_x = (pow_x * xi) % p
            matrix.append(row)
        if has_null_vector(matrix, p):
            ans = mid
            hi = mid - 1
        else:
            lo = mid + 1
    return ans

def check_d_threshold(xs, sigmas, N, p, d_test):
    ncols = 2 * (d_test + 1)
    if ncols > N:
        return True
    matrix = []
    for i in range(1, N + 1):
        xi = xs[i]
        si = sigmas[i]
        row = []
        pow_x = 1
        for j in range(d_test + 1):
            row.append(pow_x)
            pow_x = (pow_x * xi) % p
        pow_x = 1
        for j in range(d_test + 1):
            row.append((-si * pow_x) % p)
            pow_x = (pow_x * xi) % p
        matrix.append(row)
    return has_null_vector(matrix, p)

def main():
    primes = [163, 167, 173, 179, 181, 191]
    all_curves = []

    print("=== Step 1: Enumerate curves ===")
    for p in primes:
        curves = find_curves(p)
        print(f"p={p}: {curves}")
        sys.stdout.flush()
        for a, b, r in curves:
            N = (r - 1) // 2
            all_curves.append({"p": p, "a": a, "b": b, "r": r, "N": N})

    assert len(all_curves) == 12, f"Expected 12 curves, got {len(all_curves)}"

    print(f"\n=== Step 2: Compute minimal degrees for {len(all_curves)} curves ===")

    results = []
    gap14_found = []

    for curve_idx, curve in enumerate(all_curves):
        p = curve["p"]
        a = curve["a"]
        b = curve["b"]
        r = curve["r"]
        N = curve["N"]
        threshold = N // 2 - 14
        max_d = N // 2 - 1

        print(f"\n[Curve {curve_idx+1}/12] p={p}, a={a}, b={b}, r={r}, N={N}, threshold d<={threshold}")
        sys.stdout.flush()

        P = find_generator(a, b, r, p)
        if P is None:
            print(f"  WARNING: No generator found")
            continue
        print(f"  Generator P={P}")
        sys.stdout.flush()

        xs = compute_x_coords(P, N, a, p)

        n_min = math.isqrt((N - 1) // 2) + 1
        non_small = [n for n in range(n_min, N + 1)]
        print(f"  Non-small scalars: {len(non_small)} (n from {n_min} to {N})")
        sys.stdout.flush()

        curve_results = {
            "p": p, "a": a, "b": b, "r": r, "N": N,
            "threshold": threshold,
            "n_min": n_min,
            "scalars": []
        }

        for n in non_small:
            sigmas = [0] * (N + 1)
            for i in range(1, N + 1):
                m = (n * i) % r
                if m == 0:
                    sigmas[i] = None
                else:
                    rep = min(m, r - m)
                    sigmas[i] = xs[rep]

            # Phase 1: quick check at threshold d
            if check_d_threshold(xs, sigmas, N, p, threshold):
                # Phase 2: binary search for exact minimal d in [0, max_d]
                min_d = compute_minimal_d(xs, sigmas, N, p, max_d)
                gap = (N // 2) - min_d
                meets = min_d <= threshold
            else:
                min_d = None
                gap = None
                meets = False

            scalar_result = {
                "n": n,
                "minimal_d": min_d,
                "gap": gap,
                "meets_gap14": meets
            }
            curve_results["scalars"].append(scalar_result)

            if meets:
                gap14_found.append({
                    "p": p, "a": a, "b": b, "r": r, "N": N,
                    "n": n, "d": min_d, "gap": gap
                })
                print(f"  *** GAP>=14: n={n}, d={min_d}, gap={gap} (threshold={threshold})")
                sys.stdout.flush()

        results.append(curve_results)

    summary = {
        "task": "T-10347",
        "primes": primes,
        "curves": [{"p": c["p"], "a": c["a"], "b": c["b"], "r": c["r"], "N": c["N"]} for c in all_curves],
        "gap14_found": gap14_found,
        "hypothesis_supported": len(gap14_found) > 0,
        "total_scalars_checked": sum(len(c["scalars"]) for c in results),
        "results": results
    }

    with open("results.json", "w") as f:
        json.dump(summary, f, indent=2)

    print(f"\n=== Summary ===")
    print(f"Total curves: {len(all_curves)}")
    print(f"Total scalars checked: {summary['total_scalars_checked']}")
    print(f"Gap >= 14 found: {len(gap14_found)}")
    for g in gap14_found:
        print(f"  p={g['p']}, a={g['a']}, b={g['b']}, r={g['r']}, N={g['N']}, n={g['n']}, d={g['d']}, gap={g['gap']}")
    if not gap14_found:
        print("  None found - hypothesis NOT supported")
    print(f"Hypothesis supported: {summary['hypothesis_supported']}")
    print(f"\nResults saved to results.json")

if __name__ == "__main__":
    main()