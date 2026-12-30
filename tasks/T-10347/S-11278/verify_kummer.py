#!/usr/bin/env python3
"""
Verify T-10347 results: independent check of gap>=14 scalars.

For each claimed (p,a,b,r,N,n,d) with gap>=14, verifies that:
1. The curve y^2=x^3+a*x+b over F_p has #E(F_p)=r (prime) and |p+1-r|<sqrt(2p).
2. P is a generator of order r.
3. The matrix at d has a nontrivial null vector over F_p.
4. The matrix at d-1 does NOT have a nontrivial null vector (minimality).
5. d <= floor(N/2) - 14.
"""

import math
import json
import sys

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
    r = pow(a, (p-1)//2, p)
    return p-1 if r == p-1 else r

def count_points(a, b, p):
    count = 1
    for x in range(p):
        rhs = (x*x*x + a*x + b) % p
        lr = legendre(rhs, p)
        if lr == 0:
            count += 1
        elif lr == 1:
            count += 2
    return count

def modinv(x, p):
    return pow(x % p, p-2, p)

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        m = (3*x1*x1 + a) * modinv(2*y1, p) % p
    else:
        m = (y2 - y1) * modinv((x2 - x1) % p, p) % p
    x3 = (m*m - x1 - x2) % p
    y3 = (m*(x1 - x3) - y1) % p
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

def gf_rank(matrix, p):
    if not matrix or not matrix[0]:
        return 0
    rows = len(matrix); cols = len(matrix[0])
    m = [[v % p for v in row] for row in matrix]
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
    return gf_rank(matrix, p) < len(matrix[0])

def build_matrix(xs, sigmas, N, p, d):
    matrix = []
    for i in range(1, N+1):
        xi = xs[i]; si = sigmas[i]
        row = []
        pow_x = 1
        for j in range(d+1):
            row.append(pow_x)
            pow_x = (pow_x * xi) % p
        pow_x = 1
        for j in range(d+1):
            row.append((-si * pow_x) % p)
            pow_x = (pow_x * xi) % p
        matrix.append(row)
    return matrix

def main():
    with open("results.json") as f:
        data = json.load(f)

    violations = 0
    checked = 0

    for g in data["gap14_found"]:
        p = g["p"]; a = g["a"]; b = g["b"]; r = g["r"]; N = g["N"]
        n = g["n"]; d = g["d"]; gap = g["gap"]
        threshold = N // 2 - 14

        checked += 1
        errors = []

        # 1. Verify curve properties
        if (4*a*a*a + 27*b*b) % p == 0:
            errors.append("singular curve")
        r_check = count_points(a, b, p)
        if r_check != r:
            errors.append(f"#E={r_check} != r={r}")
        if not is_prime(r):
            errors.append(f"r={r} not prime")
        if abs(p + 1 - r) >= math.sqrt(2*p):
            errors.append(f"Hasse bound violated: |{p}+1-{r}|={abs(p+1-r)} >= sqrt(2*{p})={math.sqrt(2*p):.2f}")
        if N != (r-1)//2:
            errors.append(f"N={N} != (r-1)/2={(r-1)//2}")
        if d > threshold:
            errors.append(f"d={d} > threshold={threshold}")
        if gap != (N//2) - d:
            errors.append(f"gap={gap} != {N//2}-{d}={N//2-d}")

        # 2. Find generator and compute x-coords
        P = None
        for x in range(p):
            rhs = (x*x*x + a*x + b) % p
            if rhs == 0:
                cand = (x, 0)
                if ec_mul(r, cand, a, p) is None:
                    P = cand; break
            else:
                for y in range(p):
                    if (y*y) % p == rhs:
                        cand = (x, y)
                        if ec_mul(r, cand, a, p) is None:
                            P = cand; break
                if P: break
        if P is None:
            errors.append("no generator found")
        else:
            # Verify P has exact order r
            if ec_mul(r, P, a, p) is not None:
                errors.append("P does not have order r")
            # Compute x(kP) for k=1..N
            xs = [0]*(N+1)
            Q = None
            for k in range(1, N+1):
                Q = ec_add(Q, P, a, p)
                xs[k] = Q[0]
            # Compute sigmas
            sigmas = [0]*(N+1)
            for i in range(1, N+1):
                m = (n*i) % r
                if m == 0:
                    sigmas[i] = None
                else:
                    rep = min(m, r-m)
                    sigmas[i] = xs[rep]

            # 3. Check null vector at d
            matrix_d = build_matrix(xs, sigmas, N, p, d)
            if not has_null_vector(matrix_d, p):
                errors.append(f"no null vector at d={d}")

            # 4. Check minimality: no null vector at d-1 (if d>0)
            if d > 0:
                matrix_dm1 = build_matrix(xs, sigmas, N, p, d-1)
                if has_null_vector(matrix_dm1, p):
                    errors.append(f"null vector exists at d={d-1}, so d={d} is not minimal")

        if errors:
            violations += 1
            print(f"FAIL p={p},a={a},b={b},r={r},N={N},n={n},d={d}: {errors}")
        else:
            print(f"OK   p={p},a={a},b={b},r={r},N={N},n={n},d={d},gap={gap}")

    print(f"\nVerified {checked} gap>=14 claims, {violations} violations")
    print("ALL VERIFIED" if violations == 0 else f"{violations} VIOLATIONS FOUND")
    return 0 if violations == 0 else 1

if __name__ == "__main__":
    sys.exit(main())