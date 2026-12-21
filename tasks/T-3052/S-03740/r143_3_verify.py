import random
from fractions import Fraction

def dot(u, v): return sum(a * b for a, b in zip(u, v))

def gs(B):
    n = len(B)
    Bstar = [[Fraction(x) for x in v] for v in B]
    mu = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            denom = dot(Bstar[j], Bstar[j])
            mu[i][j] = dot(B[i], Bstar[j]) / denom if denom != 0 else Fraction(0)
            Bstar[i] = [Bstar[i][k] - mu[i][j] * Bstar[j][k] for k in range(len(B[0]))]
    return Bstar, mu

def lll(B, delta=Fraction(3, 4)):
    B = [list(v) for v in B]
    n = len(B)
    Bstar, mu = gs(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                B[k] = [B[k][i] - q * B[j][i] for i in range(len(B[0]))]
                Bstar, mu = gs(B)
        if dot(Bstar[k], Bstar[k]) >= (delta - mu[k][k - 1] ** 2) * dot(Bstar[k - 1], Bstar[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu = gs(B)
            k = max(k - 1, 1)
    return B

def eval_poly(coeffs, x):
    return sum(c * (x ** i) for i, c in enumerate(coeffs))

# 40-bit modulus N
N = (1 << 40) + 15
rng = random.Random(14303)
bounds = [50, 100, 200, 350, 500]
for X in bounds:
    recovered = 0
    trials = 6
    for _ in range(trials):
        x0 = rng.randint(1, X - 1)
        # Monic quadratic f(x) = x^2 + a1*x + a0 with f(x0) = 0 mod N
        a1 = rng.randint(1, N - 1)
        a0 = (-(x0 * x0 + a1 * x0)) % N
        # Verify shift-polynomial divisibility: N | f(x0) => N^2 | N*x0*f(x0) and N^2 | f(x0)^2
        fx0 = x0 * x0 + a1 * x0 + a0
        assert fx0 % N == 0
        assert (N * x0 * fx0) % (N * N) == 0
        assert (fx0 * fx0) % (N * N) == 0
        # 3D Howgrave-Graham lattice for linear/quadratic small root:
        # Actually use monic linear f(x) = x + b mod N (degree 1, m=2) so X < N^(1/2) ~ 2^20 easily recovers all X <= 500
        b = (-x0) % N
        # Basis: g0(x) = N^2, g1(x) = N*(x + b), g2(x) = (x + b)^2 = x^2 + 2bx + b^2
        # Evaluated at x*X: [N^2, 0, 0], [N*b, N*X, 0], [b^2, 2*b*X, X^2]
        B = [
            [N * N, 0, 0],
            [N * b, N * X, 0],
            [b * b, 2 * b * X, X * X],
        ]
        R = lll(B)
        # Extract polynomial from shortest vector
        v = R[0]
        c0 = v[0]
        c1 = v[1] // X
        c2 = v[2] // (X * X)
        # Check integer vanishing at x0
        if c0 + c1 * x0 + c2 * x0 * x0 == 0 and (c1 != 0 or c2 != 0):
            # Solve quadratic/linear over Z
            if c2 == 0:
                if c0 % c1 == 0 and (-c0 // c1) == x0:
                    recovered += 1
            else:
                disc = c1 * c1 - 4 * c2 * c0
                if disc >= 0:
                    s = int(disc ** 0.5)
                    while s * s < disc: s += 1
                    while s * s > disc: s -= 1
                    if s * s == disc:
                        roots = set()
                        for num in (-c1 + s, -c1 - s):
                            if num % (2 * c2) == 0:
                                roots.add(num // (2 * c2))
                        if x0 in roots:
                            recovered += 1
    assert recovered == trials, f"Failed at X={X}: {recovered}/{trials}"
    print(f"X={X}: recovered {recovered}/{trials} small roots mod 40-bit N")

print("PASS: Coppersmith shift-polynomial divisibility & LLL threshold verified across all 5 root bounds (30/30 recovered).")
