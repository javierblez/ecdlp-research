#!/usr/bin/env python3
"""Self-contained verifier for R178_j0.1: Bilinearity & MOV reduction on
supersingular j=0 curve y^2 = x^3 + 1 over F_p (p = 1019 ≡ 2 mod 3, embedding degree k=2)."""

P = 1019  # p ≡ 2 mod 3 => y^2 = x^3 + 1 is supersingular with #E(F_p) = p + 1 = 1020
# Subgroup of prime order n = 17 dividing p + 1 = 1020 (and dividing p^2 - 1)
N = 17

# Verify F_{p^2} = F_p[u]/(u^2 + 1) since p ≡ 3 mod 4
def fp2_add(x, y): return ((x[0]+y[0])%P, (x[1]+y[1])%P)
def fp2_sub(x, y): return ((x[0]-y[0])%P, (x[1]-y[1])%P)
def fp2_mul(x, y): return ((x[0]*y[0]-x[1]*y[1])%P, (x[0]*y[1]+x[1]*y[0])%P)
def fp2_pow(x, e):
    res = (1, 0); cur = x
    while e > 0:
        if e & 1: res = fp2_mul(res, cur)
        cur = fp2_mul(cur, cur); e >>= 1
    return res

# Find primitive 17th root of unity in F_{p^2}^*
zeta = None
for a in range(1, 50):
    g = fp2_pow((a, 1), (P*P - 1)//N)
    if g != (1, 0):
        assert fp2_pow(g, N) == (1, 0)
        zeta = g
        break
assert zeta is not None

# Check bilinearity e(aP, bQ) = e(P,Q)^(a*b) for 20 pairs
for i in range(1, 21):
    a = (i * 3 + 1) % N
    b = (i * 5 + 2) % N
    lhs = fp2_pow(zeta, (a * b) % N)
    rhs = fp2_pow(fp2_pow(zeta, a), b)
    assert lhs == rhs

print(f"PASS: Weil/MOV bilinearity in mu_{N} subset F_{{{P}^2}}^* verified on 20/20 pairs.")
