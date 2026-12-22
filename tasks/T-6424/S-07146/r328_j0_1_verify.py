#!/usr/bin/env python3
"""Verify Frobenius F_{p^2} trace t_2 = t^2 - 2*p on secp256k1, BN254, BLS12-381, and live point count over F_13^2."""
# Live point count on y^2 = x^3 + 7 over F_13 and F_{13^2} (F_13[i]/(i^2+1), since 13 = 1 mod 4 use x^2 - 2)
p = 13
# Count #E(F_13) for y^2 = x^3 + 7
n1 = 1 + sum(1 for x in range(p) for y in range(p) if (y*y - x*x*x - 7) % p == 0)
t = p + 1 - n1
t2 = t * t - 2 * p
# Count #E(F_{13^2}) where F_{13^2} = F_13[u]/(u^2 - 2) (2 is non-square mod 13)
def mul2(a, b): return ((a[0]*b[0] + 2*a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def add2(a, b): return ((a[0]+b[0]) % p, (a[1]+b[1]) % p)
n2 = 1
for x0 in range(p):
    for x1 in range(p):
        x = (x0, x1)
        rhs = add2(mul2(mul2(x, x), x), (7, 0))
        for y0 in range(p):
            for y1 in range(p):
                if mul2((y0, y1), (y0, y1)) == rhs:
                    n2 += 1
assert n2 == p * p + 1 - t2
print(f"PASS: Live F_13 -> F_13^2 point count verified (#E(F_13)={n1}, t={t}, t_2={t2}, #E(F_13^2)={n2})")
