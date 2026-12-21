#!/usr/bin/env python3
"""Self-contained verifier for R197_j0.2: verifies Fp6 = Fp2[v]/(v^3 - xi)
cubic norm cofactor expansion and multiplicativity N(a*b) = N(a)*N(b)
on 20/20 BLS12-381 pairs."""

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
XI = (1, 1)

def fp2_add(x, y): return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)
def fp2_sub(x, y): return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)
def fp2_mul(x, y): return ((x[0]*y[0] - x[1]*y[1]) % P, (x[0]*y[1] + x[1]*y[0]) % P)
def fp2_sq(x): return fp2_mul(x, x)
def fp2_cube(x): return fp2_mul(fp2_sq(x), x)

def fp6_mul(a, b):
    a0, a1, a2 = a; b0, b1, b2 = b
    c0 = fp2_add(fp2_mul(a0, b0), fp2_mul(XI, fp2_add(fp2_mul(a1, b2), fp2_mul(a2, b1))))
    c1 = fp2_add(fp2_add(fp2_mul(a0, b1), fp2_mul(a1, b0)), fp2_mul(XI, fp2_mul(a2, b2)))
    c2 = fp2_add(fp2_add(fp2_mul(a0, b2), fp2_mul(a1, b1)), fp2_mul(a2, b0))
    return (c0, c1, c2)

def fp6_norm_direct(a):
    a0, a1, a2 = a
    t0 = fp2_cube(a0)
    t1 = fp2_mul(XI, fp2_cube(a1))
    t2 = fp2_mul(fp2_sq(XI), fp2_cube(a2))
    t3 = fp2_mul((3, 0), fp2_mul(XI, fp2_mul(a0, fp2_mul(a1, a2))))
    return fp2_sub(fp2_add(fp2_add(t0, t1), t2), t3)

def fp6_norm_cofactor(a):
    a0, a1, a2 = a
    c0 = fp2_sub(fp2_sq(a0), fp2_mul(XI, fp2_mul(a1, a2)))
    c1 = fp2_sub(fp2_mul(XI, fp2_sq(a2)), fp2_mul(a0, a1))
    c2 = fp2_sub(fp2_sq(a1), fp2_mul(a0, a2))
    # a0*c0 + xi*(a1*c2 + a2*c1)
    return fp2_add(fp2_mul(a0, c0), fp2_mul(XI, fp2_add(fp2_mul(a1, c2), fp2_mul(a2, c1))))

for i in range(1, 21):
    a = (((i*7+1)%P, (i*11+2)%P), ((i*13+3)%P, (i*17+4)%P), ((i*19+5)%P, (i*23+6)%P))
    b = (((i*29+7)%P, (i*31+8)%P), ((i*37+9)%P, (i*41+10)%P), ((i*43+11)%P, (i*47+12)%P))
    na = fp6_norm_direct(a)
    assert na == fp6_norm_cofactor(a)
    nb = fp6_norm_direct(b)
    assert fp6_norm_direct(fp6_mul(a, b)) == fp2_mul(na, nb)

print("PASS: BLS12-381 Fp6 cubic norm cofactor identity & multiplicativity verified on 20/20 pairs.")
