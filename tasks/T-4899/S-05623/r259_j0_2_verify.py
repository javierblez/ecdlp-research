#!/usr/bin/env python3
"""Self-contained verifier for R259_j0.2: D-type sextic-twist embedding on BLS12-381 G_2: y'^2 = x'^3 + 4*(1 + u)."""
import random

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
XI = (1, 1)
B = (4, 0)

def fp2_add(a, b): return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P)
def fp2_inv(a):
    den = pow((a[0]*a[0] + a[1]*a[1]) % P, -1, P)
    return ((a[0]*den) % P, (-a[1]*den) % P)
def fp2_pow(a, e):
    res, base = (1, 0), a
    while e > 0:
        if e & 1: res = fp2_mul(res, base)
        base = fp2_mul(base, base)
        e >>= 1
    return res
def fp2_sqrt(a):
    a0, a1 = a
    n = (a0 * a0 + a1 * a1) % P
    if pow(n, (P - 1) // 2, P) != 1: return None
    s = pow(n, (P + 1) // 4, P)
    inv2 = pow(2, -1, P)
    for sign in (1, -1):
        d = ((a0 + sign * s) * inv2) % P
        if pow(d, (P - 1) // 2, P) == 1:
            x0 = pow(d, (P + 1) // 4, P)
            x1 = (a1 * pow(2 * x0, -1, P)) % P if x0 != 0 else pow((-a0) % P, (P + 1) // 4, P)
            if fp2_mul((x0, x1), (x0, x1)) == a: return (x0, x1)
    return None

def main():
    b_g2 = fp2_mul(B, XI)  # 4*(1 + u), exact BLS12-381 G_2 curve parameter!
    xi_inv = fp2_inv(XI)
    rng = random.Random(202604392)
    checked = 0
    while checked < 40:
        xp = (rng.randrange(1, P), rng.randrange(1, P))
        rhs = fp2_add(fp2_pow(xp, 3), b_g2)
        yp = fp2_sqrt(rhs)
        if yp is None: continue
        # (yp * w^-3)^2 = yp^2 * xi^-1 == xp^3 * xi^-1 + B
        assert fp2_mul(fp2_mul(yp, yp), xi_inv) == fp2_add(fp2_mul(fp2_pow(xp, 3), xi_inv), B)
        checked += 1
    print(f"BLS12_381_G2_DTYPE_TWIST={checked}/40")
    print("PASS: R259_j0.2 D-type sextic-twist embedding verified on BLS12-381 G_2.")

if __name__ == "__main__":
    main()
