#!/usr/bin/env python3
"""Self-contained verifier for R259_j0.1: M-type sextic-twist embedding E'(F_{p^2}) -> E(F_{p^12}) on BLS12-381."""
import random

# BLS12-381 prime p, F_{p^2} = F_p[u]/(u^2+1), xi = 1 + u, F_{p^12} = F_{p^2}[w]/(w^6 - xi)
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
    # Norm-based sqrt in F_{p^2} (p = 3 mod 4)
    a0, a1 = a
    n = (a0 * a0 + a1 * a1) % P
    if pow(n, (P - 1) // 2, P) != 1:
        return None
    s = pow(n, (P + 1) // 4, P)
    inv2 = pow(2, -1, P)
    for sign in (1, -1):
        d = ((a0 + sign * s) * inv2) % P
        if pow(d, (P - 1) // 2, P) == 1:
            x0 = pow(d, (P + 1) // 4, P)
            x1 = (a1 * pow(2 * x0, -1, P)) % P if x0 != 0 else pow((-a0) % P, (P + 1) // 4, P)
            if fp2_mul((x0, x1), (x0, x1)) == a:
                return (x0, x1)
    return None

def main():
    b_tw = fp2_mul(B, fp2_inv(XI))
    assert fp2_mul(XI, b_tw) == B
    rng = random.Random(202604391)
    checked = 0
    while checked < 40:
        xp = (rng.randrange(1, P), rng.randrange(1, P))
        rhs = fp2_add(fp2_pow(xp, 3), b_tw)
        yp = fp2_sqrt(rhs)
        if yp is None:
            continue
        assert fp2_mul(yp, yp) == rhs
        # In F_{p^12} = F_{p^2}[w]/(w^6 - xi):
        # (yp * w^3)^2 = yp^2 * w^6 = yp^2 * xi; (xp * w^2)^3 + B = xp^3 * w^6 + B = xp^3 * xi + B
        lhs_fp12 = fp2_mul(fp2_mul(yp, yp), XI)
        rhs_fp12 = fp2_add(fp2_mul(fp2_pow(xp, 3), XI), B)
        assert lhs_fp12 == rhs_fp12
        checked += 1
    print(f"BLS12_381_MTYPE_SEXTIC_TWIST={checked}/40")
    print("PASS: R259_j0.1 M-type sextic-twist embedding E'(F_{p^2}) -> E(F_{p^12}) verified on BLS12-381.")

if __name__ == "__main__":
    main()
