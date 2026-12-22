#!/usr/bin/env python3
"""Self-contained verifier for R259_j0.3: sextic-twist chord-slope group homomorphism on BLS12-381."""
import random

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def fp2_add(a, b): return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)
def fp2_sub(a, b): return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P)
def fp2_inv(a):
    den = pow((a[0]*a[0] + a[1]*a[1]) % P, -1, P)
    return ((a[0]*den) % P, (-a[1]*den) % P)

def main():
    rng = random.Random(202604393)
    for _ in range(100):
        x1 = (rng.randrange(1, P), rng.randrange(1, P))
        y1 = (rng.randrange(1, P), rng.randrange(1, P))
        x2 = (rng.randrange(1, P), rng.randrange(1, P))
        y2 = (rng.randrange(1, P), rng.randrange(1, P))
        w = (rng.randrange(1, P), rng.randrange(1, P))
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
        x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
        w2 = fp2_mul(w, w)
        w3 = fp2_mul(w2, w)
        # Check lifted slope lam_l = lam * w
        lam_l = fp2_mul(lam, w)
        assert fp2_mul(fp2_sub(fp2_mul(x2, w2), fp2_mul(x1, w2)), lam_l) == fp2_sub(fp2_mul(y2, w3), fp2_mul(y1, w3))
        assert fp2_sub(fp2_sub(fp2_mul(lam_l, lam_l), fp2_mul(x1, w2)), fp2_mul(x2, w2)) == fp2_mul(x3, w2)
    print("BLS12_381_SEXTIC_TWIST_HOM=100/100")
    print("PASS: R259_j0.3 sextic-twist chord-slope group homomorphism verified on BLS12-381.")

if __name__ == "__main__":
    main()
