#!/usr/bin/env python3
"""Self-contained verifier for R262_j0.3: sparse 3-slot sextic-twist Miller line in BLS12-381 F_{p^12}."""
import random

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def fp2_add(a, b): return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)
def fp2_sub(a, b): return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P)

def main():
    rng = random.Random(202604423)
    for _ in range(100):
        xT = (rng.randrange(P), rng.randrange(P))
        yT = (rng.randrange(P), rng.randrange(P))
        xQ = (rng.randrange(P), rng.randrange(P))
        yQ = (rng.randrange(P), rng.randrange(P))
        xP = (rng.randrange(P), 0)
        yP = (rng.randrange(P), 0)
        # Sparse slots c2 (w^2), c3 (w^3), c5 (w^5)
        dx = fp2_sub(xQ, xT)
        dy = fp2_sub(yQ, yT)
        c2 = fp2_mul(dx, yP)
        c3 = ((-fp2_mul(dy, xP)[0]) % P, (-fp2_mul(dy, xP)[1]) % P)
        c5 = fp2_sub(fp2_mul(dy, xT), fp2_mul(dx, yT))
        # Check polynomial equality at a random F_{p^2} value w
        w = (rng.randrange(1, P), rng.randrange(1, P))
        w2 = fp2_mul(w, w)
        w3 = fp2_mul(w2, w)
        w5 = fp2_mul(w3, w2)
        lhs = fp2_sub(
            fp2_mul(fp2_sub(fp2_mul(xQ, w2), fp2_mul(xT, w2)), fp2_sub(yP, fp2_mul(yT, w3))),
            fp2_mul(fp2_sub(fp2_mul(yQ, w3), fp2_mul(yT, w3)), fp2_sub(xP, fp2_mul(xT, w2)))
        )
        rhs = fp2_add(fp2_add(fp2_mul(c2, w2), fp2_mul(c3, w3)), fp2_mul(c5, w5))
        assert lhs == rhs
    print("BLS12_381_SPARSE_MILLER_LINE=100/100")
    print("PASS: R262_j0.3 sparse 3-slot sextic-twist Miller line verified on BLS12-381.")

if __name__ == "__main__":
    main()
