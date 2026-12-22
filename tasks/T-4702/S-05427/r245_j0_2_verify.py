#!/usr/bin/env python3
"""Self-contained verifier for R245_j0.2: dual 3-isogeny 729-rescaling and [3]P composition on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7

def ec_add(p1, p2):
    if p1 is None: return p2
    if p2 is None: return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def phi3(x, y, b):
    X = ((pow(x, 3, P) + 4 * b) * pow(x, -2, P)) % P
    Y = (y * (pow(x, 3, P) - 8 * b) * pow(x, -3, P)) % P
    return X, Y

def main():
    rng = random.Random(202604252)
    # secp256k1 generator G
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    inv9 = pow(9, -1, P)
    inv27 = pow(27, -1, P)
    cur = (Gx, Gy)
    for _ in range(40):
        x, y = cur
        # Forward 3-isogeny: E_7 -> E_{-189}
        X1, Y1 = phi3(x, y, B)
        assert (Y1 * Y1 - (pow(X1, 3, P) - 27 * B)) % P == 0
        # Dual 3-isogeny: E_{-189} -> E_{729*7}
        X2, Y2 = phi3(X1, Y1, (-27 * B) % P)
        assert (Y2 * Y2 - (pow(X2, 3, P) + 729 * B)) % P == 0
        # Rescaling back to E_7 via (X2/9, Y2/27) -> equals [3](x, y) (up to sign of Y -> actually -3P or +3P)
        x3 = (X2 * inv9) % P
        y3 = (Y2 * inv27) % P
        # Algebraic rescaling check
        assert ((27 * y3) ** 2 - ((9 * x3) ** 3 + 729 * B)) % P == (729 * (y3 ** 2 - (x3 ** 3 + B))) % P == 0
        # Check against [3]P = P + 2P (phi_hat(phi(P)) = [3]P or [-3]P depending on sqrt(-3) choice; here -3P)
        p3 = ec_add(cur, ec_add(cur, cur))
        assert x3 == p3[0] and (y3 == p3[1] or (y3 + p3[1]) % P == 0)
        cur = ec_add(cur, (Gx, Gy))
    print("DUAL_3ISOG_COMPOSITION_CHECKS=40/40")
    print("PASS: R245_j0.2 dual 3-isogeny 729-rescaling isomorphism verified.")

if __name__ == "__main__":
    main()
