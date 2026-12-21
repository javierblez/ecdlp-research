#!/usr/bin/env python3
"""R112.1 pure-Python stdlib verifier: Smart's p-adic lift exact ECDLP recovery
on anomalous curves (#E(F_p) = p) using Hensel lift to Z/p^2Z."""
import json, random

def ec_add_mod(P, Q, a, mod):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, mod) % mod
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)

def ec_mul_mod(k, P, a, mod):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add_mod(R, Q, a, mod)
        Q = ec_add_mod(Q, Q, a, mod)
        k >>= 1
    return R

def hensel_lift_point(P, a, b, p):
    # Lift P=(x,y) on y^2 = x^3 + a*x + b (mod p) to mod p^2
    x, y = P
    p2 = p * p
    f = (y * y - (x * x * x + a * x + b)) % p2
    assert f % p == 0
    # Adjust y -> y + t*p so (y + t*p)^2 = y^2 + 2*y*t*p = x^3 + a*x + b (mod p^2)
    t = (-(f // p) * pow(2 * y, -1, p)) % p
    yl = (y + t * p) % p2
    assert (yl * yl - (x * x * x + a * x + b)) % p2 == 0
    return (x, yl)

def smart_dlog(P, Q, a, b, p):
    p2 = p * p
    # Choose non-canonical lift of curve (a, b + p) if needed; standard (a, b) works when non-canonical
    Pl = hensel_lift_point(P, a, b, p)
    Ql = hensel_lift_point(Q, a, b, p)
    # Compute p * Pl and p * Ql in E(Z/p^2Z) (using projective or affine since p*Pl is in E_1(Q_p)!)
    # Use homogeneous projective coordinates (X:Y:Z) mod p^2 so no division by p occurs!
    def proj_add(A, B):
        X1, Y1, Z1 = A; X2, Y2, Z2 = B
        if Z1 % p2 == 0 and X1 % p2 == 0: return B
        if Z2 % p2 == 0 and X2 % p2 == 0: return A
        u1 = (Y2 * Z1) % p2; u2 = (Y1 * Z2) % p2
        v1 = (X2 * Z1) % p2; v2 = (X1 * Z2) % p2
        if v1 == v2:
            if u1 != u2: return (0, 1, 0)
            # double
            w = (3 * X1 * X1 + a * Z1 * Z1) % p2
            s = (Y1 * Z1) % p2
            B_ = (X1 * Y1 * s) % p2
            h = (w * w - 8 * B_) % p2
            X3 = (2 * h * s) % p2
            Y3 = (w * (4 * B_ - h) - 8 * Y1 * Y1 * s * s) % p2
            Z3 = (8 * s * s * s) % p2
            return (X3, Y3, Z3)
        u = (u1 - u2) % p2
        v = (v1 - v2) % p2
        v2_ = (v * v) % p2; v3_ = (v2_ * v) % p2
        R_ = (v2_ * v2) % p2
        A_ = (u * u * Z1 * Z2 - v3_ - 2 * R_) % p2
        X3 = (v * A_) % p2
        Y3 = (u * (R_ - A_) - v3_ * u2) % p2
        Z3 = (v3_ * Z1 * Z2) % p2
        return (X3, Y3, Z3)
    def proj_mul(k, A):
        R = (0, 1, 0); cur = A
        while k > 0:
            if k & 1: R = proj_add(R, cur)
            cur = proj_add(cur, cur)
            k >>= 1
        return R
    pP = proj_mul(p, (Pl[0], Pl[1], 1))
    pQ = proj_mul(p, (Ql[0], Ql[1], 1))
    # Formal group parameter t = -X/Y in p*Z/p^2Z -> phi = (X / p) / Y mod p
    assert pP[0] % p == 0 and pQ[0] % p == 0 and pP[1] % p != 0 and pQ[1] % p != 0
    phiP = (-(pP[0] // p) * pow(pP[1] % p, -1, p)) % p
    phiQ = (-(pQ[0] // p) * pow(pQ[1] % p, -1, p)) % p
    assert phiP != 0
    return (phiQ * pow(phiP, -1, p)) % p

def main():
    # Find 6 small anomalous curves (#E(F_p) = p) deterministically
    def is_prime(n):
        if n < 2: return False
        for d in range(2, int(n**0.5)+1):
            if n % d == 0: return False
        return True
    rng = random.Random(11201)
    anomalous = []
    for p in range(101, 1200, 2):
        if not is_prime(p): continue
        found = False
        for a in range(1, 15):
            for b in range(1, 25):
                if (4 * a**3 + 27 * b**2) % p == 0: continue
                # Exact point count for small p
                cnt = 1
                for x in range(p):
                    rhs = (x*x*x + a*x + b) % p
                    if rhs == 0: cnt += 1
                    elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
                if cnt == p:
                    # Find a point P
                    for x in range(1, p):
                        rhs = (x*x*x + a*x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            # Tonelli-Shanks or direct search
                            for y in range(1, p):
                                if (y * y) % p == rhs:
                                    anomalous.append((p, a, b, (x, y)))
                                    found = True
                                    break
                            if found: break
                if found: break
            if found: break
        if len(anomalous) >= 6:
            break
    assert len(anomalous) == 6
    solved = 0
    for p, a, b, P in anomalous:
        for _ in range(10):
            k = rng.randrange(2, p - 1)
            Q = ec_mul_mod(k, P, a, p)
            rec = smart_dlog(P, Q, a, b, p)
            assert rec == k
            solved += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R112.1", "anomalous_curves": len(anomalous), "smart_padic_recoveries": solved,
        "no_sub_sqrt_claim": True
    }))

if __name__ == "__main__":
    main()
