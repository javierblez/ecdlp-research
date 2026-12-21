#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R123.2 (n-torsion subgroup closure & endomorphism preservation)."""
import json
import math


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def main():
    # Find a j=0 curve over p=1 mod 6 whose order is divisible by 6 (so E[3] and E[2] are nontrivial)
    p = 109
    b = 1  # b=1 is both square and cube -> 2-torsion and 3-torsion exist!
    beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = next(c for c in range(1, p) if (c * c) % p == rhs)
            pts.append((x, y))
            pts.append((x, (-y) % p))

    t3 = [P for P in pts if ec_mul(3, P, p) is None]
    assert len(t3) >= 3
    for P in t3:
        assert ec_mul(3, ec_neg(P, p), p) is None
        phiP = None if P is None else ((beta * P[0]) % p, P[1])
        assert ec_mul(3, phiP, p) is None
        for Q in t3:
            assert ec_mul(3, ec_add(P, Q, p), p) is None
    print(json.dumps({"step": "R123.2", "p": p, "b": b, "curve_order": len(pts), "E3_size": len(t3), "all_closure_and_endo_ok": True}, indent=2))


if __name__ == "__main__":
    main()
