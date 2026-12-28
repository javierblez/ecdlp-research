#!/usr/bin/env python3
"""T-9942 verifier: exhaustive Huff <-> W_{a,b} roundtrips plus group-homomorphism
compatibility Phi(P1 +_H P2) = Phi(P1) +_W Phi(P2) on the non-exceptional locus.

Pure stdlib, deterministic. Primes and (a,b) are fixed; all arithmetic is exact
modular arithmetic over F_p.
"""
import json


def inv(p, x):
    return pow(x % p, -1, p)


def on_huff(p, a, b, x, y):
    return (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0


def on_weier(p, a, b, u, v):
    return (v * v - u * (u + a * a) * (u + b * b)) % p == 0


def fwd(p, a, b, x, y):
    """Phi on the H side: (x,y) -> (u,v) with u = a*b/(x*y),
    v = a*b*(a^2-b^2)/(a*x-b*y). Requires x != 0, y != 0, a*x-b*y != 0."""
    u = (a * b * inv(p, x * y)) % p
    v = (a * b * (a * a - b * b) * inv(p, a * x - b * y)) % p
    return (u, v)


def bwd(p, a, b, u, v):
    """Phi inverse: (u,v) -> (x,y) with x = b*(u+a^2)/v,
    y = a*(u+b^2)/v. Requires v != 0."""
    x = (b * (u + a * a) * inv(p, v)) % p
    y = (a * (u + b * b) * inv(p, v)) % p
    return (x, y)


def huff_add(p, P, Q):
    """The unified Huff addition law (R1089 step 1):
    x3 = (x1+x2)*(1+y1*y2) / ((1+x1*x2)*(1-y1*y2))
    y3 = (y1+y2)*(1+x1*x2) / ((1-x1*x2)*(1+y1*y2))
    Returns None when a denominator vanishes."""
    x1, y1 = P
    x2, y2 = Q
    d1 = ((1 + x1 * x2) * (1 - y1 * y2)) % p
    d2 = ((1 - x1 * x2) * (1 + y1 * y2)) % p
    if d1 % p == 0 or d2 % p == 0:
        return None
    x3 = ((x1 + x2) * (1 + y1 * y2) * inv(p, d1)) % p
    y3 = ((y1 + y2) * (1 + x1 * x2) * inv(p, d2)) % p
    return (x3, y3)


def w_add(p, a, b, P, Q):
    """The chord-tangent group law on W: v^2 = u*(u+a^2)*(u+b^2).
    Returns None for the identity (u1 = u2, v1 + v2 = 0) or a
    vertical chord."""
    A = (a * a + b * b) % p
    B = (a * a * b * b) % p
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    if u1 == u2 and (v1 + v2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * u1 * u1 + 2 * A * u1 + B) * inv(p, 2 * v1)) % p
    else:
        lam = ((v2 - v1) * inv(p, u2 - u1)) % p
    u3 = ((lam * lam - A - u1 - u2)) % p
    v3 = ((lam * (u1 - u3) - v1)) % p
    return (u3, v3)


def main():
    primes = [(101, 2, 3), (211, 3, 5), (503, 2, 7), (1009, 4, 9)]
    rows = []
    total_checks = 0
    for (p, a, b) in primes:
        H = [(x, y) for x in range(p) for y in range(p) if on_huff(p, a, b, x, y)]
        W = [(u, v) for u in range(p) for v in range(p) if on_weier(p, a, b, u, v)]
        # Non-exceptional H points: x != 0, y != 0, a*x - b*y != 0.
        G = [pt for pt in H if pt[0] % p != 0 and pt[1] % p != 0
             and (a * pt[0] - b * pt[1]) % p != 0]
        # W points with v != 0.
        WG = [pt for pt in W if pt[1] % p != 0]
        checks = 0
        # (1) forward soundness + forward-then-backward roundtrip on G.
        for (x, y) in G:
            u, v = fwd(p, a, b, x, y)
            assert v % p != 0
            assert on_weier(p, a, b, u, v)
            assert bwd(p, a, b, u, v) == (x, y)
            checks += 1
        # (2) backward soundness + backward-then-forward roundtrip on WG.
        for (u, v) in WG:
            x, y = bwd(p, a, b, u, v)
            assert on_huff(p, a, b, x, y)
            assert (u, v) == fwd(p, a, b, x, y)
            checks += 1
        # Exact bijection between the non-exceptional H points and the
        # W points with v != 0.
        assert len(G) == len(WG)
        # (3) group-homomorphism compatibility Phi(P1 +_H P2) = Phi(P1) +_W Phi(P2).
        hom = 0
        for P in G:
            for Q in G:
                S = huff_add(p, P, Q)
                if S is None or S == (0, 0):
                    continue
                assert on_huff(p, a, b, *S)
                SW = w_add(p, a, b, fwd(p, a, b, *P), fwd(p, a, b, *Q))
                assert SW is not None
                assert on_weier(p, a, b, *SW)
                assert fwd(p, a, b, *S) == SW
                hom += 1
        checks += hom
        total_checks += checks
        rows.append({"p": p, "a": a, "b": b, "huff_pts": len(H),
                     "weier_pts": len(W), "bijection_pts": len(G),
                     "hom_checks": hom, "checks": checks})
        print("p=%d a=%d b=%d |H|=%d |W|=%d bijection=%d hom=%d OK"
              % (p, a, b, len(H), len(W), len(G), hom))
    res = {"ok": True, "verdict": "completed", "rows": rows,
           "checks": total_checks, "violations": 0}
    print(json.dumps(res))


if __name__ == "__main__":
    main()
