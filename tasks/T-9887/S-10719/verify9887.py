#!/usr/bin/env python3
"""T-9887: synthetic pseudo-Mersenne census of beta-orbit collapse of x-coords.

For k in {16,18,20}: p = 2^k - c prime, p = 1 mod 3, smallest c such that
some sextic twist of E: y^2 = x^3 + b over F_p has prime order (possible
orders from 4p = L^2 + 27 M^2); b = smallest >= 1 whose exactly counted
order is prime. beta = primitive cube root of unity mod p.
Exact enumeration over F_p checks:
  - x-set {x : x^3+b is a square (incl. 0)} is beta-invariant,
  - beta-orbits on the x-set have size 1 or 3 only,
  - x^3 is constant on each orbit (orbits collapse to one x^3 value),
  - counts: |x-set|, fixed points, size-3 orbits, distinct x^3 values.
Certificate per instance: generator P (order r), n, Q = [n]P, checked
exactly, plus [r]P = O and beta(P) on curve. Pure stdlib, deterministic,
flat output (no timing fields).
"""
import json, math
from collections import Counter

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n-1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def twist_orders(p):
    """Possible #E(F_p) for y^2=x^3+b, p=1 mod 3, from 4p=L^2+27M^2."""
    out, M = set(), 0
    while 27*M*M < 4*p:
        v = 4*p - 27*M*M; L = math.isqrt(v)
        if L*L == v:
            for sL in (L, -L):
                out.add(p+1+sL)
                for sM in (M, -M):
                    if (sL+9*sM) % 2 == 0: out.add(p+1+(sL+9*sM)//2)
        M += 1
    return out

def add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2 and (y1+y2) % p == 0: return None
    if P == Q: lam = 3*x1*x1 * pow(2*y1, -1, p) % p
    else: lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def mul(n, P, p):
    R = None
    while n:
        if n & 1: R = add(R, P, p)
        P = add(P, P, p); n >>= 1
    return R

def tonelli(a, p):
    if a == 0: return 0
    if p % 4 == 3: return pow(a, (p+1)//4, p)
    q, s = p-1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = next(z for z in range(2, 100) if pow(z, (p-1)//2, p) == p-1)
    M, c, t, R = s, pow(z, q, p), pow(a, q, p), pow(a, (q+1)//2, p)
    while t != 1:
        i, tt = 1, t*t % p
        while tt != 1: tt = tt*tt % p; i += 1
        bb = pow(c, 1 << (M-i-1), p)
        M, c, t, R = i, bb*bb % p, t*bb*bb % p, R*bb % p
    return R

def instance(k):
    c = 1
    while True:
        p = (1 << k) - c
        if p % 3 == 1 and is_prime(p) and \
           any(is_prime(o) for o in twist_orders(p)): break
        c += 1
    squares = bytearray(p)
    for y in range(p): squares[y*y % p] = 1
    cubes = [(x*x % p)*x % p for x in range(p)]
    cube_counts = Counter(cubes)
    b = 1
    while True:
        order = 1 + sum(cnt*(2 if (v+b) % p else 1)
                        for v, cnt in cube_counts.items() if squares[(v+b) % p])
        if is_prime(order): break
        b += 1
        assert b <= 500
    r = order
    beta = next(v for h in range(2, 100)
                if (v := pow(h, (p-1)//3, p)) != 1)
    assert beta != 1 and pow(beta, 3, p) == 1
    xset = {x for x in range(p) if squares[(cubes[x]+b) % p]}
    viol = sum(1 for x in xset if beta*x % p not in xset)
    seen, fixed, size3, other = set(), 0, 0, 0
    cube_vals = set()
    for x in xset:
        cube_vals.add(cubes[x])
        if x in seen: continue
        orb = {x, beta*x % p, beta*beta % p * x % p}
        seen |= orb
        if len({cubes[o] for o in orb}) != 1: viol += 1
        if len(orb) == 1: fixed += 1
        elif len(orb) == 3: size3 += 1
        else: other += 1; viol += 1
    if seen != xset: viol += 1
    if fixed + 3*size3 != len(xset): viol += 1
    # certificate: first point with y != 0; prime order => generator
    x0 = next(x for x in range(p)
              if (rhs := (cubes[x]+b) % p) and squares[rhs])
    P = (x0, tonelli((cubes[x0]+b) % p, p))
    n = 12345 % r
    Q = mul(n, P, p)
    if mul(r, P, p) is not None: viol += 1
    if Q is None or (Q[1]*Q[1] - pow(Q[0],3,p) - b) % p != 0: viol += 1
    bP = (beta*P[0] % p, P[1])
    if (bP[1]*bP[1] - pow(bP[0],3,p) - b) % p != 0: viol += 1
    return {"k": k, "c": c, "p": p, "b": b, "r": r, "beta": beta,
            "x_count": len(xset), "fixed_orbits": fixed,
            "size3_orbits": size3, "other_orbits": other,
            "distinct_x_cubed": len(cube_vals),
            "cert": {"P": list(P), "n": n, "Q": list(Q)},
            "violations": viol}

def main():
    insts = [instance(k) for k in (16, 18, 20)]
    viol = sum(i["violations"] for i in insts)
    ok = viol == 0 and all(i["other_orbits"] == 0 for i in insts)
    print("ECDLP_RESULT_JSON: " + json.dumps(
        {"ok": ok, "violations": viol, "instances": insts}, sort_keys=True))

if __name__ == "__main__":
    main()
