#!/usr/bin/env python3
"""gen2.py -- fresh instance generator for T-0104.

For each k, find p = 2^k - c prime with p = 1 (mod 3); enumerate CM traces
(t with t^2 + 3u^2 = 4p); for b = 1.. test twists until r = p+1-t is prime and
r*P == O.  Since 0 < r < p and Hasse |t| <= 2 sqrt(p), #E = r exactly when
r*P = O (r is the unique multiple of #E in the Hasse interval... more precisely
r*P=O with r prime and r > 2 sqrt(p) forces #E = r).
Also verifies phi(x,y) = (beta x, y) with eigenvalue lambda (cube root of unity
mod r): phi(P) == [lambda] P.
Output: instances.json compatible with rho.py.
"""
import json, math, random, sys, time
from gmpy2 import is_prime, powmod, legendre, isqrt

def find_p(k, cmax=100000, max_count=20):
    out = []
    for c in range(1, cmax + 1):
        p = (1 << k) - c
        if p % 3 == 1 and p % 4 == 3 and is_prime(p):
            out.append((p, c))
            if len(out) >= max_count:
                break
    return out

def cm_traces(p):
    out = set()
    bound = isqrt(4 * p // 3) + 2
    for u in range(0, int(bound) + 1):
        v = 4 * p - 3 * u * u
        if v < 0: continue
        t = isqrt(v)
        if t * t == v:
            out.add(int(t)); out.add(int(-t))
    return sorted(out)

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        l = 3 * x1 * x1 * pow(int(2 * y1), -1, p) % p
    else:
        l = (y2 - y1) * pow(int(x2 - x1), -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

def ec_mul(n, P, p):
    R = None; A = P
    while n:
        if n & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p); n >>= 1
    return R

def gen_instance(k, seed=1, max_b=500):
    rng = random.Random(seed)
    cands = find_p(k)
    if not cands: return None
    for p, c in cands:
        ts = cm_traces(p)
        if not ts: continue
        beta = 1
        for g in range(2, 200):
            beta = int(powmod(g, (p - 1) // 3, p))
            if beta != 1: break
        assert beta != 1 and beta**3 % p == 1
        for b in range(1, max_b + 1):
            for t in ts:
                r = p + 1 - t
                if not (r > 2 * math.isqrt(p) and r.bit_length() >= k - 1):
                    continue
                if not is_prime(r):
                    continue
                # find a point
                P = None
                for _ in range(200):
                    x = rng.randrange(1, p)
                    y2 = (x * x * x + b) % p
                    if legendre(y2, p) != 1: continue
                    y = int(powmod(y2, (p + 1) // 4, p))
                    if y * y % p != y2: continue
                    P = (x, y); break
                if P is None: continue
                if ec_mul(r, P, p) is not None:
                    continue
                lam = int(powmod(2, (r - 1) // 3, r))
                if (lam * lam + lam + 1) % r != 0 or lam == 1:
                    lam = int(powmod(3, (r - 1) // 3, r))
                    if (lam * lam + lam + 1) % r != 0 or lam == 1:
                        continue
                phiP = (beta * P[0] % p, P[1])
                if ec_mul(lam, P, p) != phiP:
                    continue
                return {"k": k, "c": c, "p": p, "b": b, "r": int(r), "t": int(t),
                        "beta": beta, "lambda": lam, "verified": True}
    return {"k": k, "note": "no prime-order instance found"}

if __name__ == "__main__":
    ks = [int(a) for a in sys.argv[1:]] or [16, 20, 24, 28, 32, 36, 40]
    out = []
    for k in ks:
        t0 = time.time()
        inst = gen_instance(k)
        dt = time.time() - t0
        if inst and inst.get("verified"):
            print(f"k={k}: OK c={inst['c']} b={inst['b']} r={inst['r']} ({dt:.1f}s)", flush=True)
            out.append(inst)
        else:
            print(f"k={k}: miss ({dt:.1f}s)", flush=True)
            if inst: out.append(inst)
    json.dump(out, open("instances.json", "w"), indent=1)
    print("verified:", sum(1 for i in out if i.get("verified")))
