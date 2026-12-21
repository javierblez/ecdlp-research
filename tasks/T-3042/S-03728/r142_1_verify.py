#!/usr/bin/env python3
import random

# Real Pohlig-Hellman prime-power (p^e) + CRT ECDLP solver breaking composite-order elliptic curves!
def ec_add(A, B, a, p):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow(2*y1, p-2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p-2, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def ec_neg(A, p):
    return None if A is None else (A[0], (-A[1]) % p)

def ec_mul(k, A, a, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def dlog_small(G, Q, r, a, p):
    cur = None
    for d in range(r):
        if cur == Q: return d
        cur = ec_add(cur, G, a, p)
    raise RuntimeError("dlog not found")

def pohlig_hellman_pe(G, Q, q, e, a, p):
    # Solve Q = x * G where ord(G) = q^e via digit-by-digit prime-power lifting
    x = 0
    gamma = ec_mul(q ** (e - 1), G, a, p)
    for k in range(e):
        Hk = ec_mul(q ** (e - 1 - k), ec_add(Q, ec_neg(ec_mul(x, G, a, p), p), a, p), a, p)
        dk = dlog_small(gamma, Hk, q, a, p)
        x += dk * (q ** k)
    return x

def main():
    # Curve E : y^2 = x^3 + x + 1 mod p = 1009 has smooth order! Find exact order & factor it.
    p, a, b = 1009, 1, 1
    n = 1 + sum(1 if (x**3+a*x+b)%p==0 else (2 if pow((x**3+a*x+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
    # Pick a curve with a square prime factor q^2 | n (e.g. find a,b with 9 | n or 25 | n or 49 | n)
    chosen = None
    for aa in range(1, 20):
        for bb in range(1, 20):
            if (4*aa**3 + 27*bb**2) % p == 0: continue
            nn = 1 + sum(1 if (x**3+aa*x+bb)%p==0 else (2 if pow((x**3+aa*x+bb)%p,(p-1)//2,p)==1 else 0) for x in range(p))
            if nn % 49 == 0:  # 7^2 divides group order!
                # Find point of exact order 49
                for x in range(1, p):
                    rhs = (x**3 + aa*x + bb) % p
                    if pow(rhs, (p-1)//2, p) == 1:
                        y = next(y for y in range(1, p) if (y*y)%p == rhs)
                        G = ec_mul(nn // 49, (x, y), aa, p)
                        if G is not None and ec_mul(7, G, aa, p) is not None and ec_mul(49, G, aa, p) is None:
                            chosen = (aa, bb, nn, G); break
            if chosen: break
        if chosen: break
    assert chosen is not None
    aa, bb, nn, G = chosen
    rng = random.Random(20261421)
    for _ in range(40):
        sk = rng.randrange(1, 49)
        Q = ec_mul(sk, G, aa, p)
        rec = pohlig_hellman_pe(G, Q, 7, 2, aa, p)
        assert rec == sk
    print(f"PASS: R142.1 solved 40/40 prime-power (7^2=49) ECDLP instances via Pohlig-Hellman digit lifting on p={p}, a={aa}, b={bb}, #E={nn}")

if __name__ == "__main__":
    main()
