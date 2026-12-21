#!/usr/bin/env python3
import hashlib, random

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31):
        if n == q: return True
        if n % q == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11):
        if a >= n: continue
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = (x*x) % n
            if x == n-1: break
        else: return False
    return True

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

def ec_mul(k, A, a, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def sqrt_mod(rhs, p):
    if rhs == 0: return 0
    if p % 4 == 3: return pow(rhs, (p+1)//4, p)
    q, s = p-1, 0
    while q%2==0: q//=2; s+=1
    z = 2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    c=pow(z,q,p); t=pow(rhs,q,p); m=s; y=pow(rhs,(q+1)//2,p)
    while t!=1:
        i=1; tmp=(t*t)%p
        while tmp!=1: tmp=(tmp*tmp)%p; i+=1
        bt=pow(c,1<<(m-i-1),p); m=i; c=(bt*bt)%p; t=(t*c)%p; y=(y*bt)%p
    return y

def discover_curves(count=10):
    curves = []; p = 1511
    while len(curves) < count:
        if is_prime(p):
            for a, b in ((1,3),(2,5),(3,7),(1,7),(2,3)):
                if (4*a**3+27*b**2)%p==0: continue
                n = 1 + sum(1 if (x**3+a*x+b)%p==0 else (2 if pow((x**3+a*x+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
                if is_prime(n) and n != p:
                    for x in range(1, p):
                        rhs = (x**3+a*x+b)%p
                        if pow(rhs,(p-1)//2,p)==1:
                            G = (x, sqrt_mod(rhs, p))
                            if ec_mul(n, G, a, p) is None:
                                curves.append((p, a, b, n, G)); break
                    break
        p += 2
    return curves

def H_chal(msg, L, R, r):
    return int.from_bytes(hashlib.sha256(f"LSAG:{msg}:{L}:{R}".encode()).digest(), "big") % r

def sign_lsag(x0, P0, P1, G, H, msg, a, p, r, rng):
    I = ec_mul(x0, H, a, p)
    k = rng.randrange(1, r)
    L0, R0 = ec_mul(k, G, a, p), ec_mul(k, H, a, p)
    c1 = H_chal(msg, L0, R0, r)
    s1 = rng.randrange(1, r)
    L1 = ec_add(ec_mul(s1, G, a, p), ec_mul(c1, P1, a, p), a, p)
    R1 = ec_add(ec_mul(s1, H, a, p), ec_mul(c1, I, a, p), a, p)
    c0 = H_chal(msg, L1, R1, r)
    s0 = (k - c0 * x0) % r
    return (I, c0, s0, s1)

def verify_lsag(sig, P0, P1, G, H, msg, a, p, r):
    I, c0, s0, s1 = sig
    L0 = ec_add(ec_mul(s0, G, a, p), ec_mul(c0, P0, a, p), a, p)
    R0 = ec_add(ec_mul(s0, H, a, p), ec_mul(c0, I, a, p), a, p)
    c1 = H_chal(msg, L0, R0, r)
    L1 = ec_add(ec_mul(s1, G, a, p), ec_mul(c1, P1, a, p), a, p)
    R1 = ec_add(ec_mul(s1, H, a, p), ec_mul(c1, I, a, p), a, p)
    return H_chal(msg, L1, R1, r) == c0

def main():
    rng = random.Random(20261283)
    curves = discover_curves(10)
    assert len(curves) == 10
    total = 0
    for idx, (p, a, b, r, G) in enumerate(curves):
        H = ec_mul(19, G, a, p)
        for trial in range(10):
            x0 = rng.randrange(1, r)
            x1 = (x0 + 1) % r or 1
            P0, P1 = ec_mul(x0, G, a, p), ec_mul(x1, G, a, p)
            sig1 = sign_lsag(x0, P0, P1, G, H, f"m1-{idx}-{trial}", a, p, r, rng)
            sig2 = sign_lsag(x0, P0, P1, G, H, f"m2-{idx}-{trial}", a, p, r, rng)
            assert verify_lsag(sig1, P0, P1, G, H, f"m1-{idx}-{trial}", a, p, r)
            assert verify_lsag(sig2, P0, P1, G, H, f"m2-{idx}-{trial}", a, p, r)
            assert sig1[0] == sig2[0]  # double-sign detected via identical key image
            assert sig1[0] != ec_mul(x1, H, a, p)  # distinct signer has distinct key image
            total += 1
    print(f"PASS: R128.3 verified {total}/100 LSAG double-sign linkability pairs across 10 certified prime-order curves")

if __name__ == "__main__":
    main()
