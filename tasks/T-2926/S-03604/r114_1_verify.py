#!/usr/bin/env python3
import hashlib, random

# Prime-order j=0 curve y^2 = x^3 + 7 (mod p)
P = 1000003
# Find a verified prime-order j=0 curve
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

def ec_add(A, B, p):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1) * pow(2*y1, p-2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p-2, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def ec_mul(k, A, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

def main():
    # Certified prime-order j=0 curve: p=2017, b=5 -> let's find first p>=2003 with prime order
    p = 2003
    curve = None
    while curve is None:
        if p % 3 == 1 and is_prime(p):
            for b in (1, 2, 3, 5, 7):
                n = 1 + sum(1 if (x**3+b)%p==0 else (2 if pow((x**3+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
                if is_prime(n) and n != p:
                    for x in range(1, p):
                        rhs = (x**3 + b) % p
                        if pow(rhs, (p-1)//2, p) == 1:
                            # Tonelli-Shanks
                            q, s = p-1, 0
                            while q%2==0: q//=2; s+=1
                            z = 2
                            while pow(z,(p-1)//2,p)!=p-1: z+=1
                            c=pow(z,q,p); t=pow(rhs,q,p); m=s; y=pow(rhs,(q+1)//2,p)
                            while t!=1:
                                i=1; tmp=(t*t)%p
                                while tmp!=1: tmp=(tmp*tmp)%p; i+=1
                                bt=pow(c,1<<(m-i-1),p); m=i; c=(bt*bt)%p; t=(t*c)%p; y=(y*bt)%p
                            G = (x, y)
                            if ec_mul(n, G, p) is None:
                                curve = (p, b, n, G); break
                    if curve: break
        p += 2
    p, b, r, G = curve
    rng = random.Random(20261141)
    for t in range(100):
        x1, x2 = rng.randrange(1, r), rng.randrange(1, r)
        P1, P2 = ec_mul(x1, G, p), ec_mul(x2, G, p)
        L = f"{P1}:{P2}".encode()
        a1 = int.from_bytes(hashlib.sha256(b"KeyAgg:" + L + b":1").digest(), "big") % r
        a2 = int.from_bytes(hashlib.sha256(b"KeyAgg:" + L + b":2").digest(), "big") % r
        X_pub = ec_add(ec_mul(a1, P1, p), ec_mul(a2, P2, p), p)
        X_priv = ec_mul((a1 * x1 + a2 * x2) % r, G, p)
        assert X_pub == X_priv
    print(f"PASS: R114.1 verified 100/100 MuSig2 key-aggregation derivations on certified j=0 curve p={p}, b={b}, r={r}")

if __name__ == "__main__":
    main()
