#!/usr/bin/env python3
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

def velu_3(P, b, p):
    if P is None or P[0] == 0: return None
    x, y = P
    X = ((pow(x, 3, p) + 4 * b) * pow(x * x % p, p - 2, p)) % p
    Y = (y * (pow(x, 3, p) - 8 * b) * pow(pow(x, 3, p), p - 2, p)) % p
    return (X, Y)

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

def main():
    # 10 primes p = 1 mod 3 with E : y^2 = x^3 + 1
    primes = []
    p = 1009
    while len(primes) < 10:
        if p % 3 == 1 and is_prime(p):
            primes.append(p)
        p += 2
    total = 0
    for p in primes:
        b = 1
        b1 = (-27 * b) % p
        inv9 = pow(9, p - 2, p)
        inv27 = pow(27, p - 2, p)
        cnt = 0
        for x in range(1, p):
            rhs = (x**3 + b) % p
            if pow(rhs, (p-1)//2, p) == 1:
                P = (x, sqrt_mod(rhs, p))
                Q = velu_3(P, b, p)
                if Q is None or Q[0] == 0: continue
                R = velu_3(Q, b1, p)
                if R is None: continue
                # Pull back via (X/9, Y/27) -> equals [-3]P or [3]P on E!
                pull = ((R[0] * inv9) % p, (R[1] * inv27) % p)
                p3 = ec_mul(3, P, p)
                neg_p3 = None if p3 is None else (p3[0], (-p3[1]) % p)
                assert pull == p3 or pull == neg_p3
                cnt += 1; total += 1
                if cnt >= 20: break
    assert total == 200
    print(f"PASS: R120.3 verified dual Velu 3-isogeny pullback phi_hat(phi(P)) = +-3*P on {total}/200 points across 10 j=0 curves")

if __name__ == "__main__":
    main()
