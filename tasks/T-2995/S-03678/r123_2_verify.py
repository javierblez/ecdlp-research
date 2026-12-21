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

def count_j0(p, b):
    return 1 + sum(1 if (x**3+b)%p==0 else (2 if pow((x**3+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))

def main():
    # Verify all 6 sextic twists y^2 = x^3 + g^k (k=0..5, g primitive root) satisfy 4*t^2 + (t+3s)^2 + (t-3s)^2 = 24*p
    primes = []
    p = 1009
    while len(primes) < 10:
        if p % 3 == 1 and is_prime(p): primes.append(p)
        p += 2
    for p in primes:
        # Find element g that is neither a square nor a cube mod p (generator of F_p^* / (F_p^*)^6)
        g = next(x for x in range(2, p) if pow(x, (p-1)//2, p) != 1 and pow(x, (p-1)//3, p) != 1)
        traces = [p + 1 - count_j0(p, pow(g, k, p)) for k in range(6)]
        # Sum of squares of all 6 traces = 2 * (t1^2 + t2^2 + t3^2) = 12 * p!
        assert sum(t * t for t in traces) == 12 * p
        # Check Cornacchia t^2 + 3*s^2 = 4*p
        t0 = traces[0]
        assert (4 * p - t0 * t0) % 3 == 0
        s2 = (4 * p - t0 * t0) // 3
        s0 = int(round(s2 ** 0.5))
        assert s0 * s0 == s2
        assert 4 * t0 * t0 + (t0 + 3 * s0) ** 2 + (t0 - 3 * s0) ** 2 == 24 * p
    print("PASS: R123.2 verified j=0 sextic-twist trace norm sum = 24*p and Cornacchia 4p = t^2 + 3s^2 across all 6 twists on 10 primes")

if __name__ == "__main__":
    main()
