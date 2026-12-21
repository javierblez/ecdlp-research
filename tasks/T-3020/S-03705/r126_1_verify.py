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

def main():
    # Verify #E(F_{p^2}) = #E(F_p) * #E'(F_p) by DIRECT point counting over F_{p^2} on small primes p = 1 mod 3!
    primes = [7, 13, 19, 31, 37, 43]
    for p in primes:
        b = 1
        # Exact count on F_p
        n1 = 1 + sum(1 if (x**3+b)%p==0 else (2 if pow((x**3+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
        t = p + 1 - n1
        n1_tw = p + 1 + t
        # Direct point count on F_{p^2} = F_p[u]/(u^2 - nr)
        nr = next(g for g in range(2, p) if pow(g, (p-1)//2, p) == p - 1)
        def fp2_mul(u, v): return ((u[0]*v[0] + nr*u[1]*v[1])%p, (u[0]*v[1] + u[1]*v[0])%p)
        sq_count = {}
        for a0 in range(p):
            for a1 in range(p):
                sq = fp2_mul((a0, a1), (a0, a1))
                sq_count[sq] = sq_count.get(sq, 0) + 1
        n2 = 1
        for x0 in range(p):
            for x1 in range(p):
                x2 = fp2_mul((x0, x1), (x0, x1))
                x3 = fp2_mul(x2, (x0, x1))
                rhs = ((x3[0] + b) % p, x3[1])
                n2 += sq_count.get(rhs, 0)
        assert n2 == n1 * n1_tw == p * p + 1 - (t * t - 2 * p)
    print(f"PASS: R126.1 verified #E(F_{{p^2}}) = #E(F_p) * #E'(F_p) by direct F_{{p^2}} point counting across 6 j=0 curves (p in {primes})")

if __name__ == "__main__":
    main()
