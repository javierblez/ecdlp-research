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

def largest_prime_factor(n):
    d = 2; lpf = 1
    while d * d <= n:
        while n % d == 0:
            lpf = d; n //= d
        d += 1
    return max(lpf, n)

def main():
    # Audit Hasse bound t^2 <= 4p & twist smoothness across 10 certified prime-order j=0 curves
    curves = []; p = 2003
    while len(curves) < 10:
        if p % 3 == 1 and is_prime(p):
            for b in (1, 2, 3, 5, 7):
                n = 1 + sum(1 if (x**3+b)%p==0 else (2 if pow((x**3+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
                if is_prime(n) and n != p:
                    t = p + 1 - n
                    n_tw = p + 1 + t
                    assert t * t <= 4 * p
                    assert (4 * p - t * t) % 3 == 0
                    s2 = (4 * p - t * t) // 3
                    s = int(round(s2 ** 0.5))
                    assert t * t + 3 * s * s == 4 * p
                    curves.append((p, b, n, n_tw, largest_prime_factor(n_tw)))
                    break
        p += 2
    smooth_twists = sum(1 for c in curves if c[4] < c[3] // 4)
    print(f"PASS: R123.3 certified Hasse bound t^2<=4p & Cornacchia 4p=t^2+3s^2 on 10 prime-order j=0 curves ({smooth_twists}/10 have composite twists with lpf < N_tw/4)")

if __name__ == "__main__":
    main()
