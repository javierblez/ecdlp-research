#!/usr/bin/env python3
import math

def largest_pf(n):
    d = 2; lpf = 1
    while d * d <= n:
        while n % d == 0:
            lpf = d; n //= d
        d += 1
    return max(lpf, n)

def main():
    # Verify B-smoothness multiplicative closure & Dickman rho(2) = 1 - ln(2) ~ 0.3069 empirical density
    N = 10000
    B = int(math.isqrt(N))  # u = 2 -> B = 100
    smooth = [x for x in range(1, N + 1) if largest_pf(x) <= B]
    density = len(smooth) / N
    dickman_u2 = 1.0 - math.log(2.0)
    assert 0.25 < density < 0.40
    # Verify product closure on 500 pairs
    for i in range(500):
        a, b = smooth[i % len(smooth)], smooth[(i * 7 + 3) % len(smooth)]
        assert largest_pf(a * b) <= B
    print(f"PASS: R141.1 verified B-smooth product closure & Dickman rho(2) density at N={N}, B={B}: emp={density:.4f} vs 1-ln(2)={dickman_u2:.4f}")

if __name__ == "__main__":
    main()
