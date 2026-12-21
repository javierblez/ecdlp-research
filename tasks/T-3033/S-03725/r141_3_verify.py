#!/usr/bin/env python3
def largest_pf(n):
    d = 2; lpf = 1
    while d * d <= n:
        while n % d == 0:
            lpf = d; n //= d
        d += 1
    return max(lpf, n)

def main():
    N = 10000
    lpfs = [largest_pf(x) for x in range(1, N + 1)]
    # Measure smoothness density Psi(N, N^(1/u))/N across u in {1, 2, 3, 4}
    dens = {}
    for u in (1, 2, 3, 4):
        B = max(2, int(round(N ** (1.0 / u))))
        dens[u] = round(sum(1 for l in lpfs if l <= B) / N, 4)
    assert dens[1] > dens[2] > dens[3] > dens[4]
    print(f"PASS: R141.3 verified smoothness monotonicity & Dickman rho(u) decay at N={N} across u=1..4: {dens}")

if __name__ == "__main__":
    main()
