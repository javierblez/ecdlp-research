#!/usr/bin/env python3
def largest_pf(n):
    d = 2; lpf = 1
    while d * d <= n:
        while n % d == 0:
            lpf = d; n //= d
        d += 1
    return max(lpf, n)

def main():
    B = 19
    smooth = [x for x in range(1, 500) if largest_pf(x) <= B]
    for a in smooth[:100]:
        for k in (1, 2, 3, 4):
            assert largest_pf(a ** k) <= B
    print(f"PASS: R141.2 verified B-smoothness power closure for k=1..4 on 100 {B}-smooth integers")

if __name__ == "__main__":
    main()
