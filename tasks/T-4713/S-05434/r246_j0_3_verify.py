#!/usr/bin/env python3
"""Self-contained verifier for R246_j0.3: j=0 quadratic-twist complementarity on secp256k1 and BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604263)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        k = (p - 3) // 4
        on_curve = 0
        on_twist = 0
        for _ in range(100):
            x = rng.randrange(1, p)
            a = (pow(x, 3, p) + b) % p
            if a == 0:
                continue
            leg = pow(a, 2 * k + 1, p)
            if leg == 1:
                y = pow(a, k + 1, p)
                assert (y * y - (pow(x, 3, p) + b)) % p == 0
                on_curve += 1
            else:
                assert leg == p - 1
                x_tw = (-x) % p
                y_tw = pow((-a) % p, k + 1, p)
                assert (y_tw * y_tw - (pow(x_tw, 3, p) - b)) % p == 0
                on_twist += 1
        assert on_curve + on_twist == 100 and on_curve > 20 and on_twist > 20
        print(f"{name}: on_curve={on_curve} on_twist={on_twist} total=100")
    print("PASS: R246_j0.3 j=0 quadratic-twist complementarity verified.")

if __name__ == "__main__":
    main()
