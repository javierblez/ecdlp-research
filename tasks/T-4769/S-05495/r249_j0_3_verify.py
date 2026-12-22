#!/usr/bin/env python3
"""Self-contained verifier for R249_j0.3: Granger-Scott cyclotomic squaring (a + b*w)^2 = (2a^2 - 1) + 2ab*w."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
V = P - 1  # -1 mod P

def main():
    rng = random.Random(202604293)
    checked = 0
    for _ in range(100):
        t = rng.randrange(1, P)
        den = (1 + t * t) % P
        if den == 0: continue
        inv_den = pow(den, -1, P)
        a = ((1 - t * t) * inv_den) % P
        b = (2 * t * inv_den) % P
        assert (a * a - V * b * b) % P == 1
        re_full = (a * a + V * b * b) % P
        im_full = (2 * a * b) % P
        re_cyc = (2 * a * a - 1) % P
        im_cyc = (2 * a * b) % P
        assert re_full == re_cyc and im_full == im_cyc
        assert (re_cyc * re_cyc - V * im_cyc * im_cyc) % P == 1
        checked += 1
    print(f"CYCLOTOMIC_SQUARING_CHECKS={checked}/100")
    print("PASS: R249_j0.3 Granger-Scott cyclotomic squaring identity verified.")

if __name__ == "__main__":
    main()
