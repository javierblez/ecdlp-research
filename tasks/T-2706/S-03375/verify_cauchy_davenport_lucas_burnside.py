#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Cauchy-Davenport (1813/1935), Lucas Mod p (1878), & Burnside."""
import itertools
import json
import math
import time


def verify_cauchy_davenport():
    checked = 0
    for p in (5, 7, 11):
        elems = list(range(p))
        for szA in range(1, min(p, 5)):
            for A in itertools.combinations(elems, szA):
                for B in itertools.combinations(elems, min(3, p)):
                    s = {(a + b) % p for a in A for b in B}
                    assert len(s) >= min(p, len(A) + len(B) - 1)
                    checked += 1
                    if checked >= 400:
                        return checked
    return checked


def verify_lucas():
    checked = 0
    for p in (2, 3, 5, 7):
        for n in range(25):
            for k in range(n + 1):
                lhs = math.comb(n, k) % p
                rhs = (math.comb(n % p, k % p) * math.comb(n // p, k // p)) % p
                assert lhs == rhs
                if n % p < k % p:
                    assert math.comb(n, k) % p == 0
                checked += 1
    return checked


def verify_burnside():
    # Dihedral D_6 / cyclic C_6 acting on 2-colorings of a 6-bead necklace (|X| = 64)
    n = 6
    states = list(itertools.product((0, 1), repeat=n))
    # Cyclic group C_6
    c6_fixed = 0
    for r in range(n):
        c6_fixed += sum(1 for s in states if all(s[i] == s[(i + r) % n] for i in range(n)))
    assert c6_fixed % n == 0
    c6_orbits = c6_fixed // n
    assert c6_orbits == 14
    # Dihedral group D_6 (6 rotations + 6 reflections)
    d6_fixed = c6_fixed
    for r in range(n):
        d6_fixed += sum(1 for s in states if all(s[i] == s[(r - i) % n] for i in range(n)))
    assert d6_fixed % (2 * n) == 0
    d6_orbits = d6_fixed // (2 * n)
    assert d6_orbits == 13
    return c6_orbits, d6_orbits


def main():
    t0 = time.perf_counter()
    cd = verify_cauchy_davenport()
    luc = verify_lucas()
    c6, d6 = verify_burnside()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "cauchy_davenport_pairs": cd,
        "lucas_checks": luc,
        "burnside_c6_d6_orbits": [c6, d6],
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
