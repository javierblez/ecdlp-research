#!/usr/bin/env python3
"""Deterministic exhaustive verifier for ECDLP.R1106.H2 on small Nat boxes."""
import json, sys

def check_part1(c, r, r_eff, q):
    if c >= 1 and c * r_eff >= r and q * q >= r_eff:
        return c * q * q >= r
    return True

def check_part2(r, q):
    if 2 * q * q >= r:
        return (2 * q) ** 2 >= 2 * r
    return True

def main():
    n = 0
    for c in range(0, 12):
        for r in range(0, 80):
            for r_eff in range(0, 80):
                for q in range(0, 12):
                    assert check_part1(c, r, r_eff, q), (c, r, r_eff, q)
                    n += 1
    for r in range(0, 400):
        for q in range(0, 30):
            assert check_part2(r, q), (r, q)
            n += 1
    # Concrete examples: c=2 negation map and c=6 j=0 sextic automorphism.
    examples = []
    for c in (2, 6):
        for r in (97, 1009, 20011):
            # r_eff = ceil(r / c), q = ceil(sqrt(r_eff))
            r_eff = (r + c - 1) // c
            q = 1
            while q * q < r_eff:
                q += 1
            assert c * r_eff >= r and q * q >= r_eff
            assert c * q * q >= r
            examples.append({"c": c, "r": r, "r_eff": r_eff, "q_eff": q,
                             "c_q2": c * q * q, "ok": c * q * q >= r})
    print(json.dumps({"ok": True, "checked": n, "examples": examples}, sort_keys=True))

if __name__ == "__main__":
    main()
