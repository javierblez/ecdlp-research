#!/usr/bin/env python3
"""T-10598 independent verifier: recompute the census from scratch.

Independent of census.py:
  - #E(F_r) by brute-force point enumeration (not the Legendre sum),
  - largest prime factor q via sympy.factorint (not trial division),
  - (a,b) re-derived from SHA-256("T-10598:<r>:<attempt>"),
  - every seed compared against census_data.json; per-prime counts re-derived.

Prints ECDLP_RESULT_JSON: {"ok": true} only if every check passes.
"""
import hashlib
import json
import sys

from sympy import factorint

PRIMES = [47, 17, 5, 101, 257]
N_SEEDS = 50


def nonsingular(a, b, r):
    return (4 * pow(a, 3, r) + 27 * pow(b, 2, r)) % r != 0


def derive_ab(r, attempt):
    h = hashlib.sha256(("T-10598:%d:%d" % (r, attempt)).encode()).digest()
    return int.from_bytes(h[:4], "big") % r, int.from_bytes(h[4:8], "big") % r


def count_e_bruteforce(a, b, r):
    count = 0
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        for y in range(r):
            if (y * y - rhs) % r == 0:
                count += 1
    return count + 1  # plus the point at infinity


def main():
    data = json.load(open("census_data.json"))
    assert data["n_seeds"] == N_SEEDS
    assert sorted(int(r) for r in data["results"]) == sorted(PRIMES)

    total_ok = 0
    for r in PRIMES:
        res = data["results"][str(r)]
        assert res["prime"] == r
        assert len(res["seeds"]) == N_SEEDS, (r, len(res["seeds"]))
        count = 0
        for s in res["seeds"]:
            a, b = derive_ab(r, s["attempt"])
            assert a == s["a"] and b == s["b"], (r, s["seed"])
            assert nonsingular(a, b, r), (r, s["seed"], "singular curve")
            N = count_e_bruteforce(a, b, r)
            assert N == s["N"], (r, s["seed"], N, s["N"])
            q = max(factorint(N).keys()) if N >= 2 else None
            assert q == s["q"], (r, s["seed"], q, s["q"])
            assert bool(q is not None and q * q < r) == s["q2_lt_r"]
            if s["q2_lt_r"]:
                count += 1
        assert count == res["count_q2_lt_r"], (r, count, res["count_q2_lt_r"])
        total_ok += count
        print("r=%d: verified %d/%d seeds, %d with q^2 < r"
              % (r, N_SEEDS, N_SEEDS, res["count_q2_lt_r"]))
    print("VERIFIED: all %d seeds across %d primes match census_data.json"
          % (N_SEEDS * len(PRIMES), len(PRIMES)))
    print("ECDLP_RESULT_JSON: {\"ok\": true}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
