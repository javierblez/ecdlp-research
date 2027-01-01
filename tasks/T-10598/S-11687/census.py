#!/usr/bin/env python3
"""T-10598: Maurer-Wolf smoothness census threshold for small primes.

For each prime r in {47, 17, 5, 101, 257}, draw 50 deterministic curves
y^2 = x^3 + a*x + b over F_r (redraw on discriminant zero), compute
#E_aux(F_r) by the Legendre-symbol sum, take the largest prime factor q of
#E, and count seeds with q*q < r.

Self-contained: (a,b) are derived from SHA-256("T-10598:<r>:<attempt>"),
so the whole census is reproducible from this script alone.
"""
import hashlib
import json
import sys

PRIMES = [47, 17, 5, 101, 257]
N_SEEDS = 50


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def nonsingular(a, b, r):
    return (4 * pow(a, 3, r) + 27 * pow(b, 2, r)) % r != 0


def derive_ab(r, attempt):
    h = hashlib.sha256(("T-10598:%d:%d" % (r, attempt)).encode()).digest()
    a = int.from_bytes(h[:4], "big") % r
    b = int.from_bytes(h[4:8], "big") % r
    return a, b


def largest_prime_factor(n):
    n = abs(int(n))
    if n < 2:
        return None
    last = None
    d = 2
    while d * d <= n:
        while n % d == 0:
            last = d
            n //= d
        d += 1
    if n > 1:
        last = n
    return last


def count_e_legendre(a, b, r):
    """#E(F_r) = r + 1 + sum_x legendre(x^3 + a*x + b, r)."""
    total = 0
    for x in range(r):
        total += legendre(x * x * x + a * x + b, r)
    return r + 1 + total


def count_e_bruteforce(a, b, r):
    """Independent cross-check: enumerate affine points + infinity."""
    count = 0
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        for y in range(r):
            if (y * y - rhs) % r == 0:
                count += 1
    return count + 1


def main():
    results = {}
    for r in PRIMES:
        seeds = []
        attempt = 0
        while len(seeds) < N_SEEDS:
            a, b = derive_ab(r, attempt)
            attempt += 1
            if not nonsingular(a, b, r):
                continue
            N = count_e_legendre(a, b, r)
            assert N == count_e_bruteforce(a, b, r), (r, a, b, N)
            q = largest_prime_factor(N)
            seeds.append({
                "seed": len(seeds),
                "attempt": attempt - 1,
                "a": a,
                "b": b,
                "N": N,
                "q": q,
                "q2_lt_r": bool(q is not None and q * q < r),
            })
        count = sum(1 for s in seeds if s["q2_lt_r"])
        results[str(r)] = {
            "prime": r,
            "n_seeds": N_SEEDS,
            "count_q2_lt_r": count,
            "fraction": round(count / N_SEEDS, 6),
            "seeds": seeds,
        }
        print("r=%d: %d/%d seeds with q^2 < r" % (r, count, N_SEEDS))
    out = {"primes": PRIMES, "n_seeds": N_SEEDS, "results": results}
    with open("census_data.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps({"ok": True, "census": [
        {"r": r, "count": results[str(r)]["count_q2_lt_r"],
         "n": results[str(r)]["n_seeds"],
         "fraction": results[str(r)]["fraction"]}
        for r in PRIMES]}))
    print("ECDLP_RESULT_JSON: {\"ok\": true}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
