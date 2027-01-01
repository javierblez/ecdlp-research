#!/usr/bin/env python3
"""
T-10787: Early exit first-match rank vs half-space median rank on exact-weight sparse targets.

Hypothesis: For the same exact-weight target sets the early-exit mean probe count
is below half of the half-space size.

Method:
  1. Generate certified 18-22-bit prime p, curve E/F_p: y^2 = x^3 + ax + b
     with prime order r, and generator P of order r.
  2. Build exact-weight w (w=4, w=6) target sets: n = sum of w distinct 2^i,
     Q = [n]P, with n < r. Targets are randomly sampled exact-weight numbers.
  3. Run MITM with early exit: split bit positions into low/high halves,
     enumerate baby steps (low-half combinations) and probe giant steps
     (high-half combinations) until first match. Count probes.
  4. Compare mean probe count against half of half-space size per (curve, weight).
  5. Verify every recovered n satisfies Q = [n]P.
"""

import json
import math
import random
import sys
from itertools import combinations


# ---------------------------------------------------------------- finite field
def inv_mod(a, m):
    return pow(a % m, -1, m)


# ---------------------------------------------------------------- elliptic curve
class Point:
    __slots__ = ("x", "y", "inf")

    def __init__(self, x, y, inf=False):
        self.x = x
        self.y = y
        self.inf = inf

    def __eq__(self, other):
        return self.inf == other.inf and self.x == other.x and self.y == other.y

    def __hash__(self):
        return hash((self.inf, self.x, self.y))

    def __repr__(self):
        return "O" if self.inf else f"({self.x},{self.y})"


def ec_add(P, Q, a, p):
    if P.inf:
        return Q
    if Q.inf:
        return P
    if P.x == Q.x and (P.y + Q.y) % p == 0:
        return Point(0, 0, inf=True)
    if P == Q:
        lam = (3 * P.x * P.x + a) * inv_mod(2 * P.y, p) % p
    else:
        lam = (Q.y - P.y) * inv_mod(Q.x - P.x, p) % p
    x3 = (lam * lam - P.x - Q.x) % p
    y3 = (lam * (P.x - x3) - P.y) % p
    return Point(x3, y3)


def ec_mul(k, P, a, p):
    R = Point(0, 0, inf=True)
    addend = Point(P.x, P.y)
    while k:
        if k & 1:
            R = ec_add(R, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return R


def is_on_curve(P, a, b, p):
    if P.inf:
        return True
    return (P.y * P.y - (P.x * P.x * P.x + a * P.x + b)) % p == 0


# ---------------------------------------------------------------- prime generation
def is_prime(n):
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(start):
    n = start | 1
    while not is_prime(n):
        n += 2
    return n


def count_points_naive(a, b, p):
    """Naive point count: for each x, count y with y^2 = x^3+ax+b (mod p)."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            count += 1
        else:
            if pow(rhs, (p - 1) // 2, p) == 1:
                count += 2
    return count


def tonelli_shanks(n, p):
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


def find_generator(a, b, p, r):
    """Find a point of order r on E/F_p."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            P = Point(x, 0)
            if ec_mul(r, P, a, p).inf:
                return P
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y is not None:
                for yy in [y, p - y]:
                    P = Point(x, yy)
                    if ec_mul(r, P, a, p).inf:
                        return P
    return None


# ---------------------------------------------------------------- curve generation
def generate_curve(bits):
    """Generate a certified 18-22-bit prime-order curve."""
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    attempts = 0
    while attempts < 200:
        attempts += 1
        p = next_prime(random.randint(lo, hi))
        if p.bit_length() != bits:
            continue
        a = random.randint(1, p - 1)
        b = random.randint(1, p - 1)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        N = count_points_naive(a, b, p)
        if not is_prime(N):
            continue
        r = N
        P = find_generator(a, b, p, r)
        if P is None:
            continue
        if not ec_mul(r, P, a, p).inf:
            continue
        return {"p": p, "a": a, "b": b, "r": r, "P": (P.x, P.y), "bits": bits}
    return None


# ---------------------------------------------------------------- exact-weight targets
def random_exact_weight_numbers(max_bits, weight, count, r, seed=42):
    """Generate `count` random numbers < r with exactly `weight` bits set among [0, max_bits)."""
    rng = random.Random(seed)
    nums = set()
    all_combos = list(combinations(range(max_bits), weight))
    rng.shuffle(all_combos)
    for combo in all_combos:
        n = sum(1 << i for i in combo)
        if n < r:
            nums.add(n)
        if len(nums) >= count:
            break
    return sorted(nums)


# ---------------------------------------------------------------- MITM early exit
def build_baby_tables(P, a, p, max_bits, weight):
    """Build baby step tables for each (w1, w2) split."""
    mid = max_bits // 2
    low_positions = list(range(0, mid))
    high_positions = list(range(mid, max_bits))

    tables = {}
    for w1 in range(max(0, weight - len(high_positions)),
                    min(weight, len(low_positions)) + 1):
        w2 = weight - w1
        if w2 < 0 or w2 > len(high_positions):
            continue
        table = {}
        for combo in combinations(low_positions, w1):
            val = sum(1 << i for i in combo)
            R = ec_mul(val, P, a, p)
            table[R] = val
        tables[w1] = (table, w2, high_positions)
    return tables


def find_dlog_early_exit(Q, P, a, p, r, weight, max_bits, tables):
    """
    MITM with early exit. Returns (n_found, probes_made, success).
    """
    for w1 in sorted(tables.keys()):
        table, w2, high_positions = tables[w1]
        probes = 0
        for combo in combinations(high_positions, w2):
            val_high = sum(1 << j for j in combo)
            H = ec_mul(val_high, P, a, p)
            Hneg = Point(H.x, (-H.y) % p) if not H.inf else Point(0, 0, inf=True)
            probe = ec_add(Q, Hneg, a, p)
            probes += 1
            if probe in table:
                val_low = table[probe]
                n_found = val_low + val_high
                # Verify
                if ec_mul(n_found, P, a, p) == Q:
                    return n_found, probes, True
                # Hash collision but wrong n - continue searching
        # No match in this split
    return None, 0, False


def half_space_size(max_bits, weight):
    """Compute the half-space size: max over splits of max(baby_count, giant_count)."""
    mid = max_bits // 2
    low_positions = mid
    high_positions = max_bits - mid
    best = 0
    for w1 in range(max(0, weight - high_positions),
                    min(weight, low_positions) + 1):
        w2 = weight - w1
        if w2 < 0 or w2 > high_positions:
            continue
        from math import comb
        baby_count = comb(low_positions, w1)
        giant_count = comb(high_positions, w2)
        best = max(best, baby_count, giant_count)
    return best


def main():
    random.seed(42)
    results = []

    bits_list = [18, 19, 20, 21, 22]
    weights = [4, 6]
    targets_per_curve = 5

    print("=== T-10787: Early exit MITM on exact-weight sparse targets ===\n")

    for bits in bits_list:
        print(f"Generating {bits}-bit curve...")
        curve = generate_curve(bits)
        if curve is None:
            print(f"  FAILED to generate {bits}-bit curve")
            continue
        p, a, b, r = curve["p"], curve["a"], curve["b"], curve["r"]
        P = Point(curve["P"][0], curve["P"][1])
        print(f"  p={p} ({p.bit_length()} bits), r={r} ({r.bit_length()} bits)")

        max_bits = r.bit_length()

        for w in weights:
            print(f"\n  Weight w={w}:")
            targets_n = random_exact_weight_numbers(max_bits, w, targets_per_curve, r, seed=100 + bits * 10 + w)
            if len(targets_n) < targets_per_curve:
                print(f"    Not enough targets (got {len(targets_n)})")
                continue

            targets = []
            for n in targets_n:
                Q = ec_mul(n, P, a, p)
                targets.append((n, Q))

            hss = half_space_size(max_bits, w)
            half_of_half = hss / 2.0

            tables = build_baby_tables(P, a, p, max_bits, w)

            probe_counts = []
            all_recovered = True
            for n_true, Q in targets:
                n_found, probes, success = find_dlog_early_exit(Q, P, a, p, r, w, max_bits, tables)
                if not success:
                    all_recovered = False
                    print(f"    FAILED to recover n={n_true}")
                    continue
                probe_counts.append(probes)
                print(f"    n={n_true}: recovered={n_found}, probes={probes}")

            if probe_counts:
                mean_probes = sum(probe_counts) / len(probe_counts)
                below_half = mean_probes < half_of_half
                print(f"    Mean probes: {mean_probes:.2f}, half-space size: {hss}, "
                      f"half of half-space: {half_of_half:.2f}, below_half: {below_half}")
                results.append({
                    "bits": bits,
                    "weight": w,
                    "p": p,
                    "a": a,
                    "b": b,
                    "r": r,
                    "P": [P.x, P.y],
                    "targets_n": targets_n,
                    "probe_counts": probe_counts,
                    "mean_probes": mean_probes,
                    "half_space_size": hss,
                    "half_of_half_space": half_of_half,
                    "below_half": below_half,
                    "all_recovered": all_recovered and len(probe_counts) == len(targets),
                })

    # Summary
    print("\n=== SUMMARY ===")
    all_below = True
    all_recovered = True
    for res in results:
        status_below = "YES" if res["below_half"] else "NO"
        status_rec = "YES" if res["all_recovered"] else "NO"
        if not res["below_half"]:
            all_below = False
        if not res["all_recovered"]:
            all_recovered = False
        print(f"  {res['bits']}-bit, w={res['weight']}: mean_probes={res['mean_probes']:.2f}, "
              f"half_of_half={res['half_of_half_space']:.2f}, below_half={status_below}, "
              f"all_recovered={status_rec}")

    hypothesis_supported = all_below and all_recovered and len(results) > 0
    print(f"\nHypothesis 'early-exit mean probe count below half of half-space size': "
          f"{'SUPPORTED' if hypothesis_supported else 'NOT SUPPORTED'}")
    print(f"  All curves/weights below half: {all_below}")
    print(f"  All instances recovered Q=[n]P: {all_recovered}")
    print(f"  Total curve/weight combinations tested: {len(results)}")

    output = {
        "hypothesis": "early-exit mean probe count below half of half-space size",
        "supported": hypothesis_supported,
        "all_below_half": all_below,
        "all_recovered": all_recovered,
        "results": results,
    }
    with open("results_t10787.json", "w") as f:
        json.dump(output, f, indent=2)
    print("\nResults written to results_t10787.json")

    print(f"ECDLP_RESULT_JSON: {{\"ok\": {hypothesis_supported}, \"supported\": {hypothesis_supported}, "
          f"\"all_below_half\": {all_below}, \"all_recovered\": {all_recovered}, "
          f"\"combinations_tested\": {len(results)}}}")

    return 0 if hypothesis_supported else 1


if __name__ == "__main__":
    sys.exit(main())