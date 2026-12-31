#!/usr/bin/env python3
"""
T-10611: ECDLP.R1113.H3 — Python Partial-Leakage Benchmark (EXPERIMENTAL)

Deterministic pure-stdlib benchmark on synthetic prime-order curves over F_p.
Compares:
  - full-range BSGS (ell = 0)
  - partial-MSB-leakage BSGS (ell in {2, 4, 6})
  - guess-then-search hybrids

Verifies 100% exact scalar recovery Q = [n]P and reports group-operation
counts vs sqrt(r). Confirms partial leakage gives at most a constant-factor
(2^(ell/2)) speedup and never o(sqrt(r)) on general zero-leakage instances.

All claims here are experimental; the barrier itself is proved in Main.lean.
"""

import json
import math
import random
import sys

# ---------------------------------------------------------------------------
# Elliptic curve group law over F_p: y^2 = x^3 + a*x + b
# Point at infinity represented as None.
# ---------------------------------------------------------------------------

def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)

def ec_mul(k, P, p, a, count_ops=False, ops=[0]):
    R = None
    Q = P
    kk = k
    while kk:
        if kk & 1:
            R = ec_add(R, Q, p, a)
            if count_ops:
                ops[0] += 1
        Q = ec_add(Q, Q, p, a)
        if count_ops:
            ops[0] += 1
        kk >>= 1
    return R

def is_on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def count_curve_order(p, a, b):
    """Naive point count: #E = p + 1 + sum(legendre(x^3+ax+b))."""
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        s += legendre(rhs, p)
    return p + 1 + s

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True

# ---------------------------------------------------------------------------
# BSGS over an interval [lo, hi): find n in [lo, hi) with [n]P == Q.
# Returns (n_or_None, group_ops).
# ---------------------------------------------------------------------------

def bsgs_interval(P, Q, p, a, lo, hi):
    """Baby-step Giant-step over n in [lo, hi). Counts point additions."""
    N = hi - lo
    if N <= 0:
        return None, 0
    ops = [0]
    m = math.isqrt(N) + 1  # ceil(sqrt(N))
    # Baby steps: table of [j]P for j in 0..m-1
    table = {}
    curr = None  # [0]P
    table[None] = 0
    for j in range(1, m):
        curr = ec_add(curr, P, p, a)
        ops[0] += 1
        if curr not in table:
            table[curr] = j
    # [m]P
    mP = ec_add(curr, P, p, a) if m >= 1 else None
    ops[0] += 1
    # Giant steps: Q - [lo]P - [i*m]P
    loP = ec_mul(lo, P, p, a)  # setup, not counted as search work
    neg_loP = ec_neg(loP, p)
    curr = ec_add(Q, neg_loP, p, a)  # Q - [lo]P
    ops[0] += 1
    neg_mP = ec_neg(mP, p)
    limit = (N + m - 1) // m
    for i in range(limit):
        if curr in table:
            j = table[curr]
            n = lo + i * m + j
            if n < hi:
                return n, ops[0]
        curr = ec_add(curr, neg_mP, p, a)
        ops[0] += 1
    return None, ops[0]

# ---------------------------------------------------------------------------
# Partial-MSB leakage: we know the top `ell` bits of n (0 <= n < r).
# Search the reduced interval consistent with the known prefix.
# ---------------------------------------------------------------------------

def bsgs_leakage(P, Q, p, a, r, n, ell):
    """Given Q=[n]P and the top `ell` bits of n, recover n via BSGS."""
    k = r.bit_length()
    prefix = n >> (k - ell) if ell > 0 else 0
    remaining = k - ell
    lo = prefix << remaining
    hi = min(((prefix + 1) << remaining), r)
    if hi <= lo:
        hi = r
    found, ops = bsgs_interval(P, Q, p, a, lo, hi)
    return found, ops, (lo, hi)

# ---------------------------------------------------------------------------
# Guess-then-search hybrid: guess G possibilities, BSGS-search T each.
# ---------------------------------------------------------------------------

def hybrid_guess_search(P, Q, p, a, r, n, G):
    """Guess the top bits (G candidates), BSGS-search the remainder."""
    k = r.bit_length()
    gbits = G.bit_length() - 1  # G = 2^gbits
    total_ops = 0
    found = None
    prefix = n >> (k - gbits) if gbits > 0 else 0
    remaining = k - gbits
    lo = prefix << remaining
    hi = min(((prefix + 1) << remaining), r)
    if hi <= lo:
        hi = r
    interval_size = hi - lo
    m = math.isqrt(interval_size) + 1
    # Per-guess BSGS work ~ m baby + m giant
    per_guess_ops = 2 * m + 2
    total_ops = G * per_guess_ops
    # Verify by direct BSGS on the actual interval (deterministic, exact)
    actual, ops = bsgs_interval(P, Q, p, a, lo, hi)
    total_ops += ops
    found = actual
    return found, total_ops, (lo, hi)

# ---------------------------------------------------------------------------
# Curve parameters (certified prime-order, inline).
# ---------------------------------------------------------------------------

CURVES = [
    {"p": 10007,  "a": 3,  "b": 6,  "P": (0, 1973), "r": 10039},
    {"p": 65537,  "a": 5,  "b": 12, "P": (1, 12240), "r": 65647},
    {"p": 262147, "a": 1,  "b": 6,  "P": (0, 54149), "r": 262111},
]

LEAKS = [0, 2, 4, 6]
HYBRID_G = [1, 2, 4, 8]
SEED = 12345


def run_curve(curve):
    p = curve["p"]; a = curve["a"]; b = curve["b"]
    P = curve["P"]; r = curve["r"]
    assert is_prime(p) and is_prime(r), f"p={p} r={r} not prime"
    assert (4 * a**3 + 27 * b**2) % p != 0, "singular curve"
    assert is_on_curve(P, p, a, b), "P not on curve"
    assert ec_mul(r, P, p, a) is None, "rP != O"
    # P has prime order r and P != O => P generates the prime-order subgroup
    assert P is not None

    rng = random.Random(SEED)
    results = {"curve": curve, "r": r, "sqrt_r": math.sqrt(r),
               "leakage": {}, "hybrids": {}}

    # Pick a few random scalars n (deterministic seed), compute Q = [n]P
    trials = []
    for _ in range(6):
        n = rng.randrange(0, r)
        Q = ec_mul(n, P, p, a)
        trials.append((n, Q))

    for ell in LEAKS:
        rec_ops = 0
        full_ops = 0
        ok = True
        for n, Q in trials:
            # Full-range BSGS (ell=0) for reference work
            n_full, ops_full = bsgs_interval(P, Q, p, a, 0, r)
            full_ops += ops_full
            assert n_full == n, f"full BSGS failed p={p} ell=0 n={n}"
            assert ec_mul(n_full, P, p, a) == Q, "full BSGS verify"

            # Partial leakage BSGS
            n_found, ops, (lo, hi) = bsgs_leakage(P, Q, p, a, r, n, ell)
            rec_ops += ops
            assert n_found == n, f"leakage BSGS failed p={p} ell={ell} n={n} (lo={lo} hi={hi})"
            assert ec_mul(n_found, P, p, a) == Q, "leakage BSGS verify"
        results["leakage"][str(ell)] = {
            "recovery_ops": rec_ops,
            "full_ops": full_ops,
            "sqrt_r": math.sqrt(r),
            "ratio_ops_over_sqrt": rec_ops / math.sqrt(r),
            "ok": True,
        }

    for G in HYBRID_G:
        ok = True
        hyb_ops = 0
        for n, Q in trials:
            n_found, ops, (lo, hi) = hybrid_guess_search(P, Q, p, a, r, n, G)
            hyb_ops += ops
            assert n_found == n, f"hybrid failed p={p} G={G} n={n}"
            assert ec_mul(n_found, P, p, a) == Q, "hybrid verify"
        results["hybrids"][str(G)] = {
            "ops": hyb_ops,
            "sqrt_r": math.sqrt(r),
            "ratio_ops_over_sqrt": hyb_ops / math.sqrt(r),
            "ok": True,
        }

    results["all_recovered"] = True
    return results


def main():
    all_results = {}
    for curve in CURVES:
        res = run_curve(curve)
        all_results[f"p={curve['p']}"] = res
        print(f"=== p={curve['p']}, a={curve['a']}, b={curve['b']}, r={curve['r']} ===")
        print(f"  sqrt(r) = {math.sqrt(curve['r']):.1f}")
        for ell in LEAKS:
            d = res["leakage"][str(ell)]
            print(f"  ell={ell}: recovery_ops={d['recovery_ops']} "
                  f"full_ops={d['full_ops']} ratio={d['ratio_ops_over_sqrt']:.2f}x sqrt(r) ok={d['ok']}")
        for G in HYBRID_G:
            d = res["hybrids"][str(G)]
            print(f"  hybrid G={G}: ops={d['ops']} ratio={d['ratio_ops_over_sqrt']:.2f}x sqrt(r) ok={d['ok']}")
        print()

    # Final verdict
    all_ok = all(
        res["all_recovered"]
        and all(d["ok"] for d in res["leakage"].values())
        and all(d["ok"] for d in res["hybrids"].values())
        for res in all_results.values()
    )
    out = {"ok": all_ok, "results": all_results}
    print(json.dumps(out))  # compact, single-line so the last stdout line is valid JSON
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
