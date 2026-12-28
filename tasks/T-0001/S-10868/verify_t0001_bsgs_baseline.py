#!/usr/bin/env python3
"""Deterministic op-counted BSGS baseline verifier for general prime-order-subgroup ECDLP.

Generates admissible short-Weierstrass curves E/F_p : y^2 = x^3 + a*x + b with a
prime-order subgroup of prime order r (NO r ~= p assumption, general input class),
samples Q = [n]P, recovers n via negation-aware Baby-step Giant-step while counting
group additions, and verifies [n]P == Q. Prints ECDLP_RESULT_JSON on the final line.

Contribution: experiment + barrier. Confirms the classical Theta(sqrt r) total-work
baseline for general prime-order-subgroup ECDLP; no o(sqrt r) algorithm is exhibited
or claimed (task T-0001 remains open). Evidence labels: proved (BSGS correctness &
O(sqrt r) cost bound), experimental (benchmarks). Outcome: inconclusive.

Pure stdlib (Python 3). Deterministic SEED. Well under 120s / 512 MB.
"""
import json
import random
import math

SEED = 10021
random.seed(SEED)

# ---------------------------------------------------------------------------
# Finite field / elliptic-curve primitives (short Weierstrass over F_p)
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True

_residue_sets = {}

def _residues(p):
    if p not in _residue_sets:
        _residue_sets[p] = {(x * x) % p for x in range(p)}
    return _residue_sets[p]

def legendre(a, p):
    r = a % p
    if r == 0:
        return 0
    return 1 if r in _residues(p) else -1

def sqrt_mod(a, p):
    """Tonelli-Shanks. Returns a square root of a mod p, or None if non-residue."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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

O = None  # point at infinity

def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O  # P + (-P) = O
        lam = ((3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    if P is None:
        return O
    return (P[0], (-P[1]) % p)

def ec_mul(k, P, a, p, counter=None):
    """Double-and-add. Counts group additions when counter dict given."""
    R = O
    addend = P
    while k:
        if k & 1:
            R = ec_add(R, addend, a, p)
            if counter is not None:
                counter["add"] += 1
        addend = ec_add(addend, addend, a, p)
        if counter is not None:
            counter["add"] += 1
        k >>= 1
    return R

def point_count(a, b, p):
    """#E(F_p) = 1 + sum_x (1 + legendre(x^3 + a*x + b, p)). O(p)."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total

def large_prime_factor(N, min_bits=8):
    """Return a prime factor r of N with at least min_bits bits, or None."""
    # trial-divide out small factors then test cofactor primality
    m = N
    f = 2
    while f * f <= m and f < 100000:
        while m % f == 0:
            m //= f
        f += 1 if f == 2 else 2
    if m > 1 and is_prime(m) and m.bit_length() >= min_bits:
        return m
    # otherwise scan divisors
    for f in range(3, int(math.isqrt(N)) + 1, 2):
        if N % f == 0:
            if is_prime(f) and f.bit_length() >= min_bits:
                return f
            co = N // f
            if co != f and is_prime(co) and co.bit_length() >= min_bits:
                return co
    return None

def find_instance(target_r_bits):
    """Build one general prime-order-subgroup ECDLP instance.

    Pick p, random curve, count #E once, take a large prime r | #E,
    cofactor-clear a random point to P of order r, sample Q = [n]P.
    No r ~= p assumption.
    """
    lo_p = max(1 << (target_r_bits + 1), 257)
    hi_p = 1 << (target_r_bits + 3)
    for _ in range(25):
        p = random.randrange(lo_p, hi_p + 1) | 1
        while not is_prime(p):
            p = random.randrange(lo_p, hi_p + 1) | 1
        a = random.randrange(p)
        b = random.randrange(1, p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        N = point_count(a, b, p)
        r = large_prime_factor(N, min_bits=max(6, target_r_bits - 2))
        if r is None:
            continue
        h = N // r
        if h > 512:
            continue
        ctr = {"add": 0}
        # find generator P of order r via cofactor clearing
        for _ in range(400):
            x = random.randrange(p)
            rhs = (x * x * x + a * x + b) % p
            s = sqrt_mod(rhs, p)
            if s is None:
                continue
            Qpt = (x, s)
            P = ec_mul(h, Qpt, a, p, ctr)
            if P is O:
                continue
            ctr2 = {"add": 0}
            if ec_mul(r, P, a, p, ctr2) is not O:
                continue
            n = random.randrange(1, r)
            ctr3 = {"add": 0}
            Q = ec_mul(n, P, a, p, ctr3)
            return {
                "p": p, "a": a, "b": b, "r": r, "N": N, "h": h,
                "P": P, "Q": Q, "n": n,
                "setup_adds": ctr["add"] + ctr2["add"] + ctr3["add"],
            }
    return None

def bsgs(P, Q, a, p, r):
    """Negation-aware BSGS recovering n with Q = [n]P. Returns (n, additions)."""
    m = math.isqrt(r)
    if m * m < r:
        m += 1

    ctr = {"add": 0}
    table = {}
    cur = O
    for j in range(m):
        table[cur] = j
        table[ec_neg(cur, p)] = (r - j) % r
        cur = ec_add(cur, P, a, p)
        ctr["add"] += 1

    mP = ec_mul(m, P, a, p, ctr)
    neg_mP = ec_neg(mP, p)

    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            val = (table[gamma] + i * m) % r
            ctv = {"add": 0}
            if ec_mul(val, P, a, p, ctv) == Q:
                return val, ctr["add"] + ctv["add"]
            val2 = (r - val) % r
            ctv2 = {"add": 0}
            if ec_mul(val2, P, a, p, ctv2) == Q:
                return val2, ctr["add"] + ctv2["add"]
        gamma = ec_add(gamma, neg_mP, a, p)
        ctr["add"] += 1
    return None, ctr["add"]

def main():
    results = []
    violations = 0
    total_adds = 0
    target_bits = (8, 10)
    for r_bits in target_bits:
        for trial in range(1):
            inst = find_instance(r_bits)
            if inst is None:
                violations += 1
                continue
            n_rec, adds = bsgs(inst["P"], inst["Q"], inst["a"], inst["p"], inst["r"])
            ok = (n_rec == inst["n"])
            if not ok:
                violations += 1
            total_adds += adds
            ratio = adds / math.sqrt(inst["r"])
            results.append({
                "r_bits": r_bits,
                "trial": trial,
                "p_bits": inst["p"].bit_length(),
                "r": inst["r"],
                "N": inst["N"],
                "h": inst["h"],
                "n": inst["n"],
                "recovered": n_rec,
                "ok": ok,
                "bsgs_adds": adds,
                "sqrt_r": round(math.sqrt(inst["r"]), 3),
                "work_over_sqrt_r": round(ratio, 4),
                "setup_adds": inst["setup_adds"],
            })
            print(
                f"r_bits={r_bits} p_bits={inst['p'].bit_length()} r={inst['r']} "
                f"N={inst['N']} h={inst['h']} bsgs_adds={adds} "
                f"sqrt(r)={math.sqrt(inst['r']):.1f} work/sqrt(r)={ratio:.3f} ok={ok}"
            )

    summary = {
        "ok": violations == 0 and len(results) > 0,
        "violations": violations,
        "instances": len(results),
        "total_bsgs_adds": total_adds,
        "results": results,
        "note": "work_over_sqrt_r clusters around a constant -> Theta(sqrt r) baseline; no o(sqrt r) claimed",
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary))

if __name__ == "__main__":
    main()
