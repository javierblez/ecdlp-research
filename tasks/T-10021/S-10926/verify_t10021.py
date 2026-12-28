#!/usr/bin/env python3
"""T-10021: empirical quadratic-twist DLP independence verifier.

For 20 deterministic synthetic prime-field curves, this script:

1. Chooses 20 distinct primes p in [2^15, 2^16) (all near 2^16).
2. For each p, samples nonsingular short-Weierstrass curves
       E : y^2 = x^3 + a*x + b
   and their quadratic twists
       E' : y^2 = x^3 + a*d^2*x + b*d^3,   d a nonsquare mod p,
   until BOTH full group orders #E(F_p) and #E'(F_p) are prime.  Thus every
   instance is a prime-order curve on E and on its quadratic twist, with
   r = #E and r' = #E' prime.  The exact orders are counted by O(p)
   Legendre-symbol summation, and the twist identity N_E + N_E' = 2(p+1)
   is checked.
3. Builds points P of order r on E and P' of order r' on E', draws nonzero
   logs n in [1,r) and n' in [1,r'), and forms Q = [n]P, Q' = [n']P'.
4. Recovers n on E by op-counted baby-step giant-step (BSGS), then recovers
   n' on E' by a separate, fresh BSGS.  Both recoveries are certified by
   recomputing [n]P = Q and [n']P' = Q'.
5. Using E-side data only (n, p, r, and the trace t = p+1-r), forms the
   candidate family
       C = { n, -n, n+t, n-t, p+1-n, p+1+n }  (mod r')
   and tests whether any candidate solves the twist DLP.  No n' and no E'
   DLP computation are used to build C.  The expected outcome is 0/20 hits.
6. Reports per-instance and aggregate BSGS work ratios.  The work ratio is a
   finite empirical measurement, not a proof of a Theta(sqrt(r)) barrier or
   of the non-existence of an o(sqrt(r)) algorithm.

The final stdout line is a flat JSON object.  `ok` is derived from the
completion criteria, not hardcoded.
"""

import json
import math
import random
import time

try:
    import numpy as np
except ImportError as exc:  # pragma: no cover
    raise SystemExit('numpy is required for the O(p) point count') from exc

SEED = 10021
N_INSTANCES = 20
MIN_ORDER = 1 << 13
MAX_ORDER = 1 << 17
RUNTIME_LIMIT_S = 90.0

# ----------------------------------------------------------------------------
# Primality and finite-field helpers
# ----------------------------------------------------------------------------

def is_prime(n):
    """Deterministic Miller-Rabin for n < 3.3e24 using the first twelve primes."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            continue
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


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    r = pow(v, (p - 1) // 2, p)
    return -1 if r == p - 1 else 1


def sqrt_mod(n, p):
    """Tonelli-Shanks square root modulo an odd prime p."""
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        raise ValueError("not a quadratic residue")
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        if (r * r) % p != n:
            raise AssertionError("sqrt_mod failure")
        return r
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    if (r * r) % p != n:
        raise AssertionError("sqrt_mod failure")
    return r


# ----------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p (short Weierstrass, y^2 = x^3 + a x + b)
# ----------------------------------------------------------------------------

def ec_add(P, Q, a, p):
    """Affine point addition; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def scalar_mult(k, P, a, p):
    """Double-and-add scalar multiplication; not operation-counted."""
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def scalar_mult_counted(k, P, a, p, counter):
    """Double-and-add scalar multiplication, counting point additions."""
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
            counter[0] += 1
        Q = ec_add(Q, Q, a, p)
        counter[0] += 1
        k >>= 1
    return R


# ----------------------------------------------------------------------------
# Exact point counting and curve setup
# ----------------------------------------------------------------------------

class FieldData:
    """Precomputed x, x^3, and quadratic-residue table for one prime p."""

    def __init__(self, p):
        self.p = p
        self.x = np.arange(p, dtype=np.int64)
        self.x3 = (self.x * self.x * self.x) % p
        # qr[v] is True iff v is a nonzero quadratic residue mod p.
        self.qr = np.zeros(p, dtype=bool)
        roots = np.arange(1, (p + 1) // 2, dtype=np.int64)
        self.qr[(roots * roots) % p] = True
        self.qr[0] = False

    def count_points(self, a, b):
        """Exact # of affine points plus the point at infinity."""
        rhs = (self.x3 + a * self.x + b) % self.p
        return 1 + 2 * int(np.count_nonzero(self.qr[rhs])) + int(np.count_nonzero(rhs == 0))

    def find_point(self, a, b):
        """First affine point on y^2 = x^3 + a*x + b."""
        rhs = (self.x3 + a * self.x + b) % self.p
        hits = np.nonzero(self.qr[rhs])[0]
        if hits.size == 0:
            raise RuntimeError("no affine point found")
        i = int(hits[0])
        return (i, sqrt_mod(int(rhs[i]), self.p))


def make_twist(a, b, p, d):
    """Quadratic twist coefficients for a nonsquare d."""
    return (a * d * d) % p, (b * d * d * d) % p


def find_nonsquare(p):
    for d in range(2, p):
        if legendre(d, p) == -1:
            return d
    raise RuntimeError("no nonsquare found")


# ----------------------------------------------------------------------------
# Operation-counted BSGS for a point of prime order r
# ----------------------------------------------------------------------------

def bsgs(P, Q, r, a, p):
    """Return (n, ops) with [n]P = Q, 0 <= n < r, counting point additions."""
    if Q is None:
        return 0, 0
    m = math.isqrt(r - 1) + 1
    table = {None: 0}
    curr = None
    ops = 0
    for j in range(1, m):
        curr = ec_add(curr, P, a, p)
        ops += 1
        table[curr] = j
    # mP, counted as part of the BSGS cost.
    counter = [0]
    mP = scalar_mult_counted(m, P, a, p, counter)
    ops += counter[0]
    neg_mP = ec_neg(mP, p)
    gamma = Q
    i = 0
    while i * m <= r:
        if gamma in table:
            j = table[gamma]
            n = (i * m + j) % r
            # Independent certification of the returned log.
            if scalar_mult(n, P, a, p) == Q:
                return n, ops
        gamma = ec_add(gamma, neg_mP, a, p)
        ops += 1
        i += 1
    raise RuntimeError("BSGS failed to recover the discrete log")


# ----------------------------------------------------------------------------
# Curve generation
# ----------------------------------------------------------------------------

def prime_list_near_2pow16(count, low=65000, high=1 << 16):
    """Deterministic list of `count` distinct primes in [low, high)."""
    sieve = bytearray(b"\x01") * high
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(high ** 0.5) + 1):
        if sieve[i]:
            start = i * i
            sieve[start:high:i] = b"\x00" * (((high - 1 - start) // i) + 1)
    primes = [i for i in range(low, high) if sieve[i]]
    rng = random.Random(SEED + 1)
    if count > len(primes):
        raise RuntimeError("not enough primes in the requested interval")
    return rng.sample(primes, count)


def generate_instances(field_data_list, rng):
    """Generate N_INSTANCES pairs (E, E') with both orders prime."""
    instances = []
    for idx, fd in enumerate(field_data_list):
        p = fd.p
        d = find_nonsquare(p)
        attempts = 0
        chosen = None
        while attempts < 20000:
            attempts += 1
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            a2, b2 = make_twist(a, b, p, d)
            if (4 * pow(a2, 3, p) + 27 * pow(b2, 2, p)) % p == 0:
                continue
            # Count only #E during the search; the twist order is
            # #E' = 2p+2-#E by the quadratic-twist formula.  For every
            # accepted pair we below re-count #E' exactly and verify the
            # identity, so the final 20 pairs have both orders certified.
            n_e = fd.count_points(a, b)
            n_ep = 2 * p + 2 - n_e
            if not (is_prime(n_e) and is_prime(n_ep)):
                continue
            if n_e == p or n_ep == p:
                continue  # avoid anomalous curves
            if not (MIN_ORDER <= n_e <= MAX_ORDER and MIN_ORDER <= n_ep <= MAX_ORDER):
                continue
            if max(n_e, n_ep) > 2 * min(n_e, n_ep):
                continue
            chosen = (a, b, a2, b2, n_e, n_ep)
            break
        if chosen is None:
            raise RuntimeError(f"failed to generate a prime-order pair for p={p}")
        a, b, a2, b2, r, r_prime = chosen
        instances.append(
            {
                "index": idx,
                "p": p,
                "a": a,
                "b": b,
                "a_twist": a2,
                "b_twist": b2,
                "d_nonsquare": d,
                "r": r,
                "r_prime": r_prime,
            }
        )
    return instances


# ----------------------------------------------------------------------------
# Main experiment
# ----------------------------------------------------------------------------

def main():
    t_start = time.perf_counter()
    rng = random.Random(SEED)
    p_list = prime_list_near_2pow16(N_INSTANCES)
    fields = [FieldData(p) for p in p_list]
    candidates = generate_instances(fields, rng)

    # Exact verification pass: count #E' for every accepted pair and check
    # the twist order identity.  This replaces the search-time formula by a
    # direct O(p) Legendre count for the final 20 instances.
    for inst in candidates:
        actual_ep = fields[inst["index"]].count_points(inst["a_twist"], inst["b_twist"])
        assert actual_ep == inst["r_prime"], "twist order mismatch after search"
        assert inst["r"] + actual_ep == 2 * inst["p"] + 2
        inst["r_prime"] = actual_ep

    rows = []
    e_solves = 0
    twist_fresh_solves = 0
    crossover_solves = 0
    all_verified = True

    for inst in candidates:
        p = inst["p"]
        a, b = inst["a"], inst["b"]
        a2, b2 = inst["a_twist"], inst["b_twist"]
        r, r_prime = inst["r"], inst["r_prime"]
        fd = fields[inst["index"]]

        # Points of the full prime orders.  Since r and r_prime are prime and
        # the points are non-infinity, any non-infinity point has the full order.
        P = fd.find_point(a, b)
        P2 = fd.find_point(a2, b2)
        if P is None or P2 is None:
            raise AssertionError("missing base point")
        if scalar_mult(r, P, a, p) is not None:
            raise AssertionError("[r]P != O")
        if scalar_mult(r_prime, P2, a2, p) is not None:
            raise AssertionError("[r']P' != O")

        # Draw nonzero logs and form targets.
        n = rng.randrange(1, r)
        n_prime = rng.randrange(1, r_prime)
        Q = scalar_mult(n, P, a, p)
        Q2 = scalar_mult(n_prime, P2, a2, p)
        if Q is None or Q2 is None:
            raise AssertionError("target is infinity")

        # Solve E, then solve E' independently.
        n_rec, ops_e = bsgs(P, Q, r, a, p)
        n_prime_rec, ops_e2 = bsgs(P2, Q2, r_prime, a2, p)

        e_ok = (n_rec == n and scalar_mult(n_rec, P, a, p) == Q)
        e2_ok = (
            n_prime_rec == n_prime
            and scalar_mult(n_prime_rec, P2, a2, p) == Q2
        )
        all_verified = all_verified and e_ok and e2_ok
        e_solves += int(e_ok)
        twist_fresh_solves += int(e2_ok)

        # Crossover test from E-side data only.  t is the E trace.
        t = p + 1 - r
        candidates_c = [n, -n, n + t, n - t, p + 1 - n, p + 1 + n]
        hits = []
        for c in candidates_c:
            c_mod = c % r_prime
            if scalar_mult(c_mod, P2, a2, p) == Q2:
                hits.append(c_mod)
        if hits:
            crossover_solves += 1

        rows.append(
            {
                "index": inst["index"],
                "p": p,
                "a": a,
                "b": b,
                "a_twist": a2,
                "b_twist": b2,
                "d_nonsquare": inst["d_nonsquare"],
                "r": r,
                "r_prime": r_prime,
                "n": n,
                "n_prime": n_prime,
                "ops_e": ops_e,
                "ops_e_twist": ops_e2,
                "work_ratio": ops_e2 / ops_e if ops_e else None,
                "crossover_hits": len(hits),
                "e_solved": int(e_ok),
                "twist_fresh_solved": int(e2_ok),
                "verified": int(e_ok and e2_ok),
            }
        )

    runtime_s = time.perf_counter() - t_start

    # Machine-readable instance table (the final stdout line remains the flat
    # JSON summary required by the task).
    import csv

    with open("instances.csv", "w", newline="") as fh:
        writer = csv.writer(fh)
        writer.writerow(
            [
                "index",
                "p",
                "a",
                "b",
                "a_twist",
                "b_twist",
                "d_nonsquare",
                "r",
                "r_prime",
                "n",
                "n_prime",
                "ops_e",
                "ops_e_twist",
                "work_ratio",
                "crossover_hits",
                "e_solved",
                "twist_fresh_solved",
                "verified",
            ]
        )
        for row in rows:
            writer.writerow(
                [
                    row["index"],
                    row["p"],
                    row["a"],
                    row["b"],
                    row["a_twist"],
                    row["b_twist"],
                    row["d_nonsquare"],
                    row["r"],
                    row["r_prime"],
                    row["n"],
                    row["n_prime"],
                    row["ops_e"],
                    row["ops_e_twist"],
                    f"{row['work_ratio']:.12f}",
                    row["crossover_hits"],
                    row["e_solved"],
                    row["twist_fresh_solved"],
                    row["verified"],
                ]
            )

    ratios = [row["work_ratio"] for row in rows if row["work_ratio"] is not None]
    total_ops_e = sum(row["ops_e"] for row in rows)
    total_ops_e2 = sum(row["ops_e_twist"] for row in rows)
    work_ratio_total_ops = total_ops_e2 / total_ops_e if total_ops_e else None
    work_ratio_mean = sum(ratios) / len(ratios) if ratios else None
    work_ratio_median = (
        sorted(ratios)[len(ratios) // 2] if len(ratios) % 2
        else (sorted(ratios)[len(ratios) // 2 - 1] + sorted(ratios)[len(ratios) // 2]) / 2
        if ratios
        else None
    )
    work_ratio_min = min(ratios) if ratios else None
    work_ratio_max = max(ratios) if ratios else None

    ok = (
        len(rows) == N_INSTANCES
        and crossover_solves == 0
        and e_solves == N_INSTANCES
        and twist_fresh_solves == N_INSTANCES
        and all_verified
        and runtime_s < RUNTIME_LIMIT_S
    )

    # Human-readable table (not the final line).
    print("idx p r r_prime n n_prime ops_E ops_E' work_ratio crossover_hits e_ok e2_ok verified")
    for row in rows:
        print(
            f"{row['index']:2d} {row['p']:6d} {row['r']:6d} {row['r_prime']:6d} "
            f"{row['n']:6d} {row['n_prime']:6d} {row['ops_e']:4d} {row['ops_e_twist']:4d} "
            f"{row['work_ratio']:8.4f} {row['crossover_hits']:2d} "
            f"{row['e_solved']:2d} {row['twist_fresh_solved']:2d} {row['verified']:2d}"
        )

    result = {
        "ok": bool(ok),
        "n_instances": len(rows),
        "crossover_solves": crossover_solves,
        "success_probability": (crossover_solves / len(rows)) if rows else None,
        "e_solves": e_solves,
        "twist_fresh_solves": twist_fresh_solves,
        "all_verified": bool(all_verified),
        "work_ratio": work_ratio_total_ops,
        "work_ratio_total_ops": work_ratio_total_ops,
        "work_ratio_per_instance_mean": work_ratio_mean,
        "work_ratio_median": work_ratio_median,
        "work_ratio_min": work_ratio_min,
        "work_ratio_max": work_ratio_max,
        "runtime_s": runtime_s,
        "runtime_limit_s": RUNTIME_LIMIT_S,
        "seed": SEED,
        "e_success_probability": (e_solves / len(rows)) if rows else None,
        "twist_fresh_success_probability": (twist_fresh_solves / len(rows)) if rows else None,
        "all_orders_prime": all(
            is_prime(row["r"]) and is_prime(row["r_prime"]) for row in rows
        ),
        "note": "Finite empirical observation; not a proof of a Theta(sqrt(r)) barrier "
        "or of the non-existence of an o(sqrt(r)) algorithm.",
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()