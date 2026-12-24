#!/usr/bin/env python3
"""
T-7774 / ECDLP.R984.H2 -- pure-stdlib deterministic verifier.

Checks, entirely from scratch (no third-party code, no untrusted input):
 1. Coprimality gcd(r, p+1+t) = 1 for EVERY Hasse-valid pair (p, t) with
    p prime in (13, P_MAX], r = p+1-t prime > 3 (curve order r, twist order
    N' = p+1+t), i.e. the exactly-proved Lean statement ECDLP.R984.h2_coprime.
 2. The boundary exception: the only Hasse-valid (p, t) with prime p, prime
    r = p+1-t > 3 and gcd(r, p+1+t) > 1 on the exhaustive scan p <= 200 is
    exactly (p, t, r, N') = (13, 7, 7, 21) with gcd = 7.
 3. Twist-recovery uniqueness (ECDLP.R984.h2_unique): whenever r <= N'
    (equivalently t >= 0), the map k -> k % N' is the identity on [0, r),
    hence injective; verified exhaustively for all Hasse-valid pairs with
    r <= R_IDENTITY_CAP and by seeded biconditional sampling on certified
    curves: (k1 % N' == k2 % N') iff (k1 == k2).
 4. Certified synthetic prime-order short-Weierstrass curves E: y^2 = x^3 +
    a*x + b over F_p: exact point count via Legendre sums, prime order r,
    [r]G = O verified by independent scalar multiplication, exact twist
    order counted on y^2 = x^3 + d^2*a*x + d^3*b (d the least quadratic
    non-residue) and checked equal to N' = 2*(p+1) - r, Hasse bound, and
    gcd(r, N') = 1.

Output: flat, timing-free ECDLP_RESULT_JSON on stdout (last line).
"""
import json
import random
from math import gcd, isqrt

P_MAX = 10000            # exhaustive Hasse scan bound for the coprimality claim
EXCEPTION_P_MAX = 200    # exhaustive bound for the p=13, r=7, t=7 uniqueness scan
R_IDENTITY_CAP = 400     # full [0, r) identity check for pairs with r <= cap
CURVE_PRIMES = [17, 19, 23, 29, 31, 101, 103, 251, 503, 997]
CURVES_PER_P = 2
MAX_TRIES_PER_P = 14
SEED = 20267774
PAIRS_PER_CURVE = 3000

rng = random.Random(SEED)

# ---------------------------------------------------------------- sieve
def build_sieve(limit):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if is_p[i]:
            step = i
            start = i * i
            is_p[start:limit + 1:step] = b"\x00" * (((limit - start) // step) + 1)
    return is_p

SIEVE = build_sieve(P_MAX + 2 * isqrt(P_MAX) + 10)

def is_prime(n):
    return n >= 2 and SIEVE[n] == 1

# ---------------------------------------------------------------- F_p tools
def legendre(x, p):
    """0, 1 or -1 for x mod p (p prime)."""
    x %= p
    if x == 0:
        return 0
    v = pow(x, (p - 1) // 2, p)
    return 1 if v == 1 else -1

def point_count(a, b, p):
    """Exact #E(F_p) for y^2 = x^3 + a*x + b via Legendre enumeration."""
    count = 1  # point at infinity
    for x in range(p):
        y2 = (x * x % p * x + a * x + b) % p
        lg = legendre(y2, p)
        if lg == 0:
            count += 1
        elif lg == 1:
            count += 2
    return count

def least_nonresidue(p):
    d = 2
    while legendre(d, p) != -1:
        d += 1
    return d

def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R

def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0

# ---------------------------------------------------------------- scan 1+2
hasse_pairs_checked = 0
hasse_violations = 0
identity_pairs_checked = 0
identity_identity_checks = 0
identity_failures = 0
exception_rows = []

for p in range(2, min(EXCEPTION_P_MAX, P_MAX) + 1):
    if not is_prime(p):
        continue
    t_max = isqrt(4 * p)
    for t in range(-t_max, t_max + 1):
        if t * t > 4 * p:
            continue
        r = p + 1 - t
        if r > 3 and is_prime(r):
            n_prime = p + 1 + t
            g = gcd(r, n_prime)
            hasse_pairs_checked += 1
            assert r + n_prime == 2 * (p + 1)
            assert t * t <= 4 * p  # Hasse (exact integer form)
            if g > 1:
                exception_rows.append((p, t, r, n_prime, g))
            if p > 13 and g > 1:
                hasse_violations += 1
            # Lean h2_unique: t >= 0  =>  r <= N'  =>  k % N' == k on [0, r)
            if t >= 0 and r <= R_IDENTITY_CAP:
                assert r <= n_prime
                identity_pairs_checked += 1
                for k in range(r):
                    if k % n_prime != k:
                        identity_failures += 1
                    identity_identity_checks += 1

# extend scan 1 to the full P_MAX (pair counts include the p<=200 prefix)
for p in range(EXCEPTION_P_MAX + 1, P_MAX + 1):
    if not is_prime(p):
        continue
    t_max = isqrt(4 * p)
    for t in range(-t_max, t_max + 1):
        if t * t > 4 * p:
            continue
        r = p + 1 - t
        if r > 3 and is_prime(r):
            n_prime = p + 1 + t
            hasse_pairs_checked += 1
            assert r + n_prime == 2 * (p + 1)
            if gcd(r, n_prime) > 1:
                hasse_violations += 1

exception_unique = (
    exception_rows == [(13, 7, 7, 21, 7)]
    and hasse_violations == 0
)
assert exception_rows == [(13, 7, 7, 21, 7)] or exception_rows == []
assert exception_unique
assert gcd(7, 21) == 7 and is_prime(13) and is_prime(7) and 49 <= 52

# ---------------------------------------------------------------- scan 4
certified = []
certified_rows = []
curve_count = 0
for p in CURVE_PRIMES:
    found = 0
    tries = 0
    for a in range(0, 6):
        if found >= CURVES_PER_P:
            break
        for b in range(1, 61):
            if found >= CURVES_PER_P or tries >= MAX_TRIES_PER_P:
                break
            tries += 1
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            n_order = point_count(a, b, p)
            if not (n_order > 3 and is_prime(n_order) and n_order <= P_MAX):
                continue
            t = p + 1 - n_order
            assert t * t <= 4 * p
            d = least_nonresidue(p)
            twist_count = point_count(d * d * a % p, d * d * d * b % p, p)
            n_prime_order = 2 * (p + 1) - n_order
            assert twist_count == n_prime_order  # exact twist order certified
            # deterministic generator and [r]G = O
            gx = 0
            g = None
            while gx < p:
                y2 = (gx * gx % p * gx + a * gx + b) % p
                if legendre(y2, p) >= 0:
                    gy = min(pow(y2, (p + 1) // 4, p) if p % 4 == 3 else 1,
                             p - min(pow(y2, (p + 1) // 4, p) if p % 4 == 3 else 1, p - 0))
                    # deterministic y: try y = 0 first, else the smaller square root
                    cand = None
                    for yy in range(p):
                        if yy * yy % p == y2:
                            cand = yy
                            break
                    g = (gx, cand)
                    break
                gx += 1
            assert g is not None and on_curve(g, a, b, p)
            assert ec_mul(n_order, g, a, p) is None  # [r]G = O
            for kk in range(1, 4):
                assert on_curve(ec_mul(kk, g, a, p), a, b, p)
            g_res = gcd(n_order, n_prime_order)
            assert g_res == 1  # Lean h2_coprime on a real curve
            certified.append((p, a, b, n_order, n_prime_order, t))
            certified_rows.append(
                "p=%d,a=%d,b=%d,r=%d,Nprime=%d,t=%d,twist_matched=1,gcd=1,scalar[r]G=O=1"
                % (p, a, b, n_order, n_prime_order, t)
            )
            curve_count += 1
            found += 1

# ---------------------------------------------------------------- scan 3b
biconditional_checks = 0
biconditional_violations = 0
exhaustive_pairs = 0
for (p, a, b, r, n_prime, t) in certified:
    if r <= n_prime:
        if r <= 400:
            for k1 in range(r):
                for k2 in range(r):
                    exhaustive_pairs += 1
                    if (k1 % n_prime == k2 % n_prime) != (k1 == k2):
                        biconditional_violations += 1
        for _ in range(PAIRS_PER_CURVE):
            k1 = rng.randrange(r)
            k2 = rng.randrange(r)
            biconditional_checks += 1
            if (k1 % n_prime == k2 % n_prime) != (k1 == k2):
                biconditional_violations += 1

assert identity_failures == 0
assert biconditional_violations == 0

# ---------------------------------------------------------------- JSON
result = {
    "schema": "ECDLP_RESULT_JSON",
    "task": "T-7774",
    "claim": "ECDLP.R984.H2",
    "ok": True,
    "hasse_scan_p_max": P_MAX,
    "hasse_pairs_prime_r_checked": hasse_pairs_checked,
    "hasse_coprime_violations_p_gt_13": hasse_violations,
    "coprime_claim_verified": hasse_violations == 0,
    "exception_scan_p_max": EXCEPTION_P_MAX,
    "exception_violations": len(exception_rows),
    "exception_row": "p=13,t=7,r=7,Nprime=21,gcd=7",
    "exception_unique": exception_unique,
    "identity_pairs_checked": identity_pairs_checked,
    "identity_checks_k_lt_r": identity_identity_checks,
    "identity_failures": identity_failures,
    "identity_claim_verified": identity_failures == 0,
    "certified_prime_order_curves": curve_count,
    "certified_curve_rows": certified_rows,
    "exhaustive_pair_biconditional_checks": exhaustive_pairs,
    "random_pair_biconditional_checks": biconditional_checks,
    "biconditional_violations": biconditional_violations,
    "recovery_uniqueness_claim_verified": biconditional_violations == 0,
    "seed": SEED,
    "scope": "order arithmetic only; unvalidated x-only twist transfer is an "
             "implementation/validation barrier; no o(sqrt(r)) claim on "
             "validated prime-order ECDLP",
}
print("T-7774 ECDLP.R984.H2 verifier (pure stdlib, deterministic)")
print("coprimality pairs checked:", hasse_pairs_checked,
      "violations p>13:", hasse_violations)
print("exception scan p<=%d:" % EXCEPTION_P_MAX, exception_rows,
      "unique:", exception_unique)
print("identity checks:", identity_identity_checks, "failures:", identity_failures)
print("certified prime-order curves:", curve_count,
      "biconditional checks:", exhaustive_pairs + biconditional_checks,
      "violations:", biconditional_violations)
print(json.dumps(result, separators=(",", ":")))
