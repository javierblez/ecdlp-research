#!/usr/bin/env python3
"""T-7428 verifier (pure Python stdlib, deterministic, exact integer arithmetic).

Checks, for the Barreto-Naehrig family
  p(u) = 36u^4+36u^3+24u^2+6u+1, t(u) = 6u^2+1,
  v(u) = 6u^2+4u+1,              r(u) = 36u^4+36u^3+18u^2+6u+1:
  (i)   p + 1 - t = r
  (ii)  4p = t^2 + 3v^2
  (iii) r | (p^4 - p^2 + 1) = Phi_12(p)   (exact integer quotient q = (...)/r > 0)

on BN254 (u = 4965661367192848881, curve y^2 = x^3 + 3, G1 = (1,2)) and on the
first 15 small seeds u >= 1 for which p and r are provably prime (deterministic
13-base Miller-Rabin is exhaustive for n < 3.317044064679887385961981e24, and
the seed scan stays far below that bound), the embedding degree is exactly
k = 12 (ord_r(p) = 12, checked against all proper divisors of 12), and a
non-identity point G1 on y^2 = x^3 + 3 satisfies [r]G1 = O.

All diagnostics go to stderr; stdout is exactly {"ok": true} or {"ok": false}.
"""
import sys
import json
import time

T0 = time.time()


def log(msg):
    print(msg, file=sys.stderr)


# ---------------------------------------------------------------- BN family
def bn_p(u):
    return 36 * u ** 4 + 36 * u ** 3 + 24 * u ** 2 + 6 * u + 1


def bn_t(u):
    return 6 * u ** 2 + 1


def bn_v(u):
    return 6 * u ** 2 + 4 * u + 1


def bn_r(u):
    return 36 * u ** 4 + 36 * u ** 3 + 18 * u ** 2 + 6 * u + 1


def bn_q4(u):
    return 36 * u ** 4 - 36 * u ** 3 + 18 * u ** 2 - 6 * u + 1


def check_identities(u):
    """All three polynomial identities; returns (ok, (p, t, v, r, q))."""
    p, t, v, r = bn_p(u), bn_t(u), bn_v(u), bn_r(u)
    ok1 = (p + 1 - t == r)
    ok2 = (4 * p == t * t + 3 * v * v)
    phi = p ** 4 - p ** 2 + 1
    q, rem = divmod(phi, r)
    ok3 = (rem == 0) and (q > 0) and (r * q == phi)
    return (ok1 and ok2 and ok3), (p, t, v, r, q)


# ------------------------------------------------- deterministic Miller-Rabin
def sieve(limit):
    flags = [True] * (limit + 1)
    flags[0] = flags[1] = False
    i = 2
    while i * i <= limit:
        if flags[i]:
            for j in range(i * i, limit + 1, i):
                flags[j] = False
        i += 1
    return [n for n in range(2, limit + 1) if flags[n]]


TRIAL_PRIMES = sieve(300)            # cheap exact prefilter
# Deterministic-correct bases (first 13 primes) for all n < 3.317044064679887e24
PROVEN_BOUND = 3317044064679887385961981
PROVEN_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
MR64_BASES = sieve(312)              # 64 prime bases: strong PRP beyond bound


def is_prime(n):
    """Deterministic Miller-Rabin (13 prime bases) for n < 3.317e24;
    64-prime-base strong PRP above that bound."""
    if n < 2:
        return False
    for sp in TRIAL_PRIMES:
        if n % sp == 0:
            return n == sp
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = PROVEN_BASES if n < PROVEN_BOUND else MR64_BASES
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


# --------------------------------------------------- exact order / embedding
def order_is_12(p, r):
    """ord_r(p) == 12 exactly, against every proper divisor of 12."""
    if pow(p, 12, r) != 1:
        return False
    return all(pow(p, d, r) != 1 for d in (1, 2, 3, 4, 6))


# ------------------------------------------------------- Tonelli-Shanks sqrt
def tonelli(a, p):
    """x with x^2 = a (mod p) for odd prime p, or None if a is a non-residue."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t_, r_ = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t_ != 1:
        i, tmp = 0, t_
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t_, r_ = i, b * b % p, t_ * (b * b) % p, r_ * b % p
    return r_


# ------------------------------------- projective arithmetic on y^2 = x^3+3
IDENT = (0, 1, 0)


def pt_dbl(P, p):
    X, Y, Z = P
    if Z == 0:
        return IDENT
    yy = Y * Y % p
    s = 4 * X * yy % p
    m = 3 * X * X % p                     # a = 0
    x3 = (m * m - 2 * s) % p
    y3 = (m * (s - x3) - 8 * yy * yy) % p
    z3 = 2 * Y * Z % p
    return (x3, y3, z3)


def pt_add(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    u1 = X1 * Z2 * Z2 % p
    u2 = X2 * Z1 * Z1 % p
    s1 = Y1 * Z2 * Z2 * Z2 % p
    s2 = Y2 * Z1 * Z1 * Z1 % p
    if u1 == u2:
        if s1 != s2:
            return IDENT
        return pt_dbl(P, p)
    h = (u2 - u1) % p
    rr = (s2 - s1) % p
    h2 = h * h % p
    h3 = h2 * h % p
    u1h2 = u1 * h2 % p
    x3 = (rr * rr - h3 - 2 * u1h2) % p
    y3 = (rr * (u1h2 - x3) - s1 * h3) % p
    z3 = h * Z1 * Z2 % p
    return (x3, y3, z3)


def pt_mul(k, P, p):
    """[k]P by double-and-add (k >= 0)."""
    acc, add = IDENT, P
    while k:
        if k & 1:
            acc = pt_add(acc, add, p)
        add = pt_dbl(add, p)
        k >>= 1
    return acc


def on_curve_affine(x, y, p):
    return (y * y - (x * x * x + 3)) % p == 0


def find_point(p):
    """Deterministic scan for an affine point (x, y), y != 0, on y^2 = x^3 + 3."""
    x = 0
    while True:
        rhs = (x * x * x + 3) % p
        y = tonelli(rhs, p)
        if y is not None and y != 0:
            return (x, y)
        x += 1


# -------------------------------------------------------------- BN254 checks
U254 = 4965661367192848881


def verify_bn254():
    ok, (p, t, v, r, q) = check_identities(U254)
    log("[BN254] u = %d" % U254)
    log("[BN254] p bits = %d, r bits = %d" % (p.bit_length(), r.bit_length()))
    log("[BN254] p = %d" % p)
    log("[BN254] r = %d" % r)
    log("[BN254] identities p+1-t=r, 4p=t^2+3v^2, r|p^4-p^2+1 (quotient %d bits): %s"
        % (q.bit_length(), ok))
    u_pr = is_prime(U254)
    p_pr = is_prime(p)
    r_pr = is_prime(r)
    log("[BN254] u primality (13-base deterministic MR): %s (u primality is not required)"
        % u_pr)
    log("[BN254] p prime (64-prime-base strong PRP, 254-bit): %s" % p_pr)
    log("[BN254] r prime (64-prime-base strong PRP, 254-bit): %s" % r_pr)
    k12 = order_is_12(p, r)
    log("[BN254] ord_r(p) = 12 exactly: %s" % k12)
    g1 = (1, 2)
    oc = on_curve_affine(g1[0], g1[1], p)
    log("[BN254] G1 = (1,2) on y^2 = x^3 + 3: %s" % oc)
    rg = pt_mul(r, (g1[0], g1[1], 1), p)
    g_ok = (rg == IDENT)
    log("[BN254] [r]G1 = O: %s" % g_ok)
    extra = (p % 3 == 1) and (p != r) and ((r - 1) % 12 == 0)
    log("[BN254] sanity p%%3==1, p!=r, 12|r-1: %s" % extra)
    return ok and p_pr and r_pr and k12 and oc and g_ok and extra


# ---------------------------------------------------------- small seed sweep
U_MAX = 60000
N_SEEDS = 15


def find_seeds():
    seeds = []
    u = 1
    while u <= U_MAX and len(seeds) < N_SEEDS:
        idok, (p, t, v, r, q) = check_identities(u)
        if idok and p > 4 and is_prime(r) and is_prime(p) and order_is_12(p, r):
            x, y = find_point(p)
            if pt_mul(r, (x, y, 1), p) == IDENT:
                seeds.append((u, p, r, t, v))
                log("[seed %02d] u=%d p=%d r=%d t=%d v=%d (prime p,r; ord_r(p)=12; [r]G=O)"
                    % (len(seeds), u, p, r, t, v))
        u += 1
    log("[seeds] found %d seeds in u <= %d (elapsed %.1fs)" % (len(seeds), u - 1, time.time() - T0))
    return seeds


def verify_seeds(seeds):
    allok = len(seeds) == N_SEEDS
    for (u, p, r, t, v) in seeds:
        idok, _ = check_identities(u)
        ok = (idok and (u, p, r, t, v) == (u, bn_p(u), bn_r(u), bn_t(u), bn_v(u))
              and is_prime(p) and is_prime(r) and order_is_12(p, r))
        allok = allok and ok
    return allok


def main():
    log("== T-7428 verifier (pure stdlib, deterministic) ==")
    ok254 = verify_bn254()
    seeds = find_seeds()
    ok_seeds = verify_seeds(seeds)
    log("[seeds] all %d re-checks pass: %s" % (len(seeds), ok_seeds))
    ok = ok254 and ok_seeds and len(seeds) == N_SEEDS
    log("elapsed %.2fs; overall ok = %s" % (time.time() - T0, ok))
    print(json.dumps({"ok": bool(ok)}))


if __name__ == "__main__":
    main()
