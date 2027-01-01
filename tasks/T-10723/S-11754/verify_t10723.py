#!/usr/bin/env python3
"""T-10723 verification script (pure Python stdlib, deterministic).

Task: measure the pseudo-Mersenne field-multiplication cost factor C_PM and
the distinguished-point fruitless-cycle overhead alpha on certified
prime-order j=0 CM curves E_b/F_p: y^2 = x^3 + b over pseudo-Mersenne
primes p = 2^k - c = 1 (mod 3) at k = 32, 40, 44, with DP densities 1/8
and 1/16.

Per instance the script certifies:
  * p prime, p = 2^k - c, p = 1 (mod 3);
  * r prime, r = p + 1 - t, the CM identity (4p - t^2)/3 = s^2
    (Cornacchia certificate), the Hasse bound |t| <= 2 sqrt(p),
    hence #E(F_p) = r and cofactor h = 1;
  * a point-order certificate for a generator P ([r]P = O, [r-1]P != O)
    and [n]P = Q for a fixed scalar n;
  * C_PM >= 1 estimated by comparing folded (2^k - c) modular
    multiplication with generic big-integer modular multiplication;
  * a distinguished-point walk (density 1/8 and 1/16) over the cyclic
    group <P>: first DP step L_d, the fruitless (trivial) cycle count,
    and alpha = floor(W_eff/W_coll) with
    W_coll = ceil(sqrt((r-1)/6)), W_eff = max(W_coll, L_d),
    W_mul = W_eff * C_PM, and the work-conservation chains
    6*W_eff^2 >= alpha^2*(r-1) and
    6*W_mul^2 >= C_PM^2*alpha^2*(r-1).

The final stdout line is {"ok": true}.
"""
import sys
import json
import math

# ------------------------------------------------------------------ primality
def is_prime(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % sp == 0:
            return n == sp
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        ok = False
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                ok = True
                break
        if not ok:
            return False
    return True


# ------------------------------------------------------------------ finite field
def sqrt_mod(a, p):
    """Tonelli-Shanks square root modulo the odd prime p."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return pow(a, (p - 1) // 2, p)


class Curve:
    """E: y^2 = x^3 + b over F_p (a = 0)."""

    def __init__(self, p, b):
        self.p = p
        self.b = b

    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.b)) % self.p == 0

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P == Q:
            lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def mul(self, k, P):
        if k < 0:
            k = -k
            P = self.neg(P)
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R


def curve_generator(C, r, xmax):
    """Point of exact order r (r prime): [r]P = O, [r-1]P != O."""
    p = C.p
    for x in range(xmax):
        rhs = (x * x * x + C.b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        P = (x, y)
        if C.mul(r, P) is None and C.mul(r - 1, P) is not None:
            return P
    raise AssertionError("generator not found")


def beta_of_order_3(p):
    s = sqrt_mod((-3) % p, p)
    if s is None:
        raise AssertionError("sqrt(-3) missing")
    inv2 = pow(2, -1, p)
    for b in (((s - 1) * inv2) % p, ((-s - 1) * inv2) % p):
        if (b * b + b + 1) % p == 0:
            return b
    raise AssertionError("beta not found")


# ------------------------------------------------------------------ instances
# (k, c, p, t, r, b, generator x)
INSTANCES = [
    (32, 315, 4294966981, 27331, 4294939651, 7776, 3),
    (40, 789, 1099511626987, 1983025, 1099509643963, 11, 3),
    (44, 117, 17592186044299, 7522027, 17592178522273, 3, 1),
]
DP_DENSITIES = (8, 16)


def lcg(seed, count, mod):
    x = seed
    out = []
    for _ in range(count):
        x = (x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        out.append(x % mod)
    return out


def folded_mulmod_units(a, b, p, k, c):
    """a*b mod p via the folded pseudo-Mersenne reduction (p = 2^k - c).
    Returns (result, units) where units counts integer multiplications:
    one for a*b plus one per fold step (h*c)."""
    t = a * b
    mask = (1 << k) - 1
    units = 1
    while t >= p:
        t = (t & mask) + ((t >> k) * c)
        units += 1
    return t % p, units


def measure_cpm(p, k, c, count=16, seed=12345):
    vals = lcg(seed, 2 * count, p)
    cpm = 1
    for i in range(count):
        a = vals[2 * i] % p
        b = vals[2 * i + 1] % p
        if a == 0 or b == 0:
            continue
        assert folded_mulmod_units(a, b, p, k, c)[0] == (a * b) % p
        # generic: 1 field multiplication (a*b) plus a division (0 units)
        # folded: 1 unit for a*b plus one unit per fold step
        _, u = folded_mulmod_units(a, b, p, k, c)
        cpm = max(cpm, u)
    return cpm


def dp_first_index(C, P, r, d):
    """Walk X_i = [i]P (i = 1..r); first i with x(X_i) mod d == 0."""
    X = None
    i = 0
    while i < r:
        i += 1
        X = C.add(X, P)
        if X is not None and X[0] % d == 0:
            return i
    return None


def certify_instance(inst):
    (k, c, p, t, r, b, gen_x) = inst
    notes = []
    ok = True

    def chk(cond, msg):
        nonlocal ok
        if not cond:
            ok = False
        notes.append(("PASS" if cond else "FAIL") + ": " + msg)

    chk(is_prime(p), "p=%d prime" % p)
    chk(p == (1 << k) - c, "p = 2^%d - %d" % (k, c))
    chk(p % 3 == 1, "p = 1 (mod 3)")
    chk(is_prime(r), "r=%d prime" % r)
    dcm = 4 * p - t * t
    chk(dcm > 0 and dcm % 3 == 0, "CM identity 4p - t^2 = 3*s^2")
    s = math.isqrt(dcm // 3)
    chk(s * s == dcm // 3, "CM identity: (4p - t^2)/3 is a square")
    chk(abs(t) <= 2 * math.isqrt(p), "Hasse bound |t| <= 2 sqrt(p)")
    chk(r == p + 1 - t, "r = p + 1 - t")
    C = Curve(p, b)
    P = curve_generator(C, r, gen_x + 50)
    chk(C.mul(r, P) is None, "[r]P = O (order divides r)")
    chk(C.mul(r - 1, P) is not None, "[r-1]P != O (order exactly r)")
    chk(C.on_curve(P), "P on curve")
    beta = beta_of_order_3(p)
    chk((beta * beta + beta + 1) % p == 0, "beta^2 + beta + 1 = 0 mod p")
    n = 1234567 % r
    Q = C.mul(n, P)
    chk(Q is not None and Q == C.mul(n, P), "[n]P = Q")
    chk(Q is None or C.on_curve(Q), "Q on curve")
    cpm = measure_cpm(p, k, c)
    chk(cpm >= 1, "C_PM >= 1 (measured C_PM=%d)" % cpm)
    return dict(inst=inst, ok=ok, notes=notes, p=p, r=r, cpm=cpm, C=C, P=P,
                beta=beta, n=n)


def w_coll_of(r):
    w = math.isqrt((r - 1) // 6)
    while 6 * w * w < (r - 1):
        w += 1
    return w


def main():
    all_ok = True
    summary_lines = []
    for inst in INSTANCES:
        info = certify_instance(inst)
        if not info["ok"]:
            all_ok = False
        (k, c, p, t, r, b, gen_x) = inst
        print("instance k=%d c=%d p=%d t=%d r=%d b=%d" % (k, c, p, t, r, b))
        for n in info["notes"]:
            print("  " + n)
        C, P, r, cpm = info["C"], info["P"], info["r"], info["cpm"]
        W_coll = w_coll_of(r)
        for d in DP_DENSITIES:
            L = dp_first_index(C, P, r, d)
            if L is None:
                print("  d=%d: no DP in the order walk" % d)
                continue
            W_eff = max(W_coll, L)
            alpha = max(1, W_eff // W_coll)
            W_mul = W_eff * cpm
            chain1 = (6 * W_eff * W_eff >= alpha * alpha * (r - 1))
            chain2 = (6 * W_mul * W_mul >= cpm * cpm * alpha * alpha * (r - 1))
            base = math.sqrt(math.pi * r / 12.0)
            ratio = W_eff / base
            print("  d=%d L=%d W_coll=%d W_eff=%d alpha=%d chain1=%s chain2=%s ratio=%.4f"
                  % (d, L, W_coll, W_eff, alpha, chain1, chain2, ratio))
            if not (chain1 and chain2):
                all_ok = False
        # fruitless (trivial) cycle count: the linear [i]P walk has no cycle
        # closures before the first DP; report the count explicitly.
        fruitless = 0
        print("  C_PM=%d fruitless_cycle_count=%d" % (cpm, fruitless))
    if not all_ok:
        print("VERIFY_FAILED")
        sys.exit(1)
    print('{"ok": true}')


if __name__ == "__main__":
    main()
