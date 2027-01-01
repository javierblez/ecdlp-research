"""Verification script for task T-10777.

Certifies the six given prime-order curves, builds the negation-free
upper-half low-x factor bases A+_p, maps them to subsets U_i of Z_r,
computes the exact 3-term arithmetic progression counts T_3(U) and
additive energies E_2(U), cross-checks every one of the 6 sets and the
300 matched negation-free random controls against the discrete Fourier
identities, and tests the hypothesis thresholds.

All diagnostics go to stderr; stdout is exactly one JSON line:
{"ok": true}
"""

import math
import random
import sys

CURVES = [(509, 1, 17, 503), (613, 1, 9, 577), (733, 1, 7, 701),
          (857, 1, 6, 809), (977, 2, 5, 929), (1093, 1, 6, 1123)]
K_CTRL = 50
SEED = 20260101


def fail(msg):
    raise RuntimeError("verification failed: " + msg)


def check(cond, msg):
    if not cond:
        fail(msg)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def sqrt_mod_p(rhs, p):
    rhs %= p
    if rhs == 0:
        return 0
    if pow(rhs, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(rhs, (p + 1) // 4, p)
        return r if r * r % p == rhs else None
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
    t = pow(rhs, q, p)
    r = pow(rhs, (q + 1) // 2, p)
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
    return r if r * r % p == rhs else None


O = None


def ec_add(P, Q, a, b, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, b, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, a, b, p)
        P = ec_add(P, P, a, b, p)
        k >>= 1
    return R


def ec_points(p, a, b):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        else:
            y = sqrt_mod_p(rhs, p)
            if y is not None:
                pts.append((x, y))
                pts.append((x, (p - y) % p))
    return pts


def certify_curve(p, a, b, r):
    check(is_prime(p), "p not prime for %d" % p)
    check(is_prime(r), "r not prime for %d" % r)
    check((4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0, "singular curve")
    pts = ec_points(p, a, b)
    check(len(pts) + 1 == r, "point count mismatch for p=%d" % p)
    return pts


def build_dlog(p, a, b, r, pts):
    G = pts[0]
    check(ec_mul(r, G, a, b, p) is None, "r*G is not O")
    for k in range(1, r):
        check(ec_mul(k, G, a, b, p) is not None, "G has small order")
    table = {}
    cur = None
    for k in range(r):
        check(cur not in table, "dlog not injective")
        table[cur] = k
        cur = ec_add(cur, G, a, b, p)
    check(len(table) == r, "dlog table incomplete")
    for P, k in table.items():
        check(ec_mul(k, G, a, b, p) == P, "dlog roundtrip failed")
    return table


def upper_half_low_x_set(p, a, b):
    out = []
    xmax = p // 4
    for x in range(xmax + 1):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y0 = sqrt_mod_p(rhs, p)
        if y0 is None:
            continue
        for y in (y0, (p - y0) % p):
            if 1 <= y <= (p - 1) // 2:
                out.append((x, y))
    return out


def T3_E2_direct(U, r):
    c = {}
    for u1 in U:
        for u2 in U:
            s = (u1 + u2) % r
            c[s] = c.get(s, 0) + 1
    T3 = 0
    for v in U:
        T3 += c.get((2 * v) % r, 0)
    E2 = 0
    for v in c.values():
        E2 += v * v
    return T3, E2


def dft_hat(U, r):
    import cmath
    hat = [0j] * r
    for u in U:
        w = cmath.exp(-2j * math.pi * u / r)
        pw = 1 + 0j
        for xi in range(r):
            hat[xi] += pw
            pw = pw * w
    return hat


def fourier_T3_E2(U, r):
    h = dft_hat(U, r)
    T3 = 0j
    E2 = 0j
    for xi in range(r):
        T3 += h[xi] * h[xi] * h[(-2 * xi) % r]
        E2 += abs(h[xi]) ** 4
    return T3.real / r, E2.real / r


def gen_control(r, m, rng):
    pairs = [(t, r - t) for t in range(1, (r - 1) // 2 + 1)]
    chosen = rng.sample(pairs, m)
    S = set()
    for (t, u) in chosen:
        if rng.random() < 0.5:
            S.add(t)
        else:
            S.add(u)
    return sorted(S)


def mean_std(vals):
    n = len(vals)
    mu = sum(vals) / n
    var = sum((v - mu) ** 2 for v in vals) / (n - 1)
    return mu, var ** 0.5


def verify_set(S, r, label, max_err):
    # S is a list of elements of Z_r \ {0}, negation-free, of the same size
    check(len(S) > 0, label + ": empty")
    Sset = set(S)
    check(len(Sset) == len(S), label + ": duplicates")
    check(all(1 <= x < r for x in S), label + ": element out of range")
    for x in S:
        check(((r - x) % r) not in Sset, label + ": negation pair present")
    T3, E2 = T3_E2_direct(S, r)
    fT3, fE2 = fourier_T3_E2(S, r)
    e1 = abs(T3 - fT3)
    e2 = abs(E2 - fE2)
    max_err[0] = max(max_err[0], e1, e2)
    check(e1 < 1e-7, label + ": T3 fourier error %g" % e1)
    check(e2 < 1e-7, label + ": E2 fourier error %g" % e2)
    return T3, E2


def main():
    rng = random.Random(SEED)
    max_err = [0.0]
    per_curve = []
    zT3_list = []
    zE2_list = []
    for (p, a, b, r) in CURVES:
        pts = certify_curve(p, a, b, r)
        dlog = build_dlog(p, a, b, r, pts)
        Aplus = upper_half_low_x_set(p, a, b)
        allpts = set(pts)
        Aplus_set = set(Aplus)
        for P in Aplus:
            check(P in allpts, "A+ point not on curve")
            x, y = P
            check(0 <= x <= p // 4, "x out of range")
            check(1 <= y <= (p - 1) // 2, "y out of range")
            neg = (x, (p - y) % p)
            check(neg not in Aplus_set, "A+ not negation-free")
        for P in allpts:
            if P is None:
                continue
            x, y = P
            if 0 <= x <= p // 4 and 1 <= y <= (p - 1) // 2:
                check(P in Aplus_set, "missing A+ point %s" % (P,))
        U = sorted(dlog[P] for P in Aplus)
        Uset = set(U)
        check(len(U) == len(Uset), "U has duplicates")
        check(0 not in Uset, "0 in U")
        for u in U:
            check(((r - u) % r) not in Uset, "U not negation-free")
        T3, E2 = verify_set(U, r, "U(p=%d)" % p, max_err)
        T3_vals = [T3]
        E2_vals = [E2]
        for i in range(K_CTRL):
            S = gen_control(r, len(U), rng)
            check(len(S) == len(U), "control size mismatch")
            t3, e2 = verify_set(S, r, "ctrl(%d,%d)" % (p, i), max_err)
            T3_vals.append(t3)
            E2_vals.append(e2)
        muT3, sdT3 = mean_std(T3_vals[1:])
        muE2, sdE2 = mean_std(E2_vals[1:])
        zT3 = (T3_vals[0] - muT3) / sdT3
        zE2 = (E2_vals[0] - muE2) / sdE2
        check(abs(zT3) <= 3.0, "per-curve |z(T3)| threshold violated")
        check(abs(zE2) <= 3.0, "per-curve |z(E2)| threshold violated")
        per_curve.append((p, r, len(U), T3, E2, muT3, sdT3, zT3, muE2, sdE2, zE2))
        zT3_list.append(zT3)
        zE2_list.append(zE2)
        sys.stderr.write("p=%d r=%d m=%d T3=%d E2=%d muT3=%.4f sdT3=%.4f zT3=%.4f muE2=%.2f sdE2=%.2f zE2=%.4f\n"
                         % (p, r, len(U), T3, E2, muT3, sdT3, zT3, muE2, sdE2, zE2))
    n = len(per_curve)
    ZT3 = sum(zT3_list) / math.sqrt(n)
    ZE2 = sum(zE2_list) / math.sqrt(n)
    check(abs(ZT3) <= 2.5, "pooled |Z(T3)| threshold violated")
    check(abs(ZE2) <= 2.5, "pooled |Z(E2)| threshold violated")
    check(max(abs(v) for v in zT3_list) <= 3.0, "per-curve |z(T3)| threshold violated")
    check(max(abs(v) for v in zE2_list) <= 3.0, "per-curve |z(E2)| threshold violated")
    check(max_err[0] < 1e-7, "fourier identity error too large: %g" % max_err[0])
    sys.stderr.write("max fourier identity error: %g\n" % max_err[0])
    sys.stderr.write("Z_pool(T3)=%.4f Z_pool(E2)=%.4f\n" % (ZT3, ZE2))
    print('{"ok": true}')


main()
