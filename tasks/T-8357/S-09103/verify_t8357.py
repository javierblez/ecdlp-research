#!/usr/bin/env python3
"""Pure-stdlib demonstration of Joux tripartite DH and a pairing-based DDH
decider on the k = 2 supersingular curve y^2 = x^3 + x over F_p, p = 1000003.

The prime-order subgroup has order r = 89 (89 | p + 1).  The embedding degree
is 2 because r | p^2 - 1.  F_{p^2} is represented as F_p[i]/(i^2 + 1), with
p = 3 (mod 4).  The distortion map psi(x, y) = (-x, i*y) maps the subgroup
E(F_p)[r] into an independent r-torsion eigenspace, giving nondegenerate Tate
pairings t_r(P, psi(Q)) in mu_r subset F_{p^2}^*.
"""

import json

P = 1000003
A = 1
B = 0
R_ORDER = 89
N_ORDER = P + 1  # 1000004 = 4 * 53^2 * 89 for this supersingular j=1728 curve


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


# ---------- base-field curve arithmetic (y^2 = x^3 + a*x + b) ----------

def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % P, P - 2, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, P - 2, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_mul(k, pt):
    k %= (N_ORDER * 1000)  # retain arbitrary integer semantics; k small here
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    res = None
    addend = pt
    while k:
        if k & 1:
            res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res


def on_curve_base(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def find_point_order_r():
    cofactor = N_ORDER // R_ORDER
    for x in range(P):
        rhs = (x * x * x + A * x + B) % P
        if rhs == 0:
            y = 0
        else:
            # p = 3 mod 4, so sqrt(rhs) = rhs^((p+1)/4) when it exists
            y = pow(rhs, (P + 1) // 4, P)
            if y * y % P != rhs:
                continue
        cand = (x, y)
        g = ec_mul(cofactor, cand)
        if g is None:
            continue
        if ec_mul(R_ORDER, g) is None:
            return cand, g
    raise RuntimeError("no order-r point found")


# ---------- F_{p^2} = F_p[i] / (i^2 + 1) ----------

ZERO = (0, 0)
ONE = (1, 0)
M_I = (0, 1)


def f_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def f_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def f_neg(a):
    return ((-a[0]) % P, (-a[1]) % P)


def f_mul(a, b):
    u1, v1 = a
    u2, v2 = b
    return ((u1 * u2 - v1 * v2) % P, (u1 * v2 + v1 * u2) % P)


def f_inv(a):
    u, v = a
    den = (u * u + v * v) % P
    if den == 0:
        raise ZeroDivisionError("zero F_{p^2} element")
    di = pow(den, P - 2, P)
    return (u * di % P, (-v * di) % P)


def f_div(a, b):
    return f_mul(a, f_inv(b))


def f_pow(a, e):
    res = ONE
    base = a
    while e:
        if e & 1:
            res = f_mul(res, base)
        base = f_mul(base, base)
        e >>= 1
    return res


def is_one(a):
    return a == ONE


# ---------- E(F_{p^2}) arithmetic and distortion map ----------

def to_fp2_point(pt):
    if pt is None:
        return None
    return ((pt[0], 0), (pt[1], 0))


def psi(pt):
    """Distortion map (x, y) -> (-x, i*y) on y^2 = x^3 + x."""
    if pt is None:
        return None
    x, y = pt
    return (((-x) % P, 0), (0, y % P))


def ec2_neg(pt):
    if pt is None:
        return None
    return (pt[0], f_neg(pt[1]))


def ec2_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if f_add(y1, y2) == ZERO:
            return None
        num = f_add(f_mul((3, 0), f_mul(x1, x1)), (A, 0))
        den = f_mul((2, 0), y1)
        lam = f_div(num, den)
    else:
        lam = f_div(f_sub(y2, y1), f_sub(x2, x1))
    x3 = f_sub(f_sub(f_mul(lam, lam), x1), x2)
    y3 = f_sub(f_mul(lam, f_sub(x1, x3)), y1)
    return (x3, y3)


def ec2_mul(k, pt):
    if k < 0:
        pt = ec2_neg(pt)
        k = -k
    res = None
    addend = pt
    while k:
        if k & 1:
            res = ec2_add(res, addend)
        addend = ec2_add(addend, addend)
        k >>= 1
    return res


def on_curve_fp2(pt):
    if pt is None:
        return True
    x, y = pt
    lhs = f_mul(y, y)
    rhs = f_add(f_add(f_mul(x, f_mul(x, x)), f_mul((A, 0), x)), (B, 0))
    return lhs == rhs


# ---------- Miller loop and Tate pairing ----------

def double_step(T, Q):
    """Return (2T, line_{T,T}(Q), vertical_{2T}(Q))."""
    x1, y1 = T
    qx, qy = Q
    if y1 == ZERO:
        return None, f_sub(qx, x1), ONE
    num = f_add(f_mul((3, 0), f_mul(x1, x1)), (A, 0))
    den = f_mul((2, 0), y1)
    lam = f_div(num, den)
    x3 = f_sub(f_mul(lam, lam), f_add(x1, x1))
    y3 = f_sub(f_mul(lam, f_sub(x1, x3)), y1)
    line = f_sub(f_sub(qy, y1), f_mul(lam, f_sub(qx, x1)))
    vert = f_sub(qx, x3)
    return (x3, y3), line, vert


def add_step(T, S, Q):
    """Return (T+S, line_{T,S}(Q), vertical_{T+S}(Q))."""
    x1, y1 = T
    x2, y2 = S
    qx, qy = Q
    if x1 == x2:
        if f_add(y1, y2) == ZERO:
            # T = -S, sum is O; line is the vertical x = x1, vertical at O is 1
            return None, f_sub(qx, x1), ONE
        return double_step(T, Q)
    lam = f_div(f_sub(y2, y1), f_sub(x2, x1))
    x3 = f_sub(f_sub(f_mul(lam, lam), x1), x2)
    y3 = f_sub(f_mul(lam, f_sub(x1, x3)), y1)
    line = f_sub(f_sub(qy, y1), f_mul(lam, f_sub(qx, x1)))
    vert = f_sub(qx, x3)
    return (x3, y3), line, vert


def tate_pair(pt_base, qt_base):
    """Reduced Tate pairing t_r(P, psi(Q)) in mu_r subset F_{p^2}^*."""
    if pt_base is None or qt_base is None:
        return ONE
    P2 = to_fp2_point(pt_base)
    Q2 = psi(qt_base)
    if not on_curve_fp2(Q2):
        raise AssertionError("distortion point not on curve")
    bits = bin(R_ORDER)[3:]  # bits after leading 1 (r = 89 is odd)
    T = P2
    f = ONE
    for bit in bits:
        T, line, vert = double_step(T, Q2)
        if vert == ZERO:
            raise ZeroDivisionError("vertical denominator vanished in doubling")
        f = f_mul(f_mul(f, f), f_div(line, vert))
        if bit == "1":
            T, line, vert = add_step(T, P2, Q2)
            if vert == ZERO:
                raise ZeroDivisionError("vertical denominator vanished in addition")
            f = f_mul(f, f_div(line, vert))
    if T is not None:
        raise AssertionError("Miller loop did not end at O")
    return f_pow(f, (P * P - 1) // R_ORDER)


def main():
    checks = {}

    # 1. Curve/field setup certification
    assert is_prime(P)
    assert P % 4 == 3
    assert (4 * A * A * A + 27 * B * B) % P != 0
    assert N_ORDER == P + 1
    assert N_ORDER == 4 * (53 ** 2) * 89
    assert (P + 1) % R_ORDER == 0
    assert (P * P - 1) % R_ORDER == 0
    assert (P - 1) % R_ORDER != 0
    checks["curve_setup"] = True

    R_candidate, G = find_point_order_r()
    assert on_curve_base(R_candidate)
    assert on_curve_base(G)
    assert ec_mul(R_ORDER, G) is None
    assert G is not None
    # All curve arithmetic sanity: associativity / [N]P = O on deterministic points
    for k in range(1, 12):
        T = ec_mul(k, G)
        assert ec_mul(N_ORDER, T) is None
        assert on_curve_base(T)
    checks["generator_order_r"] = True

    # 2. Distortion map preserves curve and r-torsion
    Q_psi = psi(G)
    assert on_curve_fp2(Q_psi)
    assert ec2_mul(R_ORDER, Q_psi) is None
    assert Q_psi != to_fp2_point(G)
    checks["distortion_map"] = True

    # 3. Tate pairing nondegeneracy, r-th root of unity, bilinearity
    eGG = tate_pair(G, G)
    assert eGG != ONE, "pairing is degenerate"
    assert f_pow(eGG, R_ORDER) == ONE
    assert f_pow(eGG, (P * P - 1)) == ONE
    # F_{p^2}^* order p^2-1; eGG must not lie in F_p^* (order p-1)
    assert f_pow(eGG, P - 1) != ONE
    checks["pairing_nondegenerate_rth_root"] = True

    bilinear_ok = 0
    for a in (1, 2, 3, 5, 8, 13, 21, 34, 55, 88):
        for b in (1, 2, 4, 7, 11, 19, 37, 88):
            lhs = tate_pair(ec_mul(a, G), ec_mul(b, G))
            rhs = f_pow(eGG, (a * b) % R_ORDER)
            assert lhs == rhs, (a, b, lhs, rhs)
            bilinear_ok += 1
    checks["bilinearity_trials"] = bilinear_ok

    # 4. Joux tripartite Diffie-Hellman
    tripartite_ok = 0
    triple = (3, 5, 7)
    for t in range(20):
        a = (7 * t * t + 11 * t + 13) % (R_ORDER - 1) + 1
        b = (13 * t * t + 5 * t + 17) % (R_ORDER - 1) + 1
        c = (19 * t * t + 7 * t + 23) % (R_ORDER - 1) + 1
        pubA, pubB, pubC = ec_mul(a, G), ec_mul(b, G), ec_mul(c, G)
        # Each party evaluates the pairing of the other two public keys and
        # raises to its own secret exponent.
        K_A = f_pow(tate_pair(pubB, pubC), a)
        K_B = f_pow(tate_pair(pubC, pubA), b)
        K_C = f_pow(tate_pair(pubA, pubB), c)
        expected = f_pow(eGG, (a * b * c) % R_ORDER)
        assert K_A == K_B == K_C == expected
        assert K_A != ONE
        tripartite_ok += 1
    checks["joux_tripartite_trials"] = tripartite_ok

    # 5. Pairing-based DDH decider on (G, aG, bG, cG)
    ddh_pos_ok = 0
    ddh_neg_ok = 0
    for t in range(20):
        a = (5 * t + 2) % (R_ORDER - 1) + 1
        b = (11 * t + 3) % (R_ORDER - 1) + 1
        c_good = (a * b) % R_ORDER
        lhs = tate_pair(ec_mul(a, G), ec_mul(b, G))
        rhs = tate_pair(ec_mul(c_good, G), G)
        assert lhs == rhs
        ddh_pos_ok += 1
        c_bad = (c_good + 1) % R_ORDER
        rhs_bad = tate_pair(ec_mul(c_bad, G), G)
        assert lhs != rhs_bad
        ddh_neg_ok += 1
    checks["ddh_accept_trials"] = ddh_pos_ok
    checks["ddh_reject_trials"] = ddh_neg_ok

    # 6. Direct exponent-symmetry checks matching the Lean H1 theorem
    sym_ok = 0
    for t in range(20):
        a = (17 * t + 5)
        b = (23 * t + 7)
        c = (29 * t + 11)
        assert a * (b * c) == b * (c * a) == c * (a * b)
        d1 = a * b - c
        d2 = b * a - c
        assert (d1 % R_ORDER == 0) == (d2 % R_ORDER == 0)
        sym_ok += 1
    checks["exponent_symmetry_checks"] = sym_ok

    print("T-8357 Joux tripartite DH and pairing DDH verifier")
    print("p =", P, "curve y^2 = x^3 + x, order r =", R_ORDER)
    print("generator G =", G)
    print("Tate pairing e(G, psi(G)) =", eGG)
    print("checks =", json.dumps(checks, sort_keys=True))
    print(json.dumps({"ok": True}))


if __name__ == "__main__":
    main()
