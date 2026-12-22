#!/usr/bin/env python3
"""Pure-stdlib end-to-end MOV/Tate-pairing ECDLP recovery verifier.

For 15 supersingular curves E: y^2 = x^3 + x over F_p with p == 3 (mod 4)
and p + 1 = 4r (r a large prime), construct P of order r in E(F_p),
pick Q = [k]P, map (P, Q) through the Miller-loop Tate pairing with the
distortion map psi(x, y) = (-x, i*y) into F_{p^2}^*, solve the resulting
DLP by BSGS, and verify [k_rec]P == Q.
"""

import json
import math
import random


# ---------- F_{p^2} = F_p[i]/(i^2 + 1), p == 3 (mod 4) ----------

def fp2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def fp2_mul(x, y, p):
    a, b = x
    c, d = y
    return ((a * c - b * d) % p, (a * d + b * c) % p)


def fp2_inv(x, p):
    a, b = x
    den = (a * a + b * b) % p
    if den == 0:
        raise ZeroDivisionError("zero Fp2 element")
    invden = pow(den, p - 2, p)
    return ((a * invden) % p, (-b * invden) % p)


def fp2_pow(x, n, p):
    res = (1, 0)
    base = x
    while n > 0:
        if n & 1:
            res = fp2_mul(res, base, p)
        base = fp2_mul(base, base, p)
        n >>= 1
    return res


# ---------- Elliptic curve E: y^2 = x^3 + x over F_p ----------

def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 1) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    if n < 0:
        raise ValueError("negative scalar")
    res = None
    base = P
    while n > 0:
        if n & 1:
            res = ec_add(res, base, p)
        base = ec_add(base, base, p)
        n >>= 1
    return res


def is_on_curve(P, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + x)) % p == 0


# ---------- Miller line evaluation and Tate pairing over F_{p^2} ----------

def line_and_sum(A, B, Qx, Qy, p):
    """Return (C = A+B in E(F_p), g_{A,B}(Q) in F_{p^2})."""
    if A is None or B is None:
        raise ValueError("Miller loop hit point at infinity too early")
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0:
            # A = -B: vertical line l(Q) = x_Q - x_A, and v_O = 1.
            g = ((Qx[0] - x1) % p, Qx[1])
            return None, g
        lam = ((3 * x1 * x1 + 1) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    xC = (lam * lam - x1 - x2) % p
    yC = (lam * (x1 - xC) - y1) % p

    # l(Q) = y_Q - y_A - lam * (x_Q - x_A)
    la = (Qy[0] - y1 - lam * (Qx[0] - x1)) % p
    lb = (Qy[1] - lam * Qx[1]) % p
    lval = (la, lb)

    # v_{A+B}(Q) = x_Q - x_{A+B}
    vx = ((Qx[0] - xC) % p, Qx[1])
    if vx == (0, 0):
        raise ZeroDivisionError("Miller denominator vanished")
    g = fp2_mul(lval, fp2_inv(vx, p), p)
    return (xC, yC), g


def miller_f(n, P, Qx, Qy, p):
    """Evaluate Miller function f_{n,P} at Q over F_{p^2}."""
    if n <= 0:
        raise ValueError("n must be positive")
    bits = bin(n)[3:]  # drop leading '0b1'
    T = P
    f = (1, 0)
    for bit in bits:
        T, g = line_and_sum(T, T, Qx, Qy, p)
        f = fp2_mul(fp2_mul(f, f, p), g, p)
        if bit == "1":
            T, g = line_and_sum(T, P, Qx, Qy, p)
            f = fp2_mul(f, g, p)
    if T is not None:
        raise AssertionError("Miller loop did not end at infinity")
    return f


def tate_pairing(P, Q, r, p):
    """Reduced Tate pairing t_r(P, Q) for P in E(F_p)[r], Q in E(F_{p^2})."""
    (qx, qy) = Q
    if not isinstance(qx, tuple):
        qx = (qx % p, 0)
    if not isinstance(qy, tuple):
        qy = (qy % p, 0)
    f = miller_f(r, P, qx, qy, p)
    if (p * p - 1) % r != 0:
        raise AssertionError("r does not divide p^2 - 1")
    return fp2_pow(f, (p * p - 1) // r, p)


# ---------- Finite-field DLP in F_{p^2}^* ----------

def bsgs_fp2(g, h, r, p):
    m = math.isqrt(r) + 1
    table = {}
    cur = (1, 0)
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = fp2_mul(cur, g, p)
    step = fp2_inv(fp2_pow(g, m, p), p)
    gamma = h
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            k = (i * m + j) % r
            if fp2_pow(g, k, p) == h:
                return k
        gamma = fp2_mul(gamma, step, p)
    return None


# ---------- Deterministic curve / point generation ----------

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


def find_curves(count=15, start_r=200001):
    """Find count primes r with p = 4r - 1 prime (p == 3 mod 4)."""
    out = []
    r = start_r | 1
    while len(out) < count:
        if is_prime(r):
            p = 4 * r - 1
            if is_prime(p):
                out.append((r, p))
        r += 2
    return out


def find_order_r_point(r, p):
    """Find P in E(F_p) of exact prime order r (cofactor 4)."""
    for x in range(1, p):
        rhs = (x * x * x + x) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = pow(rhs, (p + 1) // 4, p)  # p == 3 (mod 4)
        if (y * y) % p != rhs:
            continue
        R = (x, y)
        P = ec_mul(4, R, p)
        if P is not None and ec_mul(r, P, p) is None:
            return P
    raise RuntimeError("failed to find order-r point")


def distort(P, p):
    """psi(x, y) = (-x, i*y) in E(F_{p^2})."""
    x, y = P
    return (((-x) % p, 0), (0, y % p))


def run(verbose=False):
    rng = random.Random(96103)
    rows = []
    curves = find_curves(15)
    for idx, (r, p) in enumerate(curves, 1):
        assert p % 4 == 3
        assert 4 * r == p + 1
        assert is_prime(r) and is_prime(p)

        P = find_order_r_point(r, p)
        assert is_on_curve(P, p)
        assert ec_mul(r, P, p) is None and P is not None

        k_true = rng.randrange(2, r - 1)
        Q = ec_mul(k_true, P, p)
        assert Q is not None and is_on_curve(Q, p)

        psiP = distort(P, p)
        # Verify psi(P) lies on E over F_{p^2}.
        (qx, qy) = psiP
        lhs = fp2_mul(qy, qy, p)
        rhs = fp2_add(fp2_mul(fp2_mul(qx, qx, p), qx, p), qx, p)
        assert lhs == rhs

        g = tate_pairing(P, psiP, r, p)
        h = tate_pairing(Q, psiP, r, p)
        assert g != (1, 0), "degenerate pairing"
        assert fp2_pow(g, r, p) == (1, 0), "pairing value not r-torsion"
        assert fp2_pow(g, k_true, p) == h, "bilinearity check failed"

        k_rec = bsgs_fp2(g, h, r, p)
        assert k_rec is not None
        assert k_rec == k_true, "DLP recovery mismatch"
        assert ec_mul(k_rec, P, p) == Q, "exact scalar multiplication check failed"

        row = {
            "index": idx,
            "p": p,
            "r": r,
            "k_true": k_true,
            "k_rec": k_rec,
            "pairing_g": list(g),
            "pairing_h": list(h),
            "exact_kP_eq_Q": True,
        }
        rows.append(row)
        if verbose:
            print(json.dumps(row, sort_keys=True), flush=True)

    if len(rows) != 15:
        raise AssertionError("did not recover 15 curves")
    if verbose:
        print(f"SUMMARY ok={len(rows)}/15", flush=True)
    return rows


if __name__ == "__main__":
    rows = run(verbose=False)
    assert len(rows) == 15
    print(json.dumps({"ok": True}, separators=(",", ":")))
