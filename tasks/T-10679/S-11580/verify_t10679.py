#!/usr/bin/env python3
"""
T-10679: Third-order additive energy and L1-Fourier Wiener norm pseudorandomness
of low-x subsets on prime-order E(F_p), p in {503, 607, 709, 809, 907, 1009}.

Pure-stdlib certification of curves, base points and low-x subsets.
- Exact threefold cyclic convolution via Kronecker-substituted big integers.
- Full DFT spectrum computed in pure Python from a precomputed root-of-unity
  table, using conjugate symmetry for real indicators.

Deterministic, self-contained, prints a single JSON object.
"""
import json
import math
import random
import sys
import time

CURVE_PRIMES = [503, 607, 709, 809, 907, 1009]
CONTROLS = 40
SEED_BASE = 20260000


# ---------- elliptic curve arithmetic over F_p (a = 1) ----------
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, b):
    """Exact #E(F_p) for y^2 = x^3 + x + b."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


def sqrt_mod(a, p):
    """Tonelli-Shanks square root mod odd prime p, a a nonzero QR."""
    a %= p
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
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b_ = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b_ * b_) % p
        t = (t * c) % p
        r = (r * b_) % p
    return r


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
        lam = ((3 * x1 * x1 + 1) * pow(2 * y1 % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def cert_curve(p):
    """Minimal b >= 1 with nonsingular curve, odd prime order r != p."""
    for b in range(1, p):
        if (4 + 27 * b * b) % p == 0:
            continue
        r = count_points(p, b)
        if r % 2 == 1 and r != p and is_prime(r):
            return b, r
    raise RuntimeError("no curve found for p=%d" % p)


def base_point(p, b):
    """Minimal x >= 0 with a point (x, y), 0 < y < p/2."""
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = sqrt_mod(rhs, p)
        y = min(y, p - y)
        if 0 < y < p / 2:
            return (x, y)
    raise RuntimeError("no base point")


# ---------- exact threefold cyclic convolution ----------
def cyclic_conv3_exact(f):
    """Exact r_3(s) = #{(a,b,c) in support^3 : a+b+c = s mod n}."""
    n = len(f)
    m = sum(f)
    if m == 0:
        return [0] * n
    # Each ordinary convolution coefficient <= m^3.  Choose base B = 2^W
    # strictly larger than m^3 so no carries occur across slots.
    W = (m ** 3).bit_length() + 1
    X = 0
    for i, v in enumerate(f):
        if v:
            X |= 1 << (i * W)
    Y = X * X * X
    mask = (1 << W) - 1
    r3 = [0] * n
    # coefficients degrees 0 .. 3(n-1)
    for d in range(3 * (n - 1) + 1):
        c = (Y >> (d * W)) & mask
        if c:
            r3[d % n] += c
    return r3


def make_roots(n):
    ang = 2.0 * math.pi / n
    return [complex(math.cos(ang * j), math.sin(ang * j)) for j in range(n)]


def spectrum_stats(f, roots=None):
    """DFT sixth moment and Wiener norm in pure Python.

    Uses |hat f(t)| = |hat f(n-t)| for real f.  For t=0, |hat f(0)| = m.
    """
    n = len(f)
    supp = [i for i, v in enumerate(f) if v]
    m = len(supp)
    if roots is None:
        roots = make_roots(n)
    sum6 = float(m ** 6)
    sum1 = float(m)
    half = (n - 1) // 2
    for t in range(1, half + 1):
        re = 0.0
        im = 0.0
        for a in supp:
            z = roots[(a * t) % n]
            re += z.real
            im += z.imag
        mag = math.hypot(re, im)
        sum6 += 2.0 * (mag ** 6)
        sum1 += 2.0 * mag
    return sum6 / n, sum1 / n, None


def analyze_subset(f, roots=None):
    n = len(f)
    m = sum(f)
    r3 = cyclic_conv3_exact(f)
    E3 = sum(v * v for v in r3)
    sum3 = sum(1 for v in r3 if v > 0)
    sixth, wiener, _ = spectrum_stats(f, roots)
    parseval_abs_err = abs(E3 - sixth)
    parseval_rel_err = parseval_abs_err / E3 if E3 else 0.0
    parseval_ok = parseval_abs_err <= 1e-5 * E3
    cauchy_lhs = sum3 * E3
    cauchy_rhs = m ** 6
    cauchy_ok = cauchy_lhs >= cauchy_rhs
    return {
        "m": m,
        "E3": E3,
        "sumset3": sum3,
        "sixth_moment": sixth,
        "parseval_abs_err": parseval_abs_err,
        "parseval_rel_err": parseval_rel_err,
        "parseval_ok": parseval_ok,
        "cauchy_lhs": cauchy_lhs,
        "cauchy_rhs": cauchy_rhs,
        "cauchy_ok": cauchy_ok,
        "wiener": wiener,
    }


def mean_std(xs):
    n = len(xs)
    mu = sum(xs) / n
    var0 = sum((x - mu) ** 2 for x in xs) / n
    var1 = sum((x - mu) ** 2 for x in xs) / (n - 1)
    return mu, math.sqrt(var0), math.sqrt(var1)


def main():
    t0 = time.time()
    curves = []
    parseval_violations = 0
    cauchy_violations = 0
    total_subset_checks = 0
    max_parseval_rel_err = 0.0
    min_cauchy_margin = None
    min_cauchy_ratio = None
    zE_list = []
    zW_list = []
    zE1_list = []
    zW1_list = []
    for p in CURVE_PRIMES:
        b, r = cert_curve(p)
        P = base_point(p, b)
        B = math.isqrt(4 * p)  # floor(2 sqrt(p))
        # enumerate kP for k=1..r-1
        xvals = []
        Q = P
        order_ok = True
        for k in range(1, r):
            if Q is None:
                order_ok = False
                xvals.append(None)
                continue
            xvals.append(Q[0])
            Q = ec_add(Q, P, p)
        if Q is not None:
            order_ok = False
        A = sorted(k for k in range(1, r) if xvals[k - 1] is not None and xvals[k - 1] < B)
        fA = [0] * r
        for k in A:
            fA[k] = 1
        m = len(A)
        rng = random.Random(SEED_BASE + p)
        controls = []
        for _ in range(CONTROLS):
            S = rng.sample(range(r), m)
            fS = [0] * r
            for k in S:
                fS[k] = 1
            controls.append(fS)
        roots = make_roots(r)
        a_stats = analyze_subset(fA, roots)
        c_stats = [analyze_subset(fS, roots) for fS in controls]
        total_subset_checks += 1 + CONTROLS
        for st in [a_stats] + c_stats:
            if not st["parseval_ok"]:
                parseval_violations += 1
            if not st["cauchy_ok"]:
                cauchy_violations += 1
            if st["parseval_rel_err"] > max_parseval_rel_err:
                max_parseval_rel_err = st["parseval_rel_err"]
            margin = st["cauchy_lhs"] - st["cauchy_rhs"]
            ratio = st["cauchy_lhs"] / st["cauchy_rhs"]
            if min_cauchy_margin is None or margin < min_cauchy_margin:
                min_cauchy_margin = margin
            if min_cauchy_ratio is None or ratio < min_cauchy_ratio:
                min_cauchy_ratio = ratio
        cE = [s["E3"] for s in c_stats]
        cW = [s["wiener"] for s in c_stats]
        muE, sdE0, sdE1 = mean_std(cE)
        muW, sdW0, sdW1 = mean_std(cW)
        zE = (a_stats["E3"] - muE) / sdE0
        zW = (a_stats["wiener"] - muW) / sdW0
        zE1 = (a_stats["E3"] - muE) / sdE1
        zW1 = (a_stats["wiener"] - muW) / sdW1
        zE_list.append(zE)
        zW_list.append(zW)
        zE1_list.append(zE1)
        zW1_list.append(zW1)
        curves.append({
            "p": p,
            "b": b,
            "r": r,
            "r_prime": is_prime(r),
            "r_ne_p": r != p,
            "order_rP_is_O": order_ok,
            "P": [P[0], P[1]],
            "B": B,
            "A_size": m,
            "A_first": A[:10],
            "E3_A": a_stats["E3"],
            "W_A": a_stats["wiener"],
            "sumset3_A": a_stats["sumset3"],
            "parseval_rel_err_A": a_stats["parseval_rel_err"],
            "cauchy_slack_A": a_stats["cauchy_lhs"] - a_stats["cauchy_rhs"],
            "ctrl_E3_mean": muE,
            "ctrl_E3_std_ddof0": sdE0,
            "ctrl_E3_std_ddof1": sdE1,
            "ctrl_E3_min": min(cE),
            "ctrl_E3_max": max(cE),
            "ctrl_W_mean": muW,
            "ctrl_W_std_ddof0": sdW0,
            "ctrl_W_std_ddof1": sdW1,
            "ctrl_W_min": min(cW),
            "ctrl_W_max": max(cW),
            "z_E3_ddof0": zE,
            "z_W_ddof0": zW,
            "z_E3_ddof1": zE1,
            "z_W_ddof1": zW1,
            "ctrl_E3_values": cE,
            "ctrl_W_values": cW,
        })
    sqrt6 = math.sqrt(6)
    ZE = sum(zE_list) / sqrt6
    ZW = sum(zW_list) / sqrt6
    ZE1 = sum(zE1_list) / sqrt6
    ZW1 = sum(zW1_list) / sqrt6
    max_abs_zE = max(abs(z) for z in zE_list)
    max_abs_zW = max(abs(z) for z in zW_list)
    max_abs_zE1 = max(abs(z) for z in zE1_list)
    max_abs_zW1 = max(abs(z) for z in zW1_list)
    supports = (
        parseval_violations == 0
        and cauchy_violations == 0
        and max_abs_zE <= 3.0
        and max_abs_zW <= 3.0
        and abs(ZE) <= 2.5
        and abs(ZW) <= 2.5
    )
    # check alternate ddof=1 verdict too
    supports1 = (
        parseval_violations == 0
        and cauchy_violations == 0
        and max_abs_zE1 <= 3.0
        and max_abs_zW1 <= 3.0
        and abs(ZE1) <= 2.5
        and abs(ZW1) <= 2.5
    )
    result = {
        "task": "T-10679",
        "seed_base": SEED_BASE,
        "controls": CONTROLS,
        "total_subset_checks": total_subset_checks,
        "parseval_violations": parseval_violations,
        "cauchy_violations": cauchy_violations,
        "max_parseval_rel_err": max_parseval_rel_err,
        "min_cauchy_margin": min_cauchy_margin,
        "min_cauchy_ratio": min_cauchy_ratio,
        "pooled_Z_E3": ZE,
        "pooled_Z_W": ZW,
        "pooled_Z_E3_ddof1": ZE1,
        "pooled_Z_W_ddof1": ZW1,
        "max_abs_z_E3": max_abs_zE,
        "max_abs_z_W": max_abs_zW,
        "max_abs_z_E3_ddof1": max_abs_zE1,
        "max_abs_z_W_ddof1": max_abs_zW1,
        "verdict_supports_ddof0": supports,
        "verdict_supports_ddof1": supports1,
        "all_curves_certified": all(
            c["r_prime"] and c["r_ne_p"] and c["order_rP_is_O"] for c in curves
        ),
        "curves": curves,
        "elapsed_sec": time.time() - t0,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
