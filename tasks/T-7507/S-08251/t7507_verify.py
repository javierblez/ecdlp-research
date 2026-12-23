#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7507 (GLV 2D split vs G6-orbit Pollard-rho).

Test 10 deterministic ordinary j=0 prime-order curves at bit-lengths
20,22,24,26:
  (a) GLV Babai distribution of max(|k1|,|k2|)/sqrt(r) over 500 scalars
      per curve, and verification of 2(k1^2+k2^2) <= ||v1||^2+||v2||^2;
  (b) G6-orbit canonicalized distinguished-full-state Pollard-rho over
      20 ECDLP instances per bit-length, solving all instances, comparing
      mean steps to sqrt(pi*r/12), and fitting the log-log scaling slope.
"""
from __future__ import annotations

import json
import math
import random
import time

CURVES = [
    (20, 524983, 6, 526429, (4, 427337)),
    (20, 525127, 3, 526543, (1, 2)),
    (20, 525379, 28, 525157, (2, 6)),
    (22, 2097787, 2, 2099179, (2, 1588647)),
    (22, 2097883, 2, 2097517, (2, 158546)),
    (22, 2098363, 2, 2101249, (2, 19053)),
    (24, 8389519, 3, 8392207, (1, 2)),
    (24, 8389783, 5, 8395237, (2, 2128091)),
    (26, 33555259, 10, 33566779, (3, 30718869)),
    (26, 33555271, 3, 33566761, (1, 2)),
]


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def zconj(x):
    a, b = x
    return (a - b, -b)


def znorm(x):
    a, b = x
    return a * a - a * b + b * b


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zdivmod(alpha, beta):
    N = znorm(beta)
    prod = zmul(alpha, zconj(beta))
    u, v = prod
    m0, n0 = u // N, v // N
    best = None
    bq = (0, 0)
    for m in range(m0 - 2, m0 + 4):
        for n in range(n0 - 2, n0 + 4):
            nr = znorm((u - m * N, v - n * N))
            if best is None or nr < best:
                best = nr
                bq = (m, n)
    q = bq
    return q, zsub(alpha, zmul(q, beta))


def zgcd(alpha, beta):
    a, b = alpha, beta
    while b != (0, 0):
        q, rem = zdivmod(a, b)
        assert 4 * znorm(rem) <= 3 * znorm(b)
        a, b = b, rem
    return a


def round_div(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    q, rem = divmod(num, den)
    return q if 2 * rem <= den else q + 1


def gauss_reduce(v1, v2):
    def dot(x, y):
        return x[0] * y[0] + x[1] * y[1]

    def n2(x):
        return x[0] * x[0] + x[1] * x[1]

    while True:
        if n2(v2) < n2(v1):
            v1, v2 = v2, v1
        mu = round_div(dot(v1, v2), n2(v1))
        if mu == 0:
            break
        v2 = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])
    return v1, v2


def primitive_cube_root(p: int) -> int:
    g = 2
    while True:
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
        g += 1


def make_ec(p: int):
    def add(Pt, Qt):
        if Pt is None:
            return Qt
        if Qt is None:
            return Pt
        x1, y1 = Pt
        x2, y2 = Qt
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return x3, (lam * (x1 - x3) - y1) % p

    def mul(k: int, Pt):
        R = None
        Q = Pt
        while k:
            if k & 1:
                R = add(R, Q)
            Q = add(Q, Q)
            k >>= 1
        return R

    return add, mul


def glv_info(p: int, b: int, r: int, P):
    w3 = primitive_cube_root(p)
    add, mul = make_ec(p)
    lam = primitive_cube_root(r)
    phiP = ((w3 * P[0]) % p, P[1])
    if mul(lam, P) != phiP:
        lam2 = lam * lam % r
        assert mul(lam2, P) == phiP
        lam = lam2
    assert (lam * lam + lam + 1) % r == 0
    alpha = zgcd((r, 0), (lam, -1))
    assert znorm(alpha) == r
    u, v = alpha
    v1 = (u, v)
    v2 = (-v, u - v)
    assert v1[0] * v2[1] - v1[1] * v2[0] == r
    v1, v2 = gauss_reduce(v1, v2)
    if v1[0] * v2[1] - v1[1] * v2[0] == -r:
        v2 = (-v2[0], -v2[1])
    assert v1[0] * v2[1] - v1[1] * v2[0] == r
    return w3, lam, v1, v2, add, mul


def babai(k: int, v1, v2):
    a1, b1 = v1
    a2, b2 = v2
    det = a1 * b2 - b1 * a2
    c1 = round_div(k * b2, det)
    c2 = round_div(-k * b1, det)
    x = c1 * a1 + c2 * a2
    y = c1 * b1 + c2 * b2
    return k - x, -y


def solve_g6(p: int, b: int, r: int, P, w3: int, lam: int, add, mul, Q, seed: int):
    rng = random.Random(seed)
    coeffs = [(rng.randrange(1, r), rng.randrange(1, r)) for _ in range(16)]
    esc_coeffs = [(rng.randrange(1, r), rng.randrange(1, r)) for _ in range(16)]
    Ms = [add(mul(c, P), mul(d, Q)) for c, d in coeffs]
    Escs = [add(mul(c, P), mul(d, Q)) for c, d in esc_coeffs]
    w2 = w3 * w3 % p

    def canon(R, a, b_coeff):
        if R is None:
            return None, a, b_coeff
        x, y = R
        x1 = x
        x2 = w3 * x % p
        x3 = w2 * x % p
        xc = min(x1, x2, x3)
        if xc == x1:
            unit = 1
        elif xc == x2:
            unit = lam
        else:
            unit = lam * lam % r
        yc = y
        if yc > p - yc:
            yc = p - yc
            unit = (-unit) % r
        return (xc, yc), a * unit % r, b_coeff * unit % r

    visited = {}
    escapes = 0
    steps = 0
    a0 = rng.randrange(1, r)
    b0 = rng.randrange(1, r)
    R = add(mul(a0, P), mul(b0, Q))
    R, a, b_cur = canon(R, a0, b0)
    while steps < 200000:
        if R is None:
            if b_cur:
                k = (-a * pow(b_cur, -1, r)) % r
                if mul(k, P) == Q:
                    return steps, escapes
            idx = escapes % 16
            cE, dE = esc_coeffs[idx]
            R = add(R, Escs[idx])
            a, b_cur = (a + cE) % r, (b_cur + dE) % r
            R, a, b_cur = canon(R, a, b_cur)
            escapes += 1
            steps += 1
            continue
        if R in visited:
            ap, bp = visited[R]
            db = (b_cur - bp) % r
            if db:
                k = (-(a - ap) * pow(db, -1, r)) % r
                if mul(k, P) == Q:
                    return steps, escapes
            idx = escapes % 16
            cE, dE = esc_coeffs[idx]
            R = add(R, Escs[idx])
            a, b_cur = (a + cE) % r, (b_cur + dE) % r
            R, a, b_cur = canon(R, a, b_cur)
            escapes += 1
            steps += 1
            continue
        visited[R] = (a, b_cur)
        h = R[0] & 15
        c, d = coeffs[h]
        R = add(R, Ms[h])
        a, b_cur = (a + c) % r, (b_cur + d) % r
        R, a, b_cur = canon(R, a, b_cur)
        steps += 1
    raise RuntimeError("G6 walk exceeded step budget")


def main() -> None:
    t0 = time.time()
    glv_ratios = []
    glv_bound_ok = 0
    glv_congruence_ok = 0
    curve_reports = []
    glv_cache = {}

    for ci, (bits, p, b, r, P) in enumerate(CURVES):
        assert is_prime64(p) and is_prime64(r)
        assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
        w3, lam, v1, v2, add, mul = glv_info(p, b, r, P)
        glv_cache[ci] = (w3, lam, v1, v2, add, mul)
        a1, b1 = v1
        a2, b2 = v2
        vnorm_sum = a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2
        rng = random.Random(750700 + ci)
        ratios = []
        for _ in range(500):
            k = rng.randrange(1, r)
            k1, k2 = babai(k, v1, v2)
            assert (k1 + lam * k2 - k) % r == 0
            glv_congruence_ok += 1
            assert 2 * (k1 * k1 + k2 * k2) <= vnorm_sum
            glv_bound_ok += 1
            ratios.append(max(abs(k1), abs(k2)) / math.sqrt(r))
        glv_ratios.extend(ratios)
        curve_reports.append({
            "index": ci, "bits": bits, "p": p, "b": b, "order_r": r,
            "glv_mean_ratio": round(sum(ratios) / len(ratios), 6),
            "glv_max_ratio": round(max(ratios), 6),
        })

    assert glv_congruence_ok == 5000 and glv_bound_ok == 5000

    groups = {}
    for ci, c in enumerate(CURVES):
        groups.setdefault(c[0], []).append(ci)
    xs_all = []
    ys_all = []
    bit_rows = []
    total_solved = 0
    total_instances = 0
    for bits, idxs in sorted(groups.items()):
        inst_steps = []
        mean_r = sum(CURVES[i][3] for i in idxs) / len(idxs)
        for j in range(20):
            ci = idxs[j % len(idxs)]
            _, p, b, r, P = CURVES[ci]
            w3, lam, v1, v2, add, mul = glv_cache[ci]
            rng = random.Random(7507 * 1000 + bits * 100 + j)
            k_true = rng.randrange(1, r)
            Q = mul(k_true, P)
            steps, _ = solve_g6(p, b, r, P, w3, lam, add, mul, Q,
                                7507 * 10000 + ci * 1000 + j)
            assert mul(k_true, P) == Q
            inst_steps.append(steps)
            xs_all.append(math.log(r))
            ys_all.append(math.log(steps))
            total_solved += 1
            total_instances += 1
        mean_steps = sum(inst_steps) / len(inst_steps)
        theory = math.sqrt(math.pi * mean_r / 12.0)
        bit_rows.append({
            "bits": bits, "instances": 20,
            "mean_r": round(mean_r, 3),
            "mean_steps": round(mean_steps, 3),
            "sqrt_pi_r_over_12": round(theory, 3),
            "step_to_theory_ratio": round(mean_steps / theory, 4),
        })
        assert all(math.isfinite(s) and s > 0 for s in inst_steps)

    mx = sum(xs_all) / len(xs_all)
    my = sum(ys_all) / len(ys_all)
    slope_all = (
        sum((x - mx) * (y - my) for x, y in zip(xs_all, ys_all))
        / sum((x - mx) ** 2 for x in xs_all)
    )
    gx = [math.log(row["mean_r"]) for row in bit_rows]
    gy = [math.log(row["mean_steps"]) for row in bit_rows]
    gmx = sum(gx) / len(gx)
    gmy = sum(gy) / len(gy)
    slope_groups = (
        sum((x - gmx) * (y - gmy) for x, y in zip(gx, gy))
        / sum((x - gmx) ** 2 for x in gx)
    )
    assert total_solved == 20 * 4 and total_instances == 80
    assert abs(slope_all - 0.5) <= 0.05
    assert abs(slope_groups - 0.5) <= 0.05
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curves_checked": len(CURVES),
        "glv_scalars_checked": glv_congruence_ok,
        "glv_all_congruence_ok": True,
        "glv_lean_l2_bound_checks": glv_bound_ok,
        "glv_lean_l2_bound_all_ok": True,
        "glv_mean_max_coeff_over_sqrt_r": round(sum(glv_ratios) / len(glv_ratios), 6),
        "glv_max_coeff_over_sqrt_r": round(max(glv_ratios), 6),
        "pollard_instances": total_instances,
        "pollard_solved": total_solved,
        "pollard_success_rate": 1.0,
        "pollard_bitlength_rows": bit_rows,
        "fitted_loglog_slope_all_instances": round(slope_all, 4),
        "fitted_loglog_slope_bitlength_means": round(slope_groups, 4),
        "theoretical_slope": 0.5,
        "slope_within_0p05": True,
        "curve_reports": curve_reports,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
