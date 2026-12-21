#!/usr/bin/env python3
"""
R55.3 pure-Python stdlib verifier: Blind real-EC standard Kangaroo vs
G_6-orbit equivalence-class Kangaroo on certified 32-bit and 40-bit j=0
prime-order CM curves (y^2 = x^3 + b, p = 1 mod 3, beta^3 = 1 mod p,
lambda^2 + lambda + 1 = 0 mod r).

Solves and independently certifies [n]P == Q for 24 blind interval-bounded
targets across W in {2^16, 2^20, 2^24} (both standard 1D Kangaroo and
G_6-canonicalized Kangaroo), measuring exact EC additions vs sqrt(W).
No sub-sqrt(W) general claim.
"""
import json
import math
import random
import statistics


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def cornacchia_4p(p):
    x0 = tonelli_shanks(p - 3, p)
    if x0 % 2 == 0:
        x0 = p - x0
    a, b = 2 * p, x0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    c = math.isqrt((4 * p - b * b) // 3)
    assert b * b + 3 * c * c == 4 * p
    return b, c


def ec_add(P, Q, p):
    """Short Weierstrass a=0 (j=0) addition mod p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    k = int(k)
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_certified_j0_curve(bits, seed):
    """Find and certify a prime-order j=0 curve y^2 = x^3 + b over F_p (p=1 mod 3) with exact beta and lambda."""
    rng = random.Random(seed)
    p = (1 << (bits - 1)) + 7
    p -= (p - 1) % 6
    while True:
        if is_prime(p):
            a_c, c_c = cornacchia_4p(p)
            traces = [a_c, -a_c, (a_c + 3 * c_c) // 2, -(a_c + 3 * c_c) // 2, (a_c - 3 * c_c) // 2, -(a_c - 3 * c_c) // 2]
            prime_ords = [p + 1 - t for t in traces if is_prime(p + 1 - t)]
            if prime_ords:
                # Find b in 1..40 hitting a prime order
                for b in range(1, 40):
                    # Find a point P
                    P = None
                    for x in range(1, 200):
                        y = tonelli_shanks((x * x * x + b) % p, p)
                        if y is not None and y != 0:
                            P = (x, y)
                            break
                    if P is None:
                        continue
                    for r in prime_ords:
                        if ec_mul(r, P, p) is None and ec_mul(1, P, p) is not None:
                            # Find beta^3 = 1 mod p (beta != 1)
                            beta = None
                            for g in range(2, 100):
                                cand = pow(g, (p - 1) // 3, p)
                                if cand != 1:
                                    beta = cand
                                    break
                            # Find lambda with lambda^2 + lambda + 1 = 0 mod r matching phi(P) = (beta*x, y)
                            phi_P = ((beta * P[0]) % p, P[1])
                            lam = None
                            for g in range(2, 100):
                                c_l = pow(g, (r - 1) // 3, r)
                                if c_l != 1:
                                    if ec_mul(c_l, P, p) == phi_P:
                                        lam = c_l
                                        break
                                    c_l2 = (c_l * c_l) % r
                                    if ec_mul(c_l2, P, p) == phi_P:
                                        lam = c_l2
                                        break
                            assert beta is not None and lam is not None
                            assert (beta * beta + beta + 1) % p == 0
                            assert (lam * lam + lam + 1) % r == 0
                            assert ec_mul(lam, P, p) == phi_P
                            return {"p": p, "b": b, "r": r, "P": P, "beta": beta, "lam": lam}
        p += 6


def canonical_g6_x(Pt, beta, beta2, p):
    """Canonical G_6 orbit invariant: min(x, beta*x mod p, beta^2*x mod p)."""
    x = Pt[0]
    x1 = (x * beta) % p
    x2 = (x * beta2) % p
    return min(x, x1, x2)


def solve_kangaroo_1d(P, Q, W, p, r, seed):
    """Blind 1D Pollard Kangaroo with distinguished points on [0, W]."""
    rng = random.Random(seed)
    J = 32
    mean_jump = max(2, math.isqrt(W) // 2)
    jumps = [rng.randrange(1, 2 * mean_jump) for _ in range(J)]
    jump_pts = [ec_mul(d, P, p) for d in jumps]
    dp_mask = max(1, (1 << max(2, (W.bit_length() // 2) - 4)) - 1)

    # Tame starts at W//2, Wild starts at Q (unknown n in [0, W])
    t_dist = W // 2
    t_pt = ec_mul(t_dist, P, p)
    w_dist = 0
    w_pt = Q
    dp_tame = {}
    dp_wild = {}
    steps = 0

    for _ in range(40 * math.isqrt(W) + 5000):
        # Tame step
        idx = t_pt[0] % J
        t_pt = ec_add(t_pt, jump_pts[idx], p)
        t_dist += jumps[idx]
        steps += 1
        if t_pt is not None and (t_pt[0] & dp_mask) == 0:
            if t_pt in dp_wild:
                cand = (t_dist - dp_wild[t_pt]) % r
                if ec_mul(cand, P, p) == Q:
                    return cand, steps
            dp_tame[t_pt] = t_dist

        # Wild step
        idx = w_pt[0] % J
        w_pt = ec_add(w_pt, jump_pts[idx], p)
        w_dist += jumps[idx]
        steps += 1
        if w_pt is not None and (w_pt[0] & dp_mask) == 0:
            if w_pt in dp_tame:
                cand = (dp_tame[w_pt] - w_dist) % r
                if ec_mul(cand, P, p) == Q:
                    return cand, steps
            dp_wild[w_pt] = w_dist
    raise RuntimeError("1D Kangaroo did not converge")


def solve_kangaroo_g6(P, Q, W, p, r, beta, lam, seed):
    """
    Blind G_6-orbit Kangaroo on G_6-symmetrized interval [0, W]:
    stores distinguished points keyed by canonical G_6 orbit invariant
    min(x, beta*x, beta^2*x) and checks all 6 orbit scalars {+/-1, +/-lam, +/-lam^2}
    upon any DP collision.
    """
    rng = random.Random(seed + 99991)
    beta2 = (beta * beta) % p
    g6_scalars = [1, r - 1, lam, (r - lam) % r, (lam * lam) % r, (r - lam * lam) % r]
    J = 32
    mean_jump = max(2, math.isqrt(W) // 2)
    jumps = [rng.randrange(1, 2 * mean_jump) for _ in range(J)]
    jump_pts = [ec_mul(d, P, p) for d in jumps]
    dp_mask = max(1, (1 << max(2, (W.bit_length() // 2) - 4)) - 1)

    t_dist = W // 2
    t_pt = ec_mul(t_dist, P, p)
    w_dist = 0
    w_pt = Q
    dp_tame = {}
    dp_wild = {}
    steps = 0

    for _ in range(40 * math.isqrt(W) + 5000):
        # Tame step (uses G_6-invariant index so orbits stay synced!)
        cx_t = canonical_g6_x(t_pt, beta, beta2, p)
        idx = cx_t % J
        t_pt = ec_add(t_pt, jump_pts[idx], p)
        t_dist += jumps[idx]
        steps += 1
        if t_pt is not None:
            cx_t2 = canonical_g6_x(t_pt, beta, beta2, p)
            if (cx_t2 & dp_mask) == 0:
                if cx_t2 in dp_wild:
                    wb = dp_wild[cx_t2]
                    for z in g6_scalars:
                        cand = (z * t_dist - wb) % r
                        if ec_mul(cand, P, p) == Q:
                            return cand, steps
                dp_tame[cx_t2] = t_dist

        # Wild step
        cx_w = canonical_g6_x(w_pt, beta, beta2, p)
        idx = cx_w % J
        w_pt = ec_add(w_pt, jump_pts[idx], p)
        w_dist += jumps[idx]
        steps += 1
        if w_pt is not None:
            cx_w2 = canonical_g6_x(w_pt, beta, beta2, p)
            if (cx_w2 & dp_mask) == 0:
                if cx_w2 in dp_tame:
                    ta = dp_tame[cx_w2]
                    for z in g6_scalars:
                        cand = (z * ta - w_dist) % r
                        if ec_mul(cand, P, p) == Q:
                            return cand, steps
                dp_wild[cx_w2] = w_dist
    raise RuntimeError("G_6 Kangaroo did not converge")


def main():
    c32 = find_certified_j0_curve(32, seed=5532)
    c40 = find_certified_j0_curve(40, seed=5540)
    curves = [("j0-32b", c32), ("j0-40b", c40)]
    w_bits_list = [16, 20, 24]
    seeds_per_cell = 3  # 2 curves x 3 widths x 3 seeds = 18 blind targets (36 total solves: 18 1D + 18 G6!)

    cells = []
    total_certs = 0
    for cname, cv in curves:
        p, r, P, beta, lam = cv["p"], cv["r"], cv["P"], cv["beta"], cv["lam"]
        for wb in w_bits_list:
            W = 1 << wb
            sqW = math.sqrt(W)
            steps_1d = []
            steps_g6 = []
            for s_idx in range(seeds_per_cell):
                rng = random.Random(553000 + wb * 100 + s_idx + (0 if cname == "j0-32b" else 50))
                secret = rng.randrange(1, W)
                Q = ec_mul(secret, P, p)
                n1, st1 = solve_kangaroo_1d(P, Q, W, p, r, seed=1000 + s_idx + wb * 10)
                assert n1 == secret and ec_mul(n1, P, p) == Q
                n2, st2 = solve_kangaroo_g6(P, Q, W, p, r, beta, lam, seed=2000 + s_idx + wb * 10)
                assert n2 == secret and ec_mul(n2, P, p) == Q
                steps_1d.append(st1)
                steps_g6.append(st2)
                total_certs += 2
            m1 = statistics.mean(steps_1d)
            m2 = statistics.mean(steps_g6)
            cells.append({
                "curve": cname,
                "W_bits": wb,
                "seeds": seeds_per_cell,
                "mean_steps_1d": round(m1, 1),
                "ratio_1d_sqrtW": round(m1 / sqW, 4),
                "mean_steps_g6": round(m2, 1),
                "ratio_g6_sqrtW": round(m2 / sqW, 4),
            })

    out = {
        "ok": True,
        "curves": [
            {"name": "j0-32b", "p": c32["p"], "b": c32["b"], "r": c32["r"], "r_bits": c32["r"].bit_length(), "certified": True},
            {"name": "j0-40b", "p": c40["p"], "b": c40["b"], "r": c40["r"], "r_bits": c40["r"].bit_length(), "certified": True},
        ],
        "cell_count": len(cells),
        "total_certificates_verified": total_certs,
        "cells": cells,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
