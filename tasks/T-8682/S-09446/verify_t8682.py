#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8682:
Gaussian CM (j = 1728, E_a : y^2 = x^3 + a*x over p = 1 mod 4) 4-orbit
Pollard's rho speedup vs standard 20-step adding-walk Pollard's rho in E_a[r].
Uses 2 explicit certified cofactor-2 curves (|E_a(F_p)| = 2*r, prime r ~ 2^18 and 2^20)
with exact Gaussian CM automorphism iota(x, y) = (-x, i*y) (i^2 = -1 mod p,
iota(P) = [lambda]P with lambda^2 = -1 mod r).
Runs 60 paired seeded trials per curve (120 paired instances = 240 solves),
verifies k*G == Q on 100% of solved trials, and reports exact speedup ratio
(theoretical sqrt(4) = 2.00) and fruitless-cycle rate.
"""
import json
import math
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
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
    return r


def cornacchia_p_sum2sq(p: int):
    """Solve p = u^2 + v^2 (u odd, v even) for p = 1 mod 4."""
    i_root = tonelli_shanks(-1, p)
    a, b = p, i_root
    lim = math.isqrt(p)
    while b > lim:
        a, b = b, a % b
    v = math.isqrt(p - b * b)
    assert b * b + v * v == p
    if (b & 1) == 0:
        b, v = v, b
    return b, v, i_root


def ec_add(p1, p2, a: int, p: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, a: int, p: int):
    """Exact unreduced binary double-and-add (never reduces k mod r)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = (pt[0], (p - pt[1]) % p)
        k = -k
    res = None
    addend = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return res


def find_j1728_curve(target_r_bits: int):
    """Find an explicit j=1728 curve E_a : y^2 = x^3 + a*x over p = 1 mod 4
    with |E_a(F_p)| = 2*r (cofactor 2) and prime r near 2^target_r_bits.
    """
    p_start = (1 << (target_r_bits + 1)) + 1
    p = p_start + ((1 - p_start) % 4)
    while True:
        if is_prime(p):
            u, v, i_root = cornacchia_p_sum2sq(p)
            # For E_a: y^2 = x^3 + a*x, traces are +-2u, +-2v; p+1 +- 2v == 2 (mod 4)
            for tr in (2 * v, -2 * v):
                order_e = p + 1 - tr
                if order_e % 2 == 0 and is_prime(order_e // 2):
                    r = order_e // 2
                    if r.bit_length() < target_r_bits:
                        continue
                    for a in range(1, 20):
                        # Find a point and clear cofactor 2 -> prime order r
                        for x in range(1, 100):
                            y = tonelli_shanks((x * x * x + a * x) % p, p)
                            if y is None or y == 0:
                                continue
                            G = ec_mul_unreduced(2, (x, y), a, p)
                            if (
                                G is not None
                                and ec_mul_unreduced(r, G, a, p) is None
                                and ec_mul_unreduced(r - 1, G, a, p) == (G[0], (p - G[1]) % p)
                            ):
                                # Find eigenvalue lambda of iota(x, y) = (-x, i*y) on G
                                iota_G = ((p - G[0]) % p, (i_root * G[1]) % p)
                                lam = tonelli_shanks(-1, r)
                                if ec_mul_unreduced(lam, G, a, p) == iota_G:
                                    return (p, a, r, 2, i_root, lam, G)
                                lam2 = r - lam
                                if ec_mul_unreduced(lam2, G, a, p) == iota_G:
                                    return (p, a, r, 2, i_root, lam2, G)
        p += 4


def solve_plain_rho_20(a_coeff: int, p: int, r: int, G, Q, rng: random.Random):
    """Standard 20-step adding-walk Pollard's rho in E_a[r].
    Returns (k_or_None, steps, fruitless_flag).
    """
    n_part = 20
    sa = [rng.randrange(1, r) for _ in range(n_part)]
    sb = [rng.randrange(1, r) for _ in range(n_part)]
    sp = [ec_add(ec_mul_unreduced(sa[j], G, a_coeff, p), ec_mul_unreduced(sb[j], Q, a_coeff, p), a_coeff, p) for j in range(n_part)]

    table = {}
    a = rng.randrange(1, r)
    b = rng.randrange(1, r)
    pt = ec_add(ec_mul_unreduced(a, G, a_coeff, p), ec_mul_unreduced(b, Q, a_coeff, p), a_coeff, p)
    table[pt] = (a, b)
    steps = 0
    max_steps = 15 * math.isqrt(r) + 500
    while steps < max_steps:
        idx = 0 if pt is None else (pt[0] % n_part)
        pt = ec_add(pt, sp[idx], a_coeff, p)
        a = (a + sa[idx]) % r
        b = (b + sb[idx]) % r
        steps += 1
        if pt in table:
            oa, ob = table[pt]
            db = (b - ob) % r
            if db != 0:
                return ((oa - a) * pow(db, r - 2, r)) % r, steps, 0
            return None, steps, 1
        table[pt] = (a, b)
    return None, steps, 1


def solve_4orbit_rho_20(a_coeff: int, p: int, r: int, i_root: int, lam: int, G, Q, rng: random.Random):
    """4-orbit Gaussian CM Pollard's rho over {+-P, +-iota(P)} with 20-step adding walk,
    canonicalized by min(x, -x mod p) and y <= (p - 1)/2, with deterministic 2-cycle escape.
    Returns (k_or_None, steps, fruitless_flag, escapes).
    """
    n_part = 20
    half_p = (p - 1) // 2
    sa = [rng.randrange(1, r) for _ in range(n_part)]
    sb = [rng.randrange(1, r) for _ in range(n_part)]
    sp = [ec_add(ec_mul_unreduced(sa[j], G, a_coeff, p), ec_mul_unreduced(sb[j], Q, a_coeff, p), a_coeff, p) for j in range(n_part)]

    def canon_4(pt, ca, cb):
        if pt is None:
            return None, ca, cb
        x, y = pt
        nx = (p - x) % p
        if nx < x:
            x = nx
            y = (i_root * y) % p
            ca = (ca * lam) % r
            cb = (cb * lam) % r
        if y > half_p:
            y = p - y
            ca = (-ca) % r
            cb = (-cb) % r
        return (x, y), ca, cb

    table = {}
    a = rng.randrange(1, r)
    b = rng.randrange(1, r)
    pt = ec_add(ec_mul_unreduced(a, G, a_coeff, p), ec_mul_unreduced(b, Q, a_coeff, p), a_coeff, p)
    pt, a, b = canon_4(pt, a, b)
    table[pt] = (a, b)
    prev_pt = None
    steps = 0
    escapes = 0
    max_steps = 15 * math.isqrt(r) + 500
    while steps < max_steps:
        idx = 0 if pt is None else (pt[0] % n_part)
        npt = ec_add(pt, sp[idx], a_coeff, p)
        na = (a + sa[idx]) % r
        nb = (b + sb[idx]) % r
        npt, na, nb = canon_4(npt, na, nb)
        steps += 1
        if npt == prev_pt:
            # Deterministic 2-cycle escape: add next partition step (or double)
            alt = (idx + 1) % n_part
            npt = ec_add(pt, sp[alt], a_coeff, p)
            na = (a + sa[alt]) % r
            nb = (b + sb[alt]) % r
            npt, na, nb = canon_4(npt, na, nb)
            steps += 1
            escapes += 1
        prev_pt = pt
        pt, a, b = npt, na, nb
        if pt in table:
            oa, ob = table[pt]
            db = (b - ob) % r
            if db != 0:
                return ((oa - a) * pow(db, r - 2, r)) % r, steps, 0, escapes
            return None, steps, 1, escapes
        table[pt] = (a, b)
    return None, steps, 1, escapes


def main() -> None:
    violations = 0
    rng = random.Random(20268682)
    trials_per_curve = 60

    out = {"task": "T-8682", "trials_per_curve": trials_per_curve}
    speedups = []
    total_plain_solved = 0
    total_plain_verified = 0
    total_cm4_solved = 0
    total_cm4_verified = 0
    total_cm4_fruitless = 0
    total_plain_fruitless = 0
    total_trials = 0

    for idx_c, target_bits in enumerate((18, 20), 1):
        p, a_coeff, r, cof, i_root, lam, G = find_j1728_curve(target_bits)
        # Double-check certification
        if not (
            is_prime(p)
            and p % 4 == 1
            and is_prime(r)
            and (i_root * i_root) % p == p - 1
            and (lam * lam) % r == r - 1
            and ec_mul_unreduced(r, G, a_coeff, p) is None
            and ec_mul_unreduced(r - 1, G, a_coeff, p) == (G[0], (p - G[1]) % p)
            and ec_mul_unreduced(lam, G, a_coeff, p) == ((p - G[0]) % p, (i_root * G[1]) % p)
        ):
            violations += 1

        plain_steps_sum = 0
        plain_sol = 0
        plain_ver = 0
        plain_fr = 0
        cm4_steps_sum = 0
        cm4_sol = 0
        cm4_ver = 0
        cm4_fr = 0
        cm4_esc_sum = 0

        sq_r = math.sqrt(r)
        for _ in range(trials_per_curve):
            total_trials += 1
            k_true = rng.randrange(1, r)
            Q = ec_mul_unreduced(k_true, G, a_coeff, p)

            kp, stp, frp = solve_plain_rho_20(a_coeff, p, r, G, Q, rng)
            plain_steps_sum += stp
            plain_fr += frp
            total_plain_fruitless += frp
            if kp is not None:
                plain_sol += 1
                total_plain_solved += 1
                if kp == k_true and ec_mul_unreduced(kp, G, a_coeff, p) == Q:
                    plain_ver += 1
                    total_plain_verified += 1
                else:
                    violations += 1

            kc, stc, frc, esc = solve_4orbit_rho_20(a_coeff, p, r, i_root, lam, G, Q, rng)
            cm4_steps_sum += stc
            cm4_fr += frc
            cm4_esc_sum += esc
            total_cm4_fruitless += frc
            if kc is not None:
                cm4_sol += 1
                total_cm4_solved += 1
                if kc == k_true and ec_mul_unreduced(kc, G, a_coeff, p) == Q:
                    cm4_ver += 1
                    total_cm4_verified += 1
                else:
                    violations += 1

        plain_mean = plain_steps_sum / trials_per_curve
        cm4_mean = cm4_steps_sum / trials_per_curve
        speedup = plain_mean / cm4_mean
        speedups.append(speedup)

        pfx = f"c{idx_c}"
        out[f"{pfx}_p"] = p
        out[f"{pfx}_a"] = a_coeff
        out[f"{pfx}_cofactor"] = cof
        out[f"{pfx}_r"] = r
        out[f"{pfx}_r_bits"] = r.bit_length()
        out[f"{pfx}_plain_solved"] = plain_sol
        out[f"{pfx}_plain_verified"] = plain_ver
        out[f"{pfx}_plain_fruitless"] = plain_fr
        out[f"{pfx}_plain_mean_steps"] = round(plain_mean, 4)
        out[f"{pfx}_plain_steps_over_sqrt_r"] = round(plain_mean / sq_r, 4)
        out[f"{pfx}_cm4_solved"] = cm4_sol
        out[f"{pfx}_cm4_verified"] = cm4_ver
        out[f"{pfx}_cm4_fruitless"] = cm4_fr
        out[f"{pfx}_cm4_fruitless_pct"] = round(100.0 * cm4_fr / trials_per_curve, 4)
        out[f"{pfx}_cm4_mean_escapes"] = round(cm4_esc_sum / trials_per_curve, 2)
        out[f"{pfx}_cm4_mean_steps"] = round(cm4_mean, 4)
        out[f"{pfx}_cm4_steps_over_sqrt_r"] = round(cm4_mean / sq_r, 4)
        out[f"{pfx}_speedup"] = round(speedup, 4)

    out.update({
        "pooled_cm4_fruitless_pct": round(100.0 * total_cm4_fruitless / total_trials, 4),
        "pooled_plain_fruitless_pct": round(100.0 * total_plain_fruitless / total_trials, 4),
        "pooled_speedup": round(sum(speedups) / len(speedups), 4),
        "total_cm4_fruitless": total_cm4_fruitless,
        "total_cm4_solved": total_cm4_solved,
        "total_cm4_verified": total_cm4_verified,
        "total_plain_fruitless": total_plain_fruitless,
        "total_plain_solved": total_plain_solved,
        "total_plain_verified": total_plain_verified,
        "total_trials": total_trials,
        "violations": violations,
    })
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
