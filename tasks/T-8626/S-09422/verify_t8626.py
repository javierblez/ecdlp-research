#!/usr/bin/env python3
"""Deterministic pure-stdlib generator and verifier for T-8626 (R1034):
Measures Pollard's rho step counts and success rates across 50 elliptic-curve
prime-order subgroups over F_1009 (25 with no rational torsion of order 2<=n<=7,
25 with rational torsion of order 2<=n<=7, i.e., gcd(|E(F_1009)|, 210) > 1),
running 100 deterministic random targets per curve (5,000 targets total).
Verifies exact CSV schema (50 rows, columns: r, has_torsion, mean_steps, success_rate),
certifies every curve generator ([r]G = O, [r-1]G = -G), verifies k*G = Q on 100%
of solved targets, and emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json
import math
import os
import random

P = 1009


def build_chi(p: int):
    chi = [-1] * p
    chi[0] = 0
    for k in range(1, (p + 1) // 2):
        chi[(k * k) % p] = 1
    return chi


CHI = build_chi(P)


def count_points(a: int, b: int) -> int:
    s = 0
    for x in range(P):
        s += CHI[(x * x * x + a * x + b) % P]
    return P + 1 + s


def factorize(n: int):
    factors = []
    d = 2
    temp = n
    while d * d <= temp:
        while temp % d == 0:
            factors.append(d)
            temp //= d
        d += 1 if d == 2 else 2
    if temp > 1:
        factors.append(temp)
    return factors


def tonelli_shanks_1009(n: int):
    """Square root mod P=1009 (1009 - 1 = 16 * 63)."""
    n %= P
    if n == 0:
        return 0
    if CHI[n] != 1:
        return None
    # P - 1 = 2^4 * 63, non-residue z = 11 (since (11/1009) = -1)
    q, s = 63, 4
    z = 11
    m = s
    c = pow(z, q, P)
    t = pow(n, q, P)
    r = pow(n, (q + 1) // 2, P)
    while t != 1:
        i = 1
        t2i = (t * t) % P
        while t2i != 1:
            t2i = (t2i * t2i) % P
            i += 1
        b = pow(c, 1 << (m - i - 1), P)
        m = i
        c = (b * b) % P
        t = (t * c) % P
        r = (r * b) % P
    return r


def ec_add(p1, p2, a: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % P, P - 2, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, P - 2, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, a: int):
    """Exact unreduced binary double-and-add (never reduces k mod r)."""
    if k == 0 or pt is None:
        return None
    res = None
    addend = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, addend, a)
        addend = ec_add(addend, addend, a)
        n >>= 1
    return res


def find_subgroup_generator(a: int, b: int, order_e: int, r: int, rng: random.Random):
    cof = order_e // r
    for _ in range(500):
        x = rng.randrange(P)
        rhs = (x * x * x + a * x + b) % P
        y = tonelli_shanks_1009(rhs)
        if y is None:
            continue
        pt = (x, y)
        g = ec_mul_unreduced(cof, pt, a)
        if g is not None:
            # Certify exact prime order r via unreduced [r]G = O and [r-1]G = -G
            if ec_mul_unreduced(r, g, a) is None and ec_mul_unreduced(r - 1, g, a) == (g[0], (-g[1]) % P):
                return g
    return None


def pollard_rho_teske(a: int, G, Q, r: int, rng: random.Random):
    """Pollard's rho with 16-adding Teske walk and Brent cycle detection.
    Returns (recovered_k_or_None, total_group_steps).
    """
    n_part = 16
    step_a = [rng.randrange(1, r) for _ in range(n_part)]
    step_b = [rng.randrange(1, r) for _ in range(n_part)]
    step_pts = [
        ec_add(ec_mul_unreduced(step_a[i], G, a), ec_mul_unreduced(step_b[i], Q, a), a)
        for i in range(n_part)
    ]

    def step(pt, ca, cb):
        idx = 0 if pt is None else (pt[0] & 15)
        return (
            ec_add(pt, step_pts[idx], a),
            (ca + step_a[idx]) % r,
            (cb + step_b[idx]) % r,
        )

    a0 = rng.randrange(1, r)
    b0 = rng.randrange(1, r)
    tort_p = ec_add(ec_mul_unreduced(a0, G, a), ec_mul_unreduced(b0, Q, a), a)
    tort_a, tort_b = a0, b0

    hare_p, hare_a, hare_b = step(tort_p, tort_a, tort_b)
    steps = 1
    power = 1
    lam = 1
    max_steps = 25 * math.isqrt(r) + 200

    while tort_p != hare_p and steps < max_steps:
        if power == lam:
            tort_p, tort_a, tort_b = hare_p, hare_a, hare_b
            power <<= 1
            lam = 0
        hare_p, hare_a, hare_b = step(hare_p, hare_a, hare_b)
        steps += 1
        lam += 1

    if tort_p != hare_p:
        return None, steps

    db = (hare_b - tort_b) % r
    if db == 0:
        return None, steps
    da = (tort_a - hare_a) % r
    k_rec = (da * pow(db, r - 2, r)) % r
    return k_rec, steps


def main() -> None:
    violations = 0
    rng = random.Random(20268626)

    # Collect 25 torsion-free curves (gcd(N, 210) == 1) and 25 torsion-bearing curves
    # (gcd(N, 210) > 1, i.e. rational torsion of order n in {2,3,4,5,6,7}) with prime r > 150
    curves_no_tor = []
    curves_with_tor = []
    seen_ab = set()

    while len(curves_no_tor) < 25 or len(curves_with_tor) < 25:
        a = rng.randrange(P)
        b = rng.randrange(P)
        if (a, b) in seen_ab:
            continue
        if (4 * a * a * a + 27 * b * b) % P == 0:
            continue
        seen_ab.add((a, b))
        order_e = count_points(a, b)
        facs = factorize(order_e)
        r = facs[-1]
        if r <= 150:
            continue
        has_tor = 1 if (order_e % 2 == 0 or order_e % 3 == 0 or order_e % 5 == 0 or order_e % 7 == 0) else 0
        if has_tor == 0 and len(curves_no_tor) >= 25:
            continue
        if has_tor == 1 and len(curves_with_tor) >= 25:
            continue
        G = find_subgroup_generator(a, b, order_e, r, rng)
        if G is None:
            continue
        rec = (a, b, order_e, r, has_tor, G)
        if has_tor == 0:
            curves_no_tor.append(rec)
        else:
            curves_with_tor.append(rec)

    curves = curves_no_tor + curves_with_tor
    assert len(curves) == 50

    rows = []
    targets_per_curve = 100
    total_targets = 0
    total_solved = 0
    total_verified = 0
    norm_steps_no_tor = []
    norm_steps_with_tor = []

    for a, b, order_e, r, has_tor, G in curves:
        sq_r = math.sqrt(r)
        step_sum = 0
        solved = 0
        for _ in range(targets_per_curve):
            total_targets += 1
            k_true = rng.randrange(1, r)
            Q = ec_mul_unreduced(k_true, G, a)
            k_rec, st = pollard_rho_teske(a, G, Q, r, rng)
            step_sum += st
            if k_rec is not None:
                solved += 1
                total_solved += 1
                if k_rec == k_true and ec_mul_unreduced(k_rec, G, a) == Q:
                    total_verified += 1
                else:
                    violations += 1
        mean_steps = step_sum / targets_per_curve
        success_rate = solved / targets_per_curve
        rows.append((r, has_tor, mean_steps, success_rate))
        if has_tor == 0:
            norm_steps_no_tor.append(mean_steps / sq_r)
        else:
            norm_steps_with_tor.append(mean_steps / sq_r)

    csv_lines = ["r,has_torsion,mean_steps,success_rate"]
    for r, has_tor, ms, sr in rows:
        csv_lines.append(f"{r},{has_tor},{ms:.4f},{sr:.4f}")
    csv_text = "\n".join(csv_lines) + "\n"
    csv_sha256 = hashlib.sha256(csv_text.encode("utf-8")).hexdigest()

    # If results.csv exists in cwd, verify exact match; otherwise write it
    csv_matches_disk = 1
    if os.path.exists("results.csv"):
        with open("results.csv", "r", encoding="utf-8") as fh:
            if fh.read() != csv_text:
                csv_matches_disk = 0
                violations += 1
    else:
        with open("results.csv", "w", encoding="utf-8") as fh:
            fh.write(csv_text)

    mean_norm_no_tor = sum(norm_steps_no_tor) / len(norm_steps_no_tor)
    mean_norm_with_tor = sum(norm_steps_with_tor) / len(norm_steps_with_tor)

    res = {
        "csv_bytes": len(csv_text.encode("utf-8")),
        "csv_matches_disk": csv_matches_disk,
        "csv_rows": len(rows),
        "csv_sha256": csv_sha256,
        "curves_no_torsion": len(curves_no_tor),
        "curves_with_torsion": len(curves_with_tor),
        "mean_norm_steps_no_torsion": round(mean_norm_no_tor, 4),
        "mean_norm_steps_with_torsion": round(mean_norm_with_tor, 4),
        "norm_steps_ratio_with_over_no": round(mean_norm_with_tor / mean_norm_no_tor, 4),
        "p": P,
        "r_max": max(row[0] for row in rows),
        "r_min": min(row[0] for row in rows),
        "targets_per_curve": targets_per_curve,
        "total_solved": total_solved,
        "total_targets": total_targets,
        "total_verified": total_verified,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
