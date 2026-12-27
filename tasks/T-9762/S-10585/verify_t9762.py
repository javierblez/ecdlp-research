#!/usr/bin/env python3
"""T-9762: Valid curve-lift rate of the symmetric-compressed Semaev S_3 diagonal
slice e_2 = e_1 on prime-order E(F_p), vs the generic 0.125 baseline.

Pure-stdlib Python 3. Independent fresh implementation (no submitted/peer code
executed). Verifies group orders, samples N=500 targets (seed 20261226), solves
q_{x_R}(e1) = S3_tilde(e1,e1;x_R)=0, tests F_p splitting of T^2-e1*T+e1, counts
pairs {x1,x2} lifting to valid curve points with x1*x2==x1+x2 (diagonal slice)
and (by the Semaev identity) +-P1+-P2=R, reports mean/SE/z per curve, and
states CONFIRMED/REFUTED against |z|>=3.0 on >=3 of 4 curves.

Runtime: well under 30 s (p <= 16001).
"""
import json
import math
import random
import time


def leg(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_square(a, p):
    return leg(a, p) >= 0


def build_sqrt_table(p):
    """table[d] = a root r with r*r == d mod p, or None if non-square."""
    table = [None] * p
    for r in range(p):
        d = (r * r) % p
        if table[d] is None:
            table[d] = r
    return table


def curve_order(p, a, b):
    """|E(F_p)| = 1 + sum_x (1 + leg(f(x))) = p + 1 + sum_x leg(f(x))."""
    s = 0
    for x in range(p):
        f = (x * x % p * x + a * x + b) % p
        s += leg(f, p)
    return p + 1 + s


def f_leg(x, p, a, b):
    f = (x * x % p * x + a * x + b) % p
    return leg(f, p)


def solve_quadratic(A, B, C, p, sqrt_table):
    """Roots of A*x^2 + B*x + C == 0 mod p (A,B,C already reduced mod p)."""
    roots = []
    if A == 0:
        if B == 0:
            return roots  # degenerate linear case, skip
        roots.append((-C * pow(B, -1, p)) % p)
        return roots
    D = (B * B - 4 * A * C) % p
    r = sqrt_table[D]
    if r is None:
        return roots
    inv2A = pow(2 * A % p, -1, p)
    root1 = ((-B + r) * inv2A) % p
    root2 = ((-B - r) * inv2A) % p
    roots.append(root1)
    if root2 != root1:
        roots.append(root2)
    return roots


def ec_add(P, Q, p, a):
    """Elliptic-curve addition on y^2=x^3+a*x+b; None == point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def sqrt_mod(a, p, sqrt_table):
    r = sqrt_table[a % p]
    return r  # None if non-square


def analyze_curve(p, a, b, r_expected, N=500, seed=20261226):
    order = curve_order(p, a, b)
    order_ok = order == r_expected

    valid_xs = [x for x in range(p) if f_leg(x, p, a, b) >= 0]
    assert len(valid_xs) >= N, f"not enough valid x-coordinates: {len(valid_xs)}"
    rng = random.Random(seed)
    targets = rng.sample(valid_xs, N)  # distinct x-coordinates, without replacement

    sqrt_table = build_sqrt_table(p)
    inv2 = pow(2, -1, p)

    v_list = []
    root_counts = []
    split_counts = []
    lifts_verified = 0
    lifts_total = 0

    for x_R in targets:
        xR = x_R % p
        # q(e1) = S3_tilde(e1,e1;x_R), expanded:
        #   A e1^2 + B e1 + C = 0
        #   A = (x_R - 1)^2
        #   B = -4 x_R^2 - 2 a x_R - 2 a - 4 b
        #   C = a^2 - 4 b x_R
        A = (xR - 1) % p
        A = (A * A) % p
        B = (-4 * xR * xR - 2 * a * xR - 2 * a - 4 * b) % p
        C = (a * a - 4 * b * xR) % p

        roots = solve_quadratic(A, B, C, p, sqrt_table)
        root_counts.append(len(roots))

        v = 0
        splits = 0
        yR = sqrt_mod(f_leg(x_R, p, a, b) * 0 + (xR * xR % p * xR + a * xR + b) % p, p, sqrt_table)
        yR = sqrt_mod((xR * xR % p * xR + a * xR + b) % p, p, sqrt_table)
        R = (xR, yR) if yR is not None else None

        for e1 in roots:
            disc = (e1 * (e1 - 4)) % p
            if not is_square(disc, p):
                continue
            splits += 1
            s = sqrt_table[disc]
            x1 = ((e1 + s) * inv2) % p
            x2 = ((e1 - s) * inv2) % p
            # diagonal slice: x1 + x2 == e1 == x1 * x2 (by construction)
            if f_leg(x1, p, a, b) < 0 or f_leg(x2, p, a, b) < 0:
                continue  # pair does not lift to curve points
            lifts_total += 1
            v += 1
            # Empirical confirmation of +-P1 +-P2 == R via group law.
            y1 = sqrt_mod((x1 * x1 % p * x1 + a * x1 + b) % p, p, sqrt_table)
            y2 = sqrt_mod((x2 * x2 % p * x2 + a * x2 + b) % p, p, sqrt_table)
            ok = False
            if y1 is not None and y2 is not None and R is not None:
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        P1 = (x1, (s1 * y1) % p)
                        P2 = (x2, (s2 * y2) % p)
                        S = ec_add(P1, P2, p, a)
                        D = ec_add(P1, (x2, (-y2) % p), p, a)
                        for cand in (S, D):
                            if cand is not None and cand[0] == xR:
                                ok = True
                                break
                        if ok:
                            break
                    if ok:
                        break
            lifts_verified += int(ok)
        split_counts.append(splits)
        v_list.append(v)

    mean_v = sum(v_list) / N
    if N > 1:
        var = sum((v - mean_v) ** 2 for v in v_list) / (N - 1)  # sample variance
        se = math.sqrt(var / N)  # standard error of the mean
    else:
        se = 0.0
    z = (mean_v - 0.125) / se if se > 0 else float("inf")

    return {
        "p": p,
        "a": a,
        "b": b,
        "r_stated": r_expected,
        "order_computed": order,
        "order_verified": order_ok,
        "N": N,
        "mean_e1_root_count": sum(root_counts) / N,
        "mean_split_pair_count": sum(split_counts) / N,
        "mean_valid_lift_count": mean_v,
        "SE": se,
        "z": z,
        "abs_z": abs(z),
        "confirmed_threshold": abs(z) >= 3.0,
        "baseline": 0.125,
        "lifts_total": lifts_total,
        "lifts_group_law_verified": lifts_verified,
    }


def main():
    t0 = time.time()
    curves = [
        (4001, 1, 27, 4019),   # E_1
        (8009, 1, 77, 7919),   # E_2
        (12007, 1, 28, 12043), # E_3
        (16001, 1, 26, 15859), # E_4
    ]
    results = []
    confirmed = 0
    for (p, a, b, r) in curves:
        res = analyze_curve(p, a, b, r)
        results.append(res)
        if res["order_verified"]:
            print(f"E(p={p},a={a},b={b}): |E|={res['order_computed']} == r={r} OK")
        else:
            print(f"E(p={p}): ORDER MISMATCH computed={res['order_computed']} stated={r}")
        print(f"  mean e1 roots={res['mean_e1_root_count']:.4f} "
              f"mean split pairs={res['mean_split_pair_count']:.4f} "
              f"mean valid lifts={res['mean_valid_lift_count']:.4f} "
              f"SE={res['SE']:.6f} z={res['z']:+.4f} |z|={res['abs_z']:.4f} "
              f"{'CONFIRMED' if res['confirmed_threshold'] else 'below threshold'} "
              f"(group-law verified {res['lifts_group_law_verified']}/{res['lifts_total']} lifts)")
        if res["confirmed_threshold"]:
            confirmed += 1

    verdict = "CONFIRMED" if confirmed >= 3 else "REFUTED"
    elapsed = round(time.time() - t0, 3)
    summary = {
        "verdict": verdict,
        "hypothesis": "|z_i| >= 3.0 on at least 3 of 4 curves",
        "confirmed_curves": confirmed,
        "total_curves": len(curves),
        "threshold": 3.0,
        "baseline": 0.125,
        "elapsed_s": elapsed,
        "results": results,
        "ok": True,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "verdict": verdict, "confirmed_curves": confirmed, "elapsed_s": elapsed}, sort_keys=True))


if __name__ == "__main__":
    main()
