#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9138 (ECDLP.R391.H3):
exact 2-isogeny phi: E_d -> E'_{d-1,-1} with
X = 2xy/(y^2-x^2), Y = (1-d x^2 y^2)/(1+d x^2 y^2).

Across 5 prime-field complete Edwards curves E_d (d nonsquare):
  - certifies d nonsquare, d != 0,1, and enumerates E_d points;
  - verifies phi maps points onto E'_{d-1,-1};
  - verifies phi(0,1)=phi(0,-1)=(0,1);
  - checks seeded pairs phi(P+Q)=phi(P)+phi(Q) in twisted Edwards group
    law (skipping rare exceptional denominator loci);
  - confirms full Tate order equality #E'_{d-1,-1}=#E_d via the
    birational Montgomery-Weierstrass model and exact Legendre counting
    (including the 4 projective infinity points when -1 is a square).

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9138
CURVES = ((1009, 11), (1013, 2), (1019, 2), (1021, 2), (1031, 7))
PAIRS_PER_CURVE = 100


def is_prime_trial(n):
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


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def enumerate_edwards(p, d, sq):
    pts = []
    for x in range(p):
        den = (1 - d * x * x) % p
        num = (1 - x * x) % p
        if den == 0:
            continue
        rhs = num * pow(den, -1, p) % p
        y = sq[rhs]
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def add_edwards(P, Q, a, d, p):
    x1, y1 = P
    x2, y2 = Q
    den1 = (1 + d * x1 * x2 * y1 * y2) % p
    den2 = (1 - d * x1 * x2 * y1 * y2) % p
    if den1 == 0 or den2 == 0:
        return None
    x3 = (x1 * y2 + y1 * x2) * pow(den1, -1, p) % p
    y3 = (y1 * y2 - a * x1 * x2) * pow(den2, -1, p) % p
    return (x3, y3)


def phi_map(P, d, p):
    if P is None:
        return None
    x, y = P
    denx = (y * y - x * x) % p
    deny = (1 + d * x * x * y * y) % p
    if denx == 0 or deny == 0:
        return None
    X = 2 * x * y * pow(denx, -1, p) % p
    Y = (1 - d * x * x * y * y) * pow(deny, -1, p) % p
    return (X, Y)


def full_curve_order_weierstrass(p, a, d):
    """Full projective order of a*x^2+y^2=1+d*x^2*y^2 via
    Montgomery B v^2 = u^3 + A u^2 + u (A=2(a+d)/(a-d), B=4/(a-d)),
    counting infinity plus affine points (including quadratic twist B)."""
    inv_den = pow((a - d) % p, -1, p)
    A = 2 * (a + d) % p * inv_den % p
    B = 4 * inv_den % p
    legB = legendre(B, p)
    total = p + 1
    for x in range(p):
        rhs = (x * x % p * x + A * x * x + x) % p
        if rhs != 0:
            total += legendre(rhs, p) * legB
    return total


def affine_edwards_count(p, a, d):
    count = 0
    for x in range(p):
        den = (1 - d * x * x) % p
        num = (1 - a * x * x) % p
        if den == 0:
            if num == 0:
                count += p
        else:
            rhs = num * pow(den, -1, p) % p
            if rhs == 0:
                count += 1
            elif legendre(rhs, p) == 1:
                count += 2
    return count


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task_id": "T-9138",
        "seed": SEED,
        "curves_total": len(CURVES),
        "pairs_per_curve": PAIRS_PER_CURVE,
        "all_prime_nonsingular_d_nonsquare_ok": True,
        "all_kernel_map_ok": True,
        "all_image_on_target_ok": True,
        "all_homomorphism_pairs_ok": True,
        "all_order_equal_ok": True,
        "total_pairs_checked": 0,
        "total_pairs_ok": 0,
        "total_domain_points": 0,
        "total_image_points_checked": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| p | d | #E_d affine | #E' full | affine target | infinity | "
          "kernel | pairs ok |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---|---:|", file=sys.stderr)

    for idx, (p, d) in enumerate(CURVES):
        prime_ok = is_prime_trial(p)
        d_ok = (d % p != 0 and d % p != 1 and legendre(d, p) == -1)
        nonsing = (d % p != 0 and d % p != 1)
        sq = sqrt_table(p)
        pts = enumerate_edwards(p, d, sq)
        domain_order = len(pts)
        # Target curve a'=d-1, d'=-1.
        a_t = (d - 1) % p
        d_t = p - 1
        target_full = full_curve_order_weierstrass(p, a_t, d_t)
        target_affine = affine_edwards_count(p, a_t, d_t)
        infinity_pts = target_full - target_affine
        order_ok = (target_full == domain_order)
        # Kernel maps to identity (0,1).
        ker1 = phi_map((0, 1), d, p)
        ker2 = phi_map((0, p - 1), d, p)
        kernel_ok = (ker1 == (0, 1) and ker2 == (0, 1))
        # Verify every domain point maps onto target curve (finite points)
        # or to one of the target projective infinity points (denominator
        # y^2 = x^2 locus).
        image_ok_count = 0
        image_inf_count = 0
        for P in pts:
            Q = phi_map(P, d, p)
            if Q is None:
                image_inf_count += 1
                continue
            X, Y = Q
            if (a_t * X * X + Y * Y - 1 + X * X * Y * Y) % p != 0:
                violations += 1
            else:
                image_ok_count += 1
        image_infinity_ok = (image_inf_count == infinity_pts)
        # Verify homomorphism on seeded pairs (skip exceptional denominators).
        rng = random.Random(SEED * 1000 + idx * 17 + p)
        checked = 0
        pair_ok = 0
        attempts = 0
        while checked < PAIRS_PER_CURVE and attempts < 5000:
            attempts += 1
            P1 = pts[rng.randrange(len(pts))]
            P2 = pts[rng.randrange(len(pts))]
            S = add_edwards(P1, P2, 1, d, p)
            if S is None:
                continue
            pP1 = phi_map(P1, d, p)
            pP2 = phi_map(P2, d, p)
            pS = phi_map(S, d, p)
            if pP1 is None or pP2 is None or pS is None:
                continue
            R = add_edwards(pP1, pP2, a_t, d_t, p)
            if R is None:
                continue
            checked += 1
            if R == pS:
                pair_ok += 1
            else:
                violations += 1

        image_ok = (image_ok_count + image_inf_count == len(pts) and
                    image_infinity_ok)
        if not image_infinity_ok:
            violations += 1
        local_ok = (prime_ok and d_ok and nonsing and kernel_ok and
                    order_ok and image_ok and
                    checked == PAIRS_PER_CURVE and pair_ok == checked)
        if not local_ok:
            violations += 1
        out["all_prime_nonsingular_d_nonsquare_ok"] &= (prime_ok and d_ok and nonsing)
        out["all_kernel_map_ok"] &= kernel_ok
        out["all_image_on_target_ok"] &= image_ok
        out["all_homomorphism_pairs_ok"] &= (pair_ok == checked == PAIRS_PER_CURVE)
        out["all_order_equal_ok"] &= order_ok
        out["total_pairs_checked"] += checked
        out["total_pairs_ok"] += pair_ok
        out["total_domain_points"] += len(pts)
        out["total_image_points_checked"] += image_ok_count
        out.update({
            f"p{idx}": p,
            f"d{idx}": d,
            f"domain_points{idx}": len(pts),
            f"domain_order{idx}": domain_order,
            f"target_full_order{idx}": target_full,
            f"target_affine_count{idx}": target_affine,
            f"target_infinity_count{idx}": infinity_pts,
            f"kernel_ok{idx}": kernel_ok,
            f"image_finite{idx}": image_ok_count,
            f"image_infinity{idx}": image_inf_count,
            f"image_ok{idx}": image_ok,
            f"order_ok{idx}": order_ok,
            f"pairs_checked{idx}": checked,
            f"pairs_ok{idx}": pair_ok,
            f"ok{idx}": local_ok,
        })
        print(f"| {p} | {d} | {len(pts)} | {target_full} | {target_affine} | "
              f"{infinity_pts} | {kernel_ok} | {pair_ok}/{checked} |",
              file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_prime_nonsingular_d_nonsquare_ok"]
        and out["all_kernel_map_ok"]
        and out["all_image_on_target_ok"]
        and out["all_homomorphism_pairs_ok"]
        and out["all_order_equal_ok"]
        and out["total_pairs_ok"] == out["total_pairs_checked"]
        == len(CURVES) * PAIRS_PER_CURVE
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9138 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"pairs={out['total_pairs_ok']}/{out['total_pairs_checked']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
