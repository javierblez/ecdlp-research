#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8814 (ECDLP.R383.H2):
Montgomery-to-Weierstrass reduction and j-invariant verification.

Checks over finite fields for Curve25519, Curve448 (A=156326), and five
small prime Montgomery curves:
  X_s = 9 B x + 3 A B,  Y_s = 27 B^2 y,
  a4 = 27 B^2 (3 - A^2),  a6 = 27 B^3 A (2 A^2 - 9),
  disc = 4 a4^3 + 27 a6^2 = 531441 B^6 (4 - A^2),
  j short-Weierstrass == j Montgomery,
and checks the forward/inverse point maps.  For the five small curves it
enumerates all points of both models, verifies a bijection and exact
group-order equality.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import sys
import time

BIG_CURVES = (
    ("Curve25519", (1 << 255) - 19, 486662, 1),
    ("Curve448", (1 << 448) - (1 << 224) - 1, 156326, 1),
)
SMALL_CURVES = (
    ("p1009_A1_B1", 1009, 1, 1),
    ("p1013_A3_B1", 1013, 3, 1),
    ("p1019_A5_B2", 1019, 5, 2),
    ("p1021_A4_B3", 1021, 4, 3),
    ("p1031_A5_B2", 1031, 5, 2),
)


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def is_probable_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        return min(y, p - y)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return min(r, p - r)


def coeffs(A, B, p):
    a4 = (27 * B * B * (3 - A * A)) % p
    a6 = (27 * B * B * B * A * (2 * A * A - 9)) % p
    return a4, a6


def map_point(P, A, B, p):
    if P is None:
        return None
    x, y = P
    X = (9 * B * x + 3 * A * B) % p
    Y = (27 * B * B * y) % p
    return (X, Y)


def inv_map_point(Q, A, B, p):
    if Q is None:
        return None
    X, Y = Q
    inv9B = pow((9 * B) % p, -1, p)
    inv27B2 = pow((27 * B * B) % p, -1, p)
    x = ((X - 3 * A * B) * inv9B) % p
    y = (Y * inv27B2) % p
    return (x, y)


def on_mont(P, A, B, p):
    if P is None:
        return True
    x, y = P
    return (B * y * y - (pow(x, 3, p) + A * x * x + x)) % p == 0


def on_short(P, a4, a6, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a4 * x + a6)) % p == 0


def mont_points(p, A, B):
    invB = pow(B, -1, p)
    pts = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + A * x * x + x) * invB % p
        if rhs == 0:
            pts.append((x, 0))
        else:
            y = sqrt_mod(rhs, p)
            if y is not None:
                ylo = min(y, p - y)
                pts.append((x, ylo))
                pts.append((x, p - ylo))
    return pts


def short_points(p, a4, a6):
    pts = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + a4 * x + a6) % p
        if rhs == 0:
            pts.append((x, 0))
        else:
            y = sqrt_mod(rhs, p)
            if y is not None:
                ylo = min(y, p - y)
                pts.append((x, ylo))
                pts.append((x, p - ylo))
    return pts


def find_big_points(p, A, B, need=5):
    invB = pow(B, -1, p)
    pts = []
    for x in range(0, 500):
        rhs = (pow(x, 3, p) + A * x * x + x) * invB % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0 and len(pts) < need:
            pts.append((x, p - y))
        if len(pts) >= need:
            break
    return pts


def check_curve(name, p, A, B, is_small):
    violations = 0
    p_ok = (is_prime_trial(p) if is_small else
            (is_probable_prime(p) and p > 3))
    nonsing_mont = ((A * A - 4) % p != 0 and B % p != 0)
    a4, a6 = coeffs(A, B, p)
    disc = (4 * pow(a4, 3, p) + 27 * a6 * a6) % p
    disc_rel = (disc - 531441 * pow(B, 6, p) * (4 - A * A)) % p
    j_rel = (1728 * (4 * pow(a4, 3, p)) * (A * A - 4) -
             256 * pow(A * A - 3, 3, p) * disc) % p
    disc_ok = (disc_rel == 0 and disc != 0 and nonsing_mont)
    j_rel_ok = (j_rel == 0)
    j_ok = False
    if disc != 0 and (A * A - 4) % p != 0:
        j_short = (1728 * 4 * pow(a4, 3, p) * pow(disc, -1, p)) % p
        j_mont = (256 * pow(A * A - 3, 3, p) *
                  pow((A * A - 4) % p, -1, p)) % p
        j_ok = (j_short == j_mont)
    if not (p_ok and nonsing_mont and disc_ok and j_rel_ok and j_ok):
        violations += 1

    if is_small:
        mp = mont_points(p, A, B)
        sp = short_points(p, a4, a6)
        mapped = set()
        forward_ok = True
        inverse_ok = True
        for P in mp:
            Q = map_point(P, A, B, p)
            mapped.add(Q)
            if not on_short(Q, a4, a6, p):
                forward_ok = False
                violations += 1
            back = inv_map_point(Q, A, B, p)
            if back != P:
                inverse_ok = False
                violations += 1
        bijection_ok = (len(mp) == len(sp) and len(mapped) == len(mp)
                        and mapped == set(sp))
        order_equal_ok = (len(mp) == len(sp))
        if not bijection_ok:
            violations += 1
        if not order_equal_ok:
            violations += 1
        return {
            "name": name,
            "p": p,
            "A": A,
            "B": B,
            "bits": p.bit_length(),
            "small": True,
            "points_tested": len(mp),
            "order_equal": len(mp) == len(sp),
            "disc_ok": disc_ok,
            "j_rel_ok": j_rel_ok,
            "j_ok": j_ok,
            "forward_ok": forward_ok,
            "inverse_ok": inverse_ok,
            "bijection_ok": bijection_ok,
            "ok": (violations == 0),
            "violations": violations,
        }

    pts = find_big_points(p, A, B)
    forward_ok = True
    inverse_ok = True
    mapped = set()
    for P in pts:
        if not on_mont(P, A, B, p):
            forward_ok = False
            violations += 1
        Q = map_point(P, A, B, p)
        mapped.add(Q)
        if not on_short(Q, a4, a6, p):
            forward_ok = False
            violations += 1
        if inv_map_point(Q, A, B, p) != P:
            inverse_ok = False
            violations += 1
    if len(mapped) != len(pts):
        forward_ok = False
        violations += 1
    return {
        "name": name,
        "p": p,
        "A": A,
        "B": B,
        "bits": p.bit_length(),
        "small": False,
        "points_tested": len(pts),
        "order_equal": None,
        "disc_ok": disc_ok,
        "j_rel_ok": j_rel_ok,
        "j_ok": j_ok,
        "forward_ok": forward_ok,
        "inverse_ok": inverse_ok,
        "bijection_ok": None,
        "ok": (violations == 0),
        "violations": violations,
    }


def main():
    t0 = time.perf_counter()
    results = []
    for name, p, A, B in BIG_CURVES:
        results.append(check_curve(name, p, A, B, False))
    for name, p, A, B in SMALL_CURVES:
        results.append(check_curve(name, p, A, B, True))

    violations = sum(r["violations"] for r in results)
    all_disc = all(r["disc_ok"] for r in results)
    all_j_rel = all(r["j_rel_ok"] for r in results)
    all_j_eq = all(r["j_ok"] for r in results)
    all_forward = all(r["forward_ok"] for r in results)
    all_inverse = all(r["inverse_ok"] for r in results)
    small_results = [r for r in results if r["small"]]
    all_small_bij = all(r["bijection_ok"] for r in small_results)
    all_small_order = all(r["order_equal"] for r in small_results)
    all_ok = all(r["ok"] for r in results) and violations == 0

    out = {
        "task": "T-8814",
        "curves_total": len(results),
        "small_curves_total": len(small_results),
        "big_curves_total": len(results) - len(small_results),
        "all_discriminant_relations_ok": all_disc,
        "all_j_relations_ok": all_j_rel,
        "all_j_invariants_equal_ok": all_j_eq,
        "all_forward_maps_ok": all_forward,
        "all_inverse_maps_ok": all_inverse,
        "all_small_bijections_ok": all_small_bij,
        "all_small_group_orders_equal_ok": all_small_order,
        "all_curves_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }
    for idx, r in enumerate(results):
        out.update({
            f"c{idx}_name": r["name"],
            f"c{idx}_p_hex": hex(r["p"]),
            f"c{idx}_a_hex": hex(r["A"]),
            f"c{idx}_b_hex": hex(r["B"]),
            f"c{idx}_bits": r["bits"],
            f"c{idx}_points_tested": r["points_tested"],
            f"c{idx}_disc_ok": r["disc_ok"],
            f"c{idx}_j_rel_ok": r["j_rel_ok"],
            f"c{idx}_j_ok": r["j_ok"],
            f"c{idx}_forward_ok": r["forward_ok"],
            f"c{idx}_inverse_ok": r["inverse_ok"],
            f"c{idx}_bijection_ok": (r["bijection_ok"]
                                     if r["bijection_ok"] is not None else True),
            f"c{idx}_order_equal": (r["order_equal"]
                                    if r["order_equal"] is not None else True),
            f"c{idx}_ok": r["ok"],
        })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| curve | p bits | A | B | points | disc | j-rel | j-eq | "
        "fwd | inv | bijection/order | ok |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---|---|---|---|---|---|---|",
        file=sys.stderr,
    )
    for r in results:
        bij = (str(r["bijection_ok"]) if r["small"] else "n/a")
        order = (str(r["order_equal"]) if r["small"] else "n/a")
        print(
            f"| {r['name']} | {r['bits']} | {r['A'] if r['bits'] < 30 else hex(r['A'])} | "
            f"{r['B']} | {r['points_tested']} | {r['disc_ok']} | "
            f"{r['j_rel_ok']} | {r['j_ok']} | {r['forward_ok']} | "
            f"{r['inverse_ok']} | {bij}/{order} | {r['ok']} |",
            file=sys.stderr,
        )
    print(
        f"Completed T-8814 verification in {elapsed:.3f}s; "
        f"curves={len(results)}, all_ok={all_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
