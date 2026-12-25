#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8987 (ECDLP.R386.H2):
Velu 2-isogeny discriminant reciprocity and dual 2-torsion on ten
prime-field curves.

For E : y^2 = x^3 + a*x + b over F_p with root r of x^3+a*x+b, sets
t = 3*r^2 + a, a' = a - 5*t, b' = b - 7*r*t and verifies
  4*a^3 + 27*b^2 = t^2*(3*r^2 + 4*a),
  4*a'^3 + 27*b'^2 = -16*t*(3*r^2 + 4*a)^2,
  (-2*r, 0) lies in E'[2],
and exact group-order equality #E'(F_p) = #E(F_p) (Tate's isogeny theorem)
by Legendre point counting.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import sys
import time

CURVES = (
    ("c0", 1009, 3, 1),
    ("c1", 1013, 1, 2),
    ("c2", 1019, 2, 3),
    ("c3", 1021, 5, 1),
    ("c4", 1031, 4, 2),
    ("c5", 1033, 3, 4),
    ("c6", 1039, 1, 5),
    ("c7", 1049, 2, 6),
    ("c8", 1051, 5, 2),
    ("c9", 1061, 4, 3),
)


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


def point_count(p, a, b):
    total = p + 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs != 0:
            total += 1 if pow(rhs, exp, p) == 1 else -1
    return total


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8987",
        "theorem": "ECDLP.R386.H2",
        "curves_total": len(CURVES),
        "all_prime_ok": True,
        "all_root_ok": True,
        "all_nonsingular_ok": True,
        "all_source_disc_factor_ok": True,
        "all_codom_disc_reciprocity_ok": True,
        "all_dual_is_2torsion_ok": True,
        "all_orders_equal_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| idx | p | a | r | t | a' | b' | disc src | disc codom | (-2r,0) order2 | #E | #E' | ok |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---:|---:|---|---|---|---:|---:|---|",
        file=sys.stderr,
    )
    for idx, (name, p, a, r) in enumerate(CURVES):
        r %= p
        b = (-(pow(r, 3, p) + a * r)) % p
        prime_ok = is_prime(p)
        root_ok = (pow(r, 3, p) + a * r + b) % p == 0
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        nonsing_ok = disc != 0
        t = (3 * r * r + a) % p
        ap = (a - 5 * t) % p
        bp = (b - 7 * r * t) % p
        discp = (4 * pow(ap, 3, p) + 27 * bp * bp) % p
        s = (3 * r * r + 4 * a) % p
        src_factor_ok = (disc == (t * t * s) % p)
        cod_recip_ok = (
            discp == (-16 * t * s * s) % p and discp != 0
        )
        Q = ((-2 * r) % p, 0)
        dual_on_curve = (
            (Q[1] * Q[1] - (pow(Q[0], 3, p) + ap * Q[0] + bp)) % p == 0
        )
        dual_order2 = (dual_on_curve and ec_add(Q, Q, p, ap) is None)
        order = point_count(p, a, b)
        order_p = point_count(p, ap, bp)
        orders_ok = (order == order_p)

        if not prime_ok:
            out["all_prime_ok"] = False
            violations += 1
        if not root_ok:
            out["all_root_ok"] = False
            violations += 1
        if not nonsing_ok:
            out["all_nonsingular_ok"] = False
            violations += 1
        if not src_factor_ok:
            out["all_source_disc_factor_ok"] = False
            violations += 1
        if not cod_recip_ok:
            out["all_codom_disc_reciprocity_ok"] = False
            violations += 1
        if not dual_order2:
            out["all_dual_is_2torsion_ok"] = False
            violations += 1
        if not orders_ok:
            out["all_orders_equal_ok"] = False
            violations += 1

        ok_curve = (
            prime_ok and root_ok and nonsing_ok and src_factor_ok
            and cod_recip_ok and dual_order2 and orders_ok
        )
        out.update({
            f"p{idx}": p,
            f"a{idx}": a,
            f"b{idx}": b,
            f"r{idx}": r,
            f"t{idx}": t,
            f"ap{idx}": ap,
            f"bp{idx}": bp,
            f"disc{idx}": disc,
            f"discp{idx}": discp,
            f"order{idx}": order,
            f"order_p{idx}": order_p,
            f"src_factor_ok{idx}": src_factor_ok,
            f"cod_recip_ok{idx}": cod_recip_ok,
            f"dual_order2_ok{idx}": dual_order2,
            f"orders_equal_ok{idx}": orders_ok,
            f"ok{idx}": ok_curve,
        })
        print(
            f"| {idx} | {p} | {a} | {r} | {t} | {ap} | {bp} | "
            f"{src_factor_ok} | {cod_recip_ok} | {dual_order2} | "
            f"{order} | {order_p} | {ok_curve} |", file=sys.stderr)

    all_per_curve = all(
        out[f"ok{i}"] for i in range(len(CURVES))
    )
    ok = (violations == 0 and all_per_curve and len(CURVES) == 10)
    out.update({"violations": violations, "ok": ok})
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8987 verification in {elapsed:.3f}s; "
        f"curves={len(CURVES)}, ok={ok}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
