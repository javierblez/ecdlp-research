#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8986 (ECDLP.R386.H1):
General Velu 2-isogeny curve preservation, kernel annihilation, and
homomorphism law on five prime-field curves.

For E : y^2 = x^3 + a*x + b over F_p with a rational root r of x^3+a*x+b,
uses t = 3*r^2 + a, a' = a - 5*t, b' = b - 7*r*t and the Velu map
    X_n = x*(x-r) + t,  Y_n = y*((x-r)^2 - t),
    x' = X_n/(x-r),     y' = Y_n/(x-r)^2  (phi(r,0)=O).
Checks all points, exact 2-point kernel, cleared curve identity, image on
E', equal group orders, and phi(P+Q)=phi(P)+phi(Q) on all ordered pairs.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import sys
import time

CURVES = (
    ("p101_a3_r1", 101, 3, 1),
    ("p103_a1_r2", 103, 1, 2),
    ("p107_a2_r3", 107, 2, 3),
    ("p109_a5_r1", 109, 5, 1),
    ("p113_a4_r2", 113, 4, 2),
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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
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
    while legendre(z, p) != -1:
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


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def enumerate_points(p, a, b):
    pts = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        ylo = min(y, p - y)
        pts.append((x, ylo))
        if ylo != 0:
            pts.append((x, p - ylo))
    return pts


def velu_params(a, b, r, p):
    t = (3 * r * r + a) % p
    ap = (a - 5 * t) % p
    bp = (b - 7 * r * t) % p
    return t, ap, bp


def velu_phi(P, a, r, p):
    if P is None:
        return None
    x, y = P
    d = (x - r) % p
    if d == 0:
        return None
    t = (3 * r * r + a) % p
    inv_d = pow(d, -1, p)
    X = (x + t * inv_d) % p
    Y = y * ((d * d - t) % p) % p * (inv_d * inv_d % p) % p
    return (X, Y)


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def main():
    t0 = time.perf_counter()
    violations = 0
    total_points = 0
    total_pairs = 0
    all_checks = []

    out = {
        "task": "T-8986",
        "theorem": "ECDLP.R386.H1",
        "curves_total": len(CURVES),
        "total_points": 0,
        "total_pairs": 0,
        "all_prime_ok": True,
        "all_root_ok": True,
        "all_nonsingular_ok": True,
        "all_orders_equal_ok": True,
        "all_cleared_identity_ok": True,
        "all_image_on_codomain_ok": True,
        "all_kernel_exact_ok": True,
        "all_kernel_annihilation_ok": True,
        "all_homomorphism_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| curve | p | a | b | r | t | a' | b' | #E=#E' | ker | pairs | hom ok | ok |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )

    for idx, (name, p, a, r) in enumerate(CURVES):
        r %= p
        b = (-(r ** 3 + a * r)) % p
        prime_ok = is_prime(p)
        root_ok = (pow(r, 3, p) + a * r + b) % p == 0
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        nonsing_ok = disc != 0
        t, ap, bp = velu_params(a, b, r, p)
        discp = (4 * pow(ap, 3, p) + 27 * bp * bp) % p
        if discp == 0:
            violations += 1
            nonsing_ok = False
        if not prime_ok:
            out["all_prime_ok"] = False
            violations += 1
        if not root_ok:
            out["all_root_ok"] = False
            violations += 1
        if not nonsing_ok:
            out["all_nonsingular_ok"] = False
            violations += 1

        pts = enumerate_points(p, a, b)
        pts_cod = enumerate_points(p, ap, bp)
        order = len(pts)
        order_cod = len(pts_cod)
        orders_ok = (order == order_cod)
        if not orders_ok:
            out["all_orders_equal_ok"] = False
            violations += 1

        cleared_ok = True
        image_ok = True
        kernel = {None}
        for P in pts:
            if P is None:
                continue
            x, y = P
            d = (x - r) % p
            Xn = (x * d + t) % p
            Yn = (y * ((d * d - t) % p)) % p
            lhs = (Yn * Yn) % p
            rhs = (d * (pow(Xn, 3, p) + ap * Xn * d * d + bp * d * d * d)) % p
            if lhs != rhs:
                cleared_ok = False
                violations += 1
            Q = velu_phi(P, a, r, p)
            if Q is None:
                kernel.add(P)
            elif not on_curve(Q, p, ap, bp):
                image_ok = False
                violations += 1
        if not cleared_ok:
            out["all_cleared_identity_ok"] = False
        if not image_ok:
            out["all_image_on_codomain_ok"] = False

        expected_kernel = {None, (r, 0)}
        kernel_exact_ok = (kernel == expected_kernel)
        if not kernel_exact_ok:
            out["all_kernel_exact_ok"] = False
            violations += 1
        Pk = (r, 0)
        kernel_ann_ok = (
            velu_phi(Pk, a, r, p) is None
            and ec_add(Pk, Pk, p, a) is None
            and on_curve(Pk, p, a, b)
        )
        if not kernel_ann_ok:
            out["all_kernel_annihilation_ok"] = False
            violations += 1

        hom_pairs = 0
        hom_ok = 0
        for P in pts:
            for Q in pts:
                hom_pairs += 1
                L = velu_phi(ec_add(P, Q, p, a), a, r, p)
                R = ec_add(velu_phi(P, a, r, p),
                           velu_phi(Q, a, r, p), p, ap)
                if L == R:
                    hom_ok += 1
                else:
                    violations += 1
        hom_all_ok = (hom_ok == hom_pairs)
        if not hom_all_ok:
            out["all_homomorphism_ok"] = False

        total_points += order
        total_pairs += hom_pairs
        ok_curve = (
            prime_ok and root_ok and nonsing_ok and orders_ok
            and cleared_ok and image_ok and kernel_exact_ok
            and kernel_ann_ok and hom_all_ok
        )
        all_checks.append(ok_curve)
        out.update({
            f"c{idx}_name": name,
            f"c{idx}_p": p,
            f"c{idx}_a": a,
            f"c{idx}_b": b,
            f"c{idx}_r": r,
            f"c{idx}_t": t,
            f"c{idx}_ap": ap,
            f"c{idx}_bp": bp,
            f"c{idx}_order": order,
            f"c{idx}_order_cod": order_cod,
            f"c{idx}_points": order,
            f"c{idx}_kernel_size": len(kernel),
            f"c{idx}_cleared_ok": cleared_ok,
            f"c{idx}_image_ok": image_ok,
            f"c{idx}_kernel_ok": kernel_exact_ok and kernel_ann_ok,
            f"c{idx}_hom_pairs": hom_pairs,
            f"c{idx}_hom_ok": hom_ok,
            f"c{idx}_ok": ok_curve,
        })
        print(
            f"| {name} | {p} | {a} | {b} | {r} | {t} | {ap} | {bp} | "
            f"{order}/{order_cod} | {len(kernel)} | {hom_ok}/{hom_pairs} | "
            f"{ok_curve} |", file=sys.stderr)

    out["total_points"] = total_points
    out["total_pairs"] = total_pairs
    ok = (violations == 0 and all(all_checks) and len(CURVES) == 5
          and total_points > 0 and total_pairs > 0)
    out.update({
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8986 verification in {elapsed:.3f}s; "
        f"curves={len(CURVES)}, points={total_points}, pairs={total_pairs}, "
        f"ok={ok}, violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
