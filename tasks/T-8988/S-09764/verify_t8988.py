#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8988 (ECDLP.R386.H3):
Dual Velu 2-isogeny composition up to the (4x, 8y) isomorphism.

For five prime-field curves E : y^2 = x^3 + a*x + b with a rational root r
of the cubic, applies Velu's 2-isogeny at r and again at its dual root
r' = -2*r on E', verifying:
  - a'' = 16*a and b'' = 64*b;
  - d*(X_n + 2*r*d) = x^3 + a*x + b for all x in F_p;
  - X_n*(X_n + 2*r*d) + t'*d^2 = (x^2-a)^2 - 8*b*x for all x in F_p;
  - (phi_hat(phi(P)).x / 4, phi_hat(phi(P)).y / 8) == 2P on 100 seeded
    random non-kernel, non-2-torsion points per curve.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 8988
POINTS_PER_CURVE = 100
CURVES = (
    ("p1009_a3_r1", 1009, 3, 1),
    ("p1013_a1_r2", 1013, 1, 2),
    ("p1019_a2_r3", 1019, 2, 3),
    ("p1021_a5_r1", 1021, 5, 1),
    ("p1031_a4_r2", 1031, 4, 2),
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


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def velu_params(a, b, r, p):
    t = (3 * r * r + a) % p
    ap = (a - 5 * t) % p
    bp = (b - 7 * r * t) % p
    return t, ap, bp


def velu_map(P, a, r, p):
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


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    out = {
        "task": "T-8988",
        "theorem": "ECDLP.R386.H3",
        "seed": SEED,
        "curves_total": len(CURVES),
        "points_per_curve_required": POINTS_PER_CURVE,
        "total_points_checked": 0,
        "all_prime_ok": True,
        "all_root_ok": True,
        "all_nonsingular_ok": True,
        "all_a2_eq_16a_ok": True,
        "all_b2_eq_64b_ok": True,
        "all_denominator_identity_ok": True,
        "all_numerator_identity_ok": True,
        "all_first_images_on_curve_ok": True,
        "all_second_images_on_curve_ok": True,
        "all_composition_x_ok": True,
        "all_composition_y_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| curve | p | a | r | a'' | b'' | 100 points x/y | denom | numer | ok |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---|---|---|---|", file=sys.stderr)
    total_points = 0
    for idx, (name, p, a, r) in enumerate(CURVES):
        r %= p
        b = (-(pow(r, 3, p) + a * r)) % p
        prime_ok = is_prime(p)
        root_ok = (pow(r, 3, p) + a * r + b) % p == 0
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        nonsing_ok = disc != 0
        if not prime_ok:
            out["all_prime_ok"] = False
            violations += 1
        if not root_ok:
            out["all_root_ok"] = False
            violations += 1
        if not nonsing_ok:
            out["all_nonsingular_ok"] = False
            violations += 1

        t, ap, bp = velu_params(a, b, r, p)
        rp = (-2 * r) % p
        tp, ap2, bp2 = velu_params(ap, bp, rp, p)
        a2_ok = (ap2 == (16 * a) % p)
        b2_ok = (bp2 == (64 * b) % p)
        if not a2_ok:
            out["all_a2_eq_16a_ok"] = False
            violations += 1
        if not b2_ok:
            out["all_b2_eq_64b_ok"] = False
            violations += 1

        denom_ident_ok = True
        numer_ident_ok = True
        for x in range(p):
            d = (x - r) % p
            Xn = (x * d + t) % p
            D2 = (Xn + 2 * r * d) % p
            denom_ok = (d * D2) % p == (pow(x, 3, p) + a * x + b) % p
            nume = (Xn * D2 + tp * d * d) % p
            exp_nume = (pow(x * x - a, 2, p) - 8 * b * x) % p
            if not denom_ok:
                denom_ident_ok = False
                violations += 1
            if nume != exp_nume:
                numer_ident_ok = False
                violations += 1
        if not denom_ident_ok:
            out["all_denominator_identity_ok"] = False
        if not numer_ident_ok:
            out["all_numerator_identity_ok"] = False

        # Kernel annihilation at both kernels.
        ker1_ok = velu_map((r, 0), a, r, p) is None
        ker2_ok = velu_map((rp, 0), ap, rp, p) is None
        if not (ker1_ok and ker2_ok):
            violations += 1

        inv4 = pow(4, -1, p)
        inv8 = pow(8, -1, p)
        checked = 0
        x_ok = 0
        y_ok = 0
        img1_ok = 0
        img2_ok = 0
        while checked < POINTS_PER_CURVE:
            x = rng.randrange(p)
            rhs = (pow(x, 3, p) + a * x + b) % p
            y = sqrt_mod(rhs, p)
            if y is None:
                continue
            if y != 0 and rng.getrandbits(1):
                y = p - y
            P = (x, y)
            if x == r:
                continue
            P2 = ec_add(P, P, p, a)
            if P2 is None:
                continue
            Q = velu_map(P, a, r, p)
            if Q is None:
                violations += 1
                continue
            R = velu_map(Q, ap, rp, p)
            if R is None:
                violations += 1
                continue
            checked += 1
            if on_curve(Q, p, ap, bp):
                img1_ok += 1
            else:
                violations += 1
            if on_curve(R, p, ap2, bp2):
                img2_ok += 1
            else:
                violations += 1
            if R[0] * inv4 % p == P2[0]:
                x_ok += 1
            else:
                violations += 1
            if R[1] * inv8 % p == P2[1]:
                y_ok += 1
            else:
                violations += 1

        comp_x_ok = (x_ok == checked)
        comp_y_ok = (y_ok == checked)
        if not comp_x_ok:
            out["all_composition_x_ok"] = False
        if not comp_y_ok:
            out["all_composition_y_ok"] = False
        if img1_ok != checked:
            out["all_first_images_on_curve_ok"] = False
        if img2_ok != checked:
            out["all_second_images_on_curve_ok"] = False
        total_points += checked
        ok_curve = (
            prime_ok and root_ok and nonsing_ok and a2_ok and b2_ok
            and denom_ident_ok and numer_ident_ok and ker1_ok and ker2_ok
            and checked == POINTS_PER_CURVE and comp_x_ok and comp_y_ok
            and img1_ok == checked and img2_ok == checked
        )
        out.update({
            f"c{idx}_name": name,
            f"c{idx}_p": p,
            f"c{idx}_a": a,
            f"c{idx}_b": b,
            f"c{idx}_r": r,
            f"c{idx}_t": t,
            f"c{idx}_ap": ap,
            f"c{idx}_bp": bp,
            f"c{idx}_rp": rp,
            f"c{idx}_tp": tp,
            f"c{idx}_ap2": ap2,
            f"c{idx}_bp2": bp2,
            f"c{idx}_a2_ok": a2_ok,
            f"c{idx}_b2_ok": b2_ok,
            f"c{idx}_denom_ok": denom_ident_ok,
            f"c{idx}_numer_ok": numer_ident_ok,
            f"c{idx}_ker_ok": ker1_ok and ker2_ok,
            f"c{idx}_checked": checked,
            f"c{idx}_x_ok": x_ok,
            f"c{idx}_y_ok": y_ok,
            f"c{idx}_img1_ok": img1_ok,
            f"c{idx}_img2_ok": img2_ok,
            f"c{idx}_ok": ok_curve,
        })
        print(
            f"| {name} | {p} | {a} | {r} | {ap2} | {bp2} | "
            f"{x_ok}/{y_ok} of {checked} | {denom_ident_ok} | "
            f"{numer_ident_ok} | {ok_curve} |", file=sys.stderr)

    out["total_points_checked"] = total_points
    ok = (
        violations == 0
        and all(out[f"c{i}_ok"] for i in range(len(CURVES)))
        and len(CURVES) == 5
        and total_points == 5 * POINTS_PER_CURVE
    )
    out.update({"violations": violations, "ok": ok})
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8988 verification in {elapsed:.3f}s; "
        f"curves={len(CURVES)}, points={total_points}, ok={ok}, "
        f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
