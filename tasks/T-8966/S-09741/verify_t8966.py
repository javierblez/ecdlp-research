#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8966 (ECDLP.R384.H3):
RCB Algorithm 3 projective negation equivariance and infinity stability.

Verifies over five small prime-field curves and NIST P-256 that
rcbDbl(a,b,X,-Y,Z) = (-X3, Y3, -Z3) and rcbDbl(a,b,0,1,0) = (0,1,0),
that projective curve preservation and affine doubling agreement hold,
and that branchless Y = 0 (2-torsion) outputs have X3 = 0, Z3 = 0.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SMALL_CURVES = (
    ("p1009_a1", 1009, 1, 1007),
    ("p1013_a2", 1013, 2, 1010),
    ("p1019_a3", 1019, 3, 1015),
    ("p1021_a4", 1021, 4, 1016),
    ("p1031_a5", 1031, 5, 1025),
)
P256_P = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
P256_A = (P256_P - 3) % P256_P
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
SEED = 8966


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


def rcb_dbl(a, b, X, Y, Z, p):
    X %= p
    Y %= p
    Z %= p
    b3 = (3 * b) % p
    t0 = X * X % p
    t1 = Y * Y % p
    t2 = Z * Z % p
    t3 = (2 * X * Y) % p
    Z3a = (2 * X * Z) % p
    X3a = (a * Z3a) % p
    Y3a = (b3 * t2 + X3a) % p
    X3b = (t1 - Y3a) % p
    Y3b = (t1 + Y3a) % p
    Y3c = (X3b * Y3b) % p
    X3c = (t3 * X3b) % p
    Z3b = (b3 * Z3a) % p
    t2a = (a * t2) % p
    t3a = (a * (t0 - t2a) + Z3b) % p
    Y3 = (Y3c + (3 * t0 + t2a) * t3a) % p
    t0a = (2 * Y * Z) % p
    X3 = (X3c - t0a * t3a) % p
    Z3 = (4 * t0a * t1) % p
    return (X3, Y3, Z3)


def proj_on_curve(X, Y, Z, p, a, b):
    return (Y * Y * Z - (pow(X, 3, p) + a * X * Z * Z + b * pow(Z, 3, p))) % p == 0


def proj_to_aff(X, Y, Z, p):
    if Z % p == 0:
        return None
    zi = pow(Z, -1, p)
    return (X * zi % p, Y * zi % p)


def aff_double(Pt, p, a):
    if Pt is None:
        return None
    x, y = Pt
    if y % p == 0:
        return None
    lam = (3 * x * x + a) * pow((2 * y) % p, -1, p) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return (x2, y2)


def aff_points(p, a, b):
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        if y == 0:
            pts.append((x, 0))
        else:
            ylo = min(y, p - y)
            pts.append((x, ylo))
            pts.append((x, p - ylo))
    return pts


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    results = []

    all_specs = [(name, p, a, b, True) for name, p, a, b in SMALL_CURVES]
    all_specs.append(("NIST_P256", P256_P, P256_A, P256_B, False))

    for idx, (name, p, a, b, is_small) in enumerate(all_specs):
        p_ok = is_prime_trial(p) if is_small else (
            p == (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1)
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        nonsing = disc != 0
        inf = rcb_dbl(a, b, 0, 1, 0, p)
        infinity_ok = (inf == (0, 1, 0))
        if not (p_ok and nonsing and infinity_ok):
            violations += 1

        if is_small:
            pts = aff_points(p, a, b)
        else:
            # P-256 deterministic points: generator plus 20 random on-curve points.
            pts = [(P256_GX, P256_GY)]
            tries = 0
            while len(pts) < 21 and tries < 1000:
                tries += 1
                x = rng.randrange(p)
                rhs = (pow(x, 3, p) + a * x + b) % p
                y = sqrt_mod(rhs, p)
                if y is not None:
                    if y != 0 and rng.getrandbits(1):
                        y = p - y
                    pts.append((x, y))

        neg_total = 0
        neg_ok = 0
        curve_ok_count = 0
        affine_ok_count = 0
        two_torsion_found = 0
        two_torsion_ok = 0

        for (x, y) in pts:
            if (y * y - (pow(x, 3, p) + a * x + b)) % p != 0:
                violations += 1
                continue
            P3 = rcb_dbl(a, b, x, y, 1, p)
            P3neg = rcb_dbl(a, b, x, (-y) % p, 1, p)
            expected_neg = ((-P3[0]) % p, P3[1], (-P3[2]) % p)
            neg_total += 1
            if P3neg == expected_neg:
                neg_ok += 1
            else:
                violations += 1
            if proj_on_curve(P3[0], P3[1], P3[2], p, a, b):
                curve_ok_count += 1
            else:
                violations += 1
            got_aff = proj_to_aff(P3[0], P3[1], P3[2], p)
            exp_aff = aff_double((x, y), p, a)
            if got_aff == exp_aff:
                affine_ok_count += 1
            else:
                violations += 1
            if y % p == 0:
                two_torsion_found += 1
                if P3[0] == 0 and P3[2] == 0 and P3[1] % p != 0:
                    two_torsion_ok += 1
                else:
                    violations += 1

        # Extra projective negation checks on random triples (not necessarily on curve).
        proj_neg_total = 0
        proj_neg_ok = 0
        zero_y_total = 0
        zero_y_ok = 0
        for _ in range(30):
            X = rng.randrange(p)
            Y = rng.randrange(p)
            Z = rng.randrange(p)
            P3 = rcb_dbl(a, b, X, Y, Z, p)
            P3neg = rcb_dbl(a, b, X, (-Y) % p, Z, p)
            proj_neg_total += 1
            if P3neg == ((-P3[0]) % p, P3[1], (-P3[2]) % p):
                proj_neg_ok += 1
            else:
                violations += 1
            P0 = rcb_dbl(a, b, X, 0, Z, p)
            zero_y_total += 1
            if P0[0] == 0 and P0[2] == 0:
                zero_y_ok += 1
            else:
                violations += 1

        ok_curve = (
            p_ok and nonsing and infinity_ok
            and neg_ok == neg_total
            and proj_neg_ok == proj_neg_total
            and curve_ok_count == len(pts)
            and affine_ok_count == len(pts)
            and zero_y_ok == zero_y_total
            and (not is_small or two_torsion_found > 0)
            and two_torsion_ok == two_torsion_found
        )
        if not ok_curve:
            violations += 1
        results.append({
            "name": name,
            "p_bits": p.bit_length(),
            "points": len(pts),
            "neg_total": neg_total + proj_neg_total,
            "neg_ok": neg_ok + proj_neg_ok,
            "infinity_ok": infinity_ok,
            "two_torsion_found": two_torsion_found,
            "two_torsion_ok": two_torsion_ok,
            "affine_ok": affine_ok_count,
            "curve_ok": curve_ok_count,
            "zero_y_total": zero_y_total,
            "zero_y_ok": zero_y_ok,
            "ok": ok_curve,
        })
        print(
            f"| {name} | {p.bit_length()} | {len(pts)} | "
            f"{neg_ok + proj_neg_ok}/{neg_total + proj_neg_total} | "
            f"{infinity_ok} | {two_torsion_ok}/{two_torsion_found} | "
            f"{affine_ok_count}/{len(pts)} | {ok_curve} |",
            file=sys.stderr,
        )

    all_ok = all(r["ok"] for r in results) and violations == 0
    out = {
        "task": "T-8966",
        "theorem": "ECDLP.R384.H3",
        "seed": SEED,
        "curves_total": len(results),
        "small_curves_total": len(SMALL_CURVES),
        "all_negation_equivariance_ok": all(
            r["neg_ok"] == r["neg_total"] for r in results),
        "all_infinity_fixed_ok": all(r["infinity_ok"] for r in results),
        "all_two_torsion_ok": all(
            r["two_torsion_ok"] == r["two_torsion_found"] for r in results),
        "all_zero_y_branchless_ok": all(
            r["zero_y_ok"] == r["zero_y_total"] for r in results),
        "all_affine_doubling_ok": all(
            r["affine_ok"] == r["points"] for r in results),
        "all_curves_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }
    for idx, r in enumerate(results):
        out.update({
            f"c{idx}_name": r["name"],
            f"c{idx}_p_bits": r["p_bits"],
            f"c{idx}_points": r["points"],
            f"c{idx}_neg_ok": r["neg_ok"],
            f"c{idx}_neg_total": r["neg_total"],
            f"c{idx}_infinity_ok": r["infinity_ok"],
            f"c{idx}_two_torsion_ok": r["two_torsion_ok"],
            f"c{idx}_two_torsion_found": r["two_torsion_found"],
            f"c{idx}_affine_ok": r["affine_ok"],
            f"c{idx}_curve_ok": r["curve_ok"],
            f"c{idx}_zero_y_ok": r["zero_y_ok"],
            f"c{idx}_zero_y_total": r["zero_y_total"],
            f"c{idx}_ok": r["ok"],
        })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| curve | p bits | points | negation | infinity | 2-torsion | "
        "affine double | ok |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---|---|---|---|", file=sys.stderr)
    # Table already printed per row above (kept concise for logs).
    print(
        f"Completed T-8966 verification in {elapsed:.3f}s; "
        f"curves={len(results)}, all_ok={all_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
