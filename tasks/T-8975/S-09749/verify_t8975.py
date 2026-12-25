#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8975 (ECDLP.R385.H1):
HWCD unified extended addition add-2008-hwcd.

Verifies over prime-field twisted Edwards curves a x^2 + y^2 = 1 + d x^2 y^2
with extended coordinates (X:Y:Z:T), X*Y = Z*T, that
add-2008-hwcd preserves the Segre invariant X3*Y3 = Z3*T3, preserves the
curve a*X3^2 + Y3^2 = Z3^2 + d*T3^2, and is commutative and associative.

Exhaustively enumerates all affine points of five small prime-field twisted
Edwards curves (all pairs and all ordered triples) and tests Ed25519 on
deterministic lifted points (sampled pairs and triples).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 8975
SMALL_CURVES = (
    ("p17_a1_d5", 17, 1, 5),
    ("p19_a1_d3", 19, 1, 3),
    ("p23_a4_d5", 23, 4, 5),
    ("p31_a1_d6", 31, 1, 6),
    ("p29_a4_d2", 29, 4, 2),
)
ED25519_P = (1 << 255) - 19
ED25519_A = ED25519_P - 1  # a = -1 mod p
ED25519_D = (-121665 * pow(121666, -1, ED25519_P)) % ED25519_P
ED25519_SAMPLES = 100
ED25519_TRIPLES = 2000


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
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return min(r, p - r)


def hwcd_add(a, d, P, Q, p):
    """Generic add-2008-hwcd: P=(X1,Y1,Z1,T1), Q=(X2,Y2,Z2,T2)."""
    X1, Y1, Z1, T1 = P
    X2, Y2, Z2, T2 = Q
    A = X1 * X2 % p
    B = Y1 * Y2 % p
    C = d * T1 % p * T2 % p
    D = Z1 * Z2 % p
    E = ((X1 + Y1) * (X2 + Y2) - A - B) % p
    F = (D - C) % p
    G = (D + C) % p
    H = (B - a * A) % p
    return (E * F % p, G * H % p, F * G % p, E * H % p)


def on_ext(P, a, d, p):
    X, Y, Z, T = P
    segre = (X * Y - Z * T) % p == 0
    curve = (a * X * X + Y * Y - Z * Z - d * T * T) % p == 0
    return segre and curve


def proj_eq(P, Q, p):
    X1, Y1, Z1, T1 = P
    X2, Y2, Z2, T2 = Q
    return (X1 * Z2 - X2 * Z1) % p == 0 and \
           (Y1 * Z2 - Y2 * Z1) % p == 0 and \
           (T1 * Z2 - T2 * Z1) % p == 0 and \
           (Z1 * Z2) % p != 0


def affine_point(x, y, p):
    return (x % p, y % p, 1, x * y % p)


def aff_add_formula(P, Q, a, d, p):
    x1, y1 = P
    x2, y2 = Q
    den_x = (1 + d * x1 * y1 * x2 * y2) % p
    den_y = (1 - d * x1 * y1 * x2 * y2) % p
    if den_x == 0 or den_y == 0:
        return None
    x3 = (x1 * y2 + y1 * x2) * pow(den_x, -1, p) % p
    y3 = (y1 * y2 - a * x1 * x2) * pow(den_y, -1, p) % p
    return (x3, y3)


def enumerate_affine_points(p, a, d):
    pts = []
    for x in range(p):
        den = (1 - d * x * x) % p
        if den == 0:
            continue
        y2 = (1 - a * x * x) % p * pow(den, -1, p) % p
        y = sqrt_mod(y2, p)
        if y is None:
            continue
        ylo = min(y, p - y)
        pts.append((x, ylo))
        if ylo != 0:
            pts.append((x, p - ylo))
    return pts


def check_small_curve(name, p, a, d):
    t0 = time.perf_counter()
    violations = 0
    aff_pts = enumerate_affine_points(p, a, d)
    aff_set = set(aff_pts)
    ext_pts = [affine_point(x, y, p) for x, y in aff_pts]
    n = len(ext_pts)
    segre_ok = 0
    curve_ok = 0
    closure_ok = 0
    affine_match_ok = 0
    comm_ok = 0
    total_pairs = n * n
    for P in ext_pts:
        for Q in ext_pts:
            R = hwcd_add(a, d, P, Q, p)
            if (R[0] * R[1] - R[2] * R[3]) % p == 0:
                segre_ok += 1
            else:
                violations += 1
            if (a * R[0] * R[0] + R[1] * R[1] -
                    R[2] * R[2] - d * R[3] * R[3]) % p == 0:
                curve_ok += 1
            else:
                violations += 1
            if R[2] % p != 0:
                x3 = R[0] * pow(R[2], -1, p) % p
                y3 = R[1] * pow(R[2], -1, p) % p
                if (x3, y3) in aff_set:
                    closure_ok += 1
                else:
                    violations += 1
                exp = aff_add_formula((P[0], P[1]), (Q[0], Q[1]), a, d, p)
                if exp == (x3, y3):
                    affine_match_ok += 1
                else:
                    violations += 1
            else:
                violations += 1
            if R == hwcd_add(a, d, Q, P, p):
                comm_ok += 1
            else:
                violations += 1

    assoc_ok = 0
    total_triples = n * n * n
    for P in ext_pts:
        for Q in ext_pts:
            PQ = hwcd_add(a, d, P, Q, p)
            for R in ext_pts:
                left = hwcd_add(a, d, PQ, R, p)
                QR = hwcd_add(a, d, Q, R, p)
                right = hwcd_add(a, d, P, QR, p)
                if proj_eq(left, right, p):
                    assoc_ok += 1
                else:
                    violations += 1

    elapsed = time.perf_counter() - t0
    ok = (
        violations == 0
        and n > 0
        and segre_ok == total_pairs
        and curve_ok == total_pairs
        and closure_ok == total_pairs
        and affine_match_ok == total_pairs
        and comm_ok == total_pairs
        and assoc_ok == total_triples
    )
    return {
        "name": name, "p": p, "a": a, "d": d, "points": n,
        "pairs": total_pairs, "triples": total_triples,
        "segre_ok": segre_ok, "curve_ok": curve_ok,
        "closure_ok": closure_ok, "affine_match_ok": affine_match_ok,
        "comm_ok": comm_ok, "assoc_ok": assoc_ok,
        "violations": violations, "ok": ok, "elapsed": elapsed,
    }


def sample_ed25519_points(rng, count):
    pts = []
    seen = set()
    # Include identity, order-2, and standard RFC 8032 base point.
    base_x = 15112221349535400772501151409588531511454012693041857206046113283949847762202
    base_y = 46316835694926478169428394003475163141307993866256225615783033603165251855960
    for x, y in ((0, 1), (0, ED25519_P - 1), (base_x, base_y)):
        if (x, y) not in seen and on_ext(affine_point(x, y, ED25519_P),
                                        ED25519_A, ED25519_D, ED25519_P):
            seen.add((x, y))
            pts.append(affine_point(x, y, ED25519_P))
    while len(pts) < count:
        x = rng.randrange(ED25519_P)
        den = (1 - ED25519_D * x * x) % ED25519_P
        if den == 0:
            continue
        rhs = (1 - ED25519_A * x * x) % ED25519_P * pow(den, -1, ED25519_P) % ED25519_P
        y = sqrt_mod(rhs, ED25519_P)
        if y is None:
            continue
        if (x, y) in seen:
            continue
        seen.add((x, y))
        pts.append(affine_point(x, y, ED25519_P))
    return pts


def check_ed25519(rng):
    t0 = time.perf_counter()
    p = ED25519_P
    a = ED25519_A
    d = ED25519_D
    pts = sample_ed25519_points(rng, ED25519_SAMPLES)
    n = len(pts)
    violations = 0
    on_curve_ok = 0
    for P in pts:
        if on_ext(P, a, d, p):
            on_curve_ok += 1
        else:
            violations += 1
    pair_total = n * n
    segre_ok = 0
    curve_ok = 0
    comm_ok = 0
    affine_match_ok = 0
    for P in pts:
        for Q in pts:
            R = hwcd_add(a, d, P, Q, p)
            if (R[0] * R[1] - R[2] * R[3]) % p == 0:
                segre_ok += 1
            else:
                violations += 1
            if (a * R[0] * R[0] + R[1] * R[1] -
                    R[2] * R[2] - d * R[3] * R[3]) % p == 0:
                curve_ok += 1
            else:
                violations += 1
            if R == hwcd_add(a, d, Q, P, p):
                comm_ok += 1
            else:
                violations += 1
            exp = aff_add_formula((P[0] * pow(P[2], -1, p) % p,
                                   P[1] * pow(P[2], -1, p) % p),
                                  (Q[0] * pow(Q[2], -1, p) % p,
                                   Q[1] * pow(Q[2], -1, p) % p), a, d, p)
            if R[2] % p != 0:
                got = (R[0] * pow(R[2], -1, p) % p,
                       R[1] * pow(R[2], -1, p) % p)
                if got == exp:
                    affine_match_ok += 1
                else:
                    violations += 1
            else:
                violations += 1

    # Sample associativity triples; reuse small subset for speed.
    assoc_total = ED25519_TRIPLES
    assoc_ok = 0
    for _ in range(assoc_total):
        P = rng.choice(pts)
        Q = rng.choice(pts)
        R = rng.choice(pts)
        left = hwcd_add(a, d, hwcd_add(a, d, P, Q, p), R, p)
        right = hwcd_add(a, d, P, hwcd_add(a, d, Q, R, p), p)
        if proj_eq(left, right, p):
            assoc_ok += 1
        else:
            violations += 1

    elapsed = time.perf_counter() - t0
    ok = (
        violations == 0
        and on_curve_ok == n
        and segre_ok == pair_total
        and curve_ok == pair_total
        and comm_ok == pair_total
        and affine_match_ok == pair_total
        and assoc_ok == assoc_total
    )
    return {
        "name": "Ed25519", "points": n, "pair_total": pair_total,
        "triple_total": assoc_total, "on_curve_ok": on_curve_ok,
        "segre_ok": segre_ok, "curve_ok": curve_ok, "comm_ok": comm_ok,
        "affine_match_ok": affine_match_ok, "assoc_ok": assoc_ok,
        "violations": violations, "ok": ok, "elapsed": elapsed,
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    small_results = []
    for name, p, a, d in SMALL_CURVES:
        small_results.append(check_small_curve(name, p, a, d))
    ed = check_ed25519(rng)
    violations = sum(r["violations"] for r in small_results) + ed["violations"]
    all_small_ok = all(r["ok"] for r in small_results)
    all_ok = all_small_ok and ed["ok"] and violations == 0

    out = {
        "task": "T-8975",
        "theorem": "ECDLP.R385.H1",
        "seed": SEED,
        "small_curves_total": len(small_results),
        "all_small_curves_exhaustive_ok": all_small_ok,
        "ed25519_samples": ed["points"],
        "ed25519_pairs": ed["pair_total"],
        "ed25519_triples_checked": ed["triple_total"],
        "ed25519_ok": ed["ok"],
        "ed25519_segre_ok": ed["segre_ok"],
        "ed25519_curve_ok": ed["curve_ok"],
        "ed25519_comm_ok": ed["comm_ok"],
        "ed25519_affine_match_ok": ed["affine_match_ok"],
        "ed25519_assoc_ok": ed["assoc_ok"],
        "all_small_segre_ok": all(
            r["segre_ok"] == r["pairs"] for r in small_results),
        "all_small_curve_ok": all(
            r["curve_ok"] == r["pairs"] for r in small_results),
        "all_small_closure_ok": all(
            r["closure_ok"] == r["pairs"] for r in small_results),
        "all_small_affine_match_ok": all(
            r["affine_match_ok"] == r["pairs"] for r in small_results),
        "all_small_comm_ok": all(
            r["comm_ok"] == r["pairs"] for r in small_results),
        "all_small_assoc_ok": all(
            r["assoc_ok"] == r["triples"] for r in small_results),
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }
    for idx, r in enumerate(small_results):
        out.update({
            f"c{idx}_name": r["name"],
            f"c{idx}_p": r["p"],
            f"c{idx}_a": r["a"],
            f"c{idx}_d": r["d"],
            f"c{idx}_points": r["points"],
            f"c{idx}_pairs": r["pairs"],
            f"c{idx}_triples": r["triples"],
            f"c{idx}_segre_ok": r["segre_ok"],
            f"c{idx}_curve_ok": r["curve_ok"],
            f"c{idx}_closure_ok": r["closure_ok"],
            f"c{idx}_affine_ok": r["affine_match_ok"],
            f"c{idx}_comm_ok": r["comm_ok"],
            f"c{idx}_assoc_ok": r["assoc_ok"],
            f"c{idx}_ok": r["ok"],
        })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| curve | p | a | d | points | pairs | triples | segre/curve/closure/comm/assoc | ok |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|---|---|", file=sys.stderr)
    for r in small_results:
        print(
            f"| {r['name']} | {r['p']} | {r['a']} | {r['d']} | {r['points']} | "
            f"{r['pairs']} | {r['triples']} | "
            f"{r['segre_ok']}/{r['curve_ok']}/{r['closure_ok']}/"
            f"{r['comm_ok']}/{r['assoc_ok']} | {r['ok']} |",
            file=sys.stderr,
        )
    print(
        f"| Ed25519 (sampled) | 255-bit | -1 | d | {ed['points']} | "
        f"{ed['pair_total']} | {ed['triple_total']} | "
        f"{ed['segre_ok']}/{ed['curve_ok']}/{ed['affine_match_ok']}/"
        f"{ed['comm_ok']}/{ed['assoc_ok']} | {ed['ok']} |",
        file=sys.stderr,
    )
    print(
        f"Completed T-8975 verification in {elapsed:.3f}s; "
        f"small_ok={all_small_ok}, ed25519_ok={ed['ok']}, "
        f"verdict={'verified' if all_ok else 'failed'}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
