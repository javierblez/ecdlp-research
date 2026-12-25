#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8560 (ECDLP.R1029.H1):
Huff's model H_{a,b}: a*x*(y^2-1) = b*y*(x^2-1) unified addition,
identity (0,0), negation (-x,-y), commutativity, curve preservation,
and exhaustive cleared-denominator preservation on doublings.

Tests (p,a,b,r) in {(1009,1,23,131), (2029,1,6,257), (4099,1,18,509)}.
For each curve enumerates all affine Huff points, checks identity and
negation on all valid points, checks 300 random valid pairs for
commutativity and field curve preservation (900 total), and checks the
cleared-denominator curve-preservation identity on every point doubling.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite
check only; no ECDLP complexity or security claim.
"""
import json
import random
import time

CURVES = (
    (1009, 1, 23, 131),
    (2029, 1, 6, 257),
    (4099, 1, 18, 509),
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


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def huff_eq(a, b, x, y, p):
    return (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0


def enumerate_huff(a, b, p, sq):
    pts = set()
    # x = 0 gives y = 0 since b != 0.
    pts.add((0, 0))
    for x in range(1, p):
        # a*x*y^2 - b*(x^2-1)*y - a*x = 0
        disc = (b * b * (x * x - 1) * (x * x - 1) + 4 * a * a * x * x) % p
        if disc not in sq:
            continue
        s = sq[disc]
        invden = pow((2 * a * x) % p, -1, p)
        for sign in (1, -1):
            y = (b * (x * x - 1) + sign * s) * invden % p
            if huff_eq(a, b, x, y, p):
                pts.add((x, y))
    return sorted(pts)


def huff_numerators(x1, y1, x2, y2, p):
    Nx = (x1 + x2) * (1 + y1 * y2) % p
    Dx = (1 + x1 * x2) * (1 - y1 * y2) % p
    Ny = (y1 + y2) * (1 + x1 * x2) % p
    Dy = (1 - x1 * x2) * (1 + y1 * y2) % p
    return Nx, Dx, Ny, Dy


def huff_add(x1, y1, x2, y2, p):
    Nx, Dx, Ny, Dy = huff_numerators(x1, y1, x2, y2, p)
    if Dx == 0 or Dy == 0:
        return None
    return (Nx * pow(Dx, -1, p) % p, Ny * pow(Dy, -1, p) % p)


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8560",
        "theorem": "ECDLP.R1029.H1",
        "no_security_claim": True,
    }
    total_pairs = 0
    total_pairs_ok = 0
    total_identity_ok = 0
    total_neg_ok = 0
    total_cleared_dbl_ok = 0
    total_points = 0

    for p, a, b, r in CURVES:
        p_ok = is_prime(p)
        r_ok = is_prime(r)
        if not (p_ok and r_ok):
            violations += 1
        sq = sqrt_table(p)
        pts = enumerate_huff(a, b, p, sq)
        np = len(pts)
        total_points += np
        # Every enumerated point satisfies Huff equation.
        for x, y in pts:
            if not huff_eq(a, b, x, y, p):
                violations += 1

        # Identity P + O = P on all points.
        id_ok = 0
        for x, y in pts:
            if huff_add(x, y, 0, 0, p) == (x, y):
                id_ok += 1
            else:
                violations += 1
        total_identity_ok += id_ok

        # Negation on all points; check on-curve and valid-denominator cancellation.
        neg_on_curve_ok = 0
        neg_cancel_tested = 0
        neg_cancel_ok = 0
        for x, y in pts:
            nx, ny = (-x) % p, (-y) % p
            if huff_eq(a, b, nx, ny, p):
                neg_on_curve_ok += 1
            else:
                violations += 1
            Nx, Dx, Ny, Dy = huff_numerators(x, y, nx, ny, p)
            if Dx != 0 and Dy != 0:
                neg_cancel_tested += 1
                res = (Nx * pow(Dx, -1, p) % p, Ny * pow(Dy, -1, p) % p)
                if res == (0, 0):
                    neg_cancel_ok += 1
                    total_neg_ok += 1
                else:
                    violations += 1

        # Exhaustive cleared-denominator preservation on all doublings P+P.
        cleared_dbl_ok = 0
        for x, y in pts:
            Nx, Dx, Ny, Dy = huff_numerators(x, y, x, y, p)
            lhs = a * Nx * Dx * (Ny * Ny - Dy * Dy) % p
            rhs = b * Ny * Dy * (Nx * Nx - Dx * Dx) % p
            if lhs == rhs:
                cleared_dbl_ok += 1
                total_cleared_dbl_ok += 1
            else:
                violations += 1

        # 300 deterministic valid random pairs: commutativity and field curve preservation.
        rng = random.Random(856000 + p)
        pairs_tested = 0
        pairs_ok = 0
        comm_ok = 0
        attempts = 0
        while pairs_tested < 300 and attempts < 100000:
            attempts += 1
            P = pts[rng.randrange(np)]
            Q = pts[rng.randrange(np)]
            R1 = huff_add(P[0], P[1], Q[0], Q[1], p)
            if R1 is None:
                continue
            R2 = huff_add(Q[0], Q[1], P[0], P[1], p)
            if R2 is None:
                continue
            pairs_tested += 1
            total_pairs += 1
            if R1 == R2:
                comm_ok += 1
            else:
                violations += 1
            if huff_eq(a, b, R1[0], R1[1], p):
                pairs_ok += 1
                total_pairs_ok += 1
            else:
                violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_r_ok"] = bool(p_ok and r_ok)
        out[f"{prefix}_a"] = a
        out[f"{prefix}_b"] = b
        out[f"{prefix}_r"] = r
        out[f"{prefix}_H_points"] = np
        out[f"{prefix}_identity_ok"] = id_ok
        out[f"{prefix}_neg_on_curve_ok"] = neg_on_curve_ok
        out[f"{prefix}_neg_cancel_tested"] = neg_cancel_tested
        out[f"{prefix}_neg_cancel_ok"] = neg_cancel_ok
        out[f"{prefix}_cleared_dbl_ok"] = cleared_dbl_ok
        out[f"{prefix}_pairs_tested"] = pairs_tested
        out[f"{prefix}_pairs_curve_ok"] = pairs_ok
        out[f"{prefix}_comm_ok"] = comm_ok

        if not (
            p_ok and r_ok
            and id_ok == np
            and neg_on_curve_ok == np
            and neg_cancel_ok == neg_cancel_tested
            and cleared_dbl_ok == np
            and pairs_tested == 300
            and pairs_ok == pairs_tested
            and comm_ok == pairs_tested
        ):
            violations += 1

    elapsed = time.perf_counter() - t0
    out["total_points"] = total_points
    out["total_identity_ok"] = total_identity_ok
    out["total_neg_cancel_ok"] = total_neg_ok
    out["total_cleared_dbl_ok"] = total_cleared_dbl_ok
    out["total_pairs_tested"] = total_pairs
    out["total_pairs_curve_ok"] = total_pairs_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_pairs == 900
        and total_pairs_ok == total_pairs
        and total_identity_ok == total_points
        and total_cleared_dbl_ok == total_points
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"Completed T-8560 verification in {elapsed:.3f}s")
    print(
        f"points={total_points}, pairs={total_pairs_ok}/{total_pairs}, "
        f"identity={total_identity_ok}, cleared_dbl={total_cleared_dbl_ok}, "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
