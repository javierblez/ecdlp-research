#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9151 (ECDLP.R392.H2):
universal isomorphism (X,Y) = (36x + 3 b2, 108(2y + a1 x + a3)) from
general Weierstrass y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6 to
Y^2 = X^3 - 27 c4 X - 54 c6.

On 5 prime-field curves verifies exact bijection, inverse roundtrip,
group-addition preservation, and discrete-log equality via BSGS on the
short model.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9151
CURVES = (
    (1009, (1, 2, 3, 4, 5)),
    (1013, (2, -1, 3, 5, 7)),
    (1019, (-1, 3, 1, -2, 4)),
    (1021, (3, 1, -2, 6, -5)),
    (1031, (1, -2, 1, 3, 2)),
)
PAIRS_PER_CURVE = 100
DLOGS_PER_CURVE = 20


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


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def invariants(a1, a2, a3, a4, a6, p):
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    c6 = (-b2 ** 3 + 36 * b2 * b4 - 216 * b6) % p
    delta = (-b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 +
             9 * b2 * b4 * b6) % p
    return b2, b4, b6, b8, c4, c6, delta


def add_gen(P, Q, coeffs, p):
    a1, a2, a3, a4, a6 = coeffs
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2 + a1 * x1 + a3) % p == 0:
            return None
        den = (2 * y1 + a1 * x1 + a3) % p
        if den == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) % p *
               pow(den, -1, p)) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    nu = (y1 - lam * x1) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam + a1) * x3 - nu - a3) % p
    return (x3, y3)


def mul_gen(k, P, coeffs, p):
    if k < 0:
        if P is None:
            return None
        a1, a2, a3, a4, a6 = coeffs
        P = (P[0], (-P[1] - a1 * P[0] - a3) % p)
        k = -k
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = add_gen(R, Q, coeffs, p)
        Q = add_gen(Q, Q, coeffs, p)
        m >>= 1
    return R


def enum_general(coeffs, p, sq):
    a1, a2, a3, a4, a6 = coeffs
    inv2 = pow(2, -1, p)
    pts = []
    for x in range(p):
        B = (a1 * x + a3) % p
        C = (x * x % p * x + a2 * x * x + a4 * x + a6) % p
        D = (B * B + 4 * C) % p
        s = sq[D]
        if s is None:
            continue
        base = (-B) % p * inv2 % p
        y1 = (base + s * inv2) % p
        y2 = (base - s * inv2) % p
        pts.append((x, y1))
        if y2 != y1:
            pts.append((x, y2))
    return pts


def enum_short(A4, A6, p, sq):
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + A4 * x + A6) % p
        y = sq[rhs]
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def factorize(n):
    fac = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fac.append(m)
    return fac


def point_order(P, N, coeffs, p):
    d = N
    for q in factorize(N):
        while d % q == 0 and mul_gen(d // q, P, coeffs, p) is None:
            d //= q
    return d


def bsgs_short(G, T, r, A4, A6, p):
    coeffs = (0, 0, 0, A4, A6)
    m = math.isqrt(r) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = add_gen(cur, G, coeffs, p)
    step = mul_gen(m, G, coeffs, p)
    neg_step = None if step is None else (step[0], (-step[1]) % p)
    gamma = T
    for i in range(m + 1):
        if gamma in baby:
            k = i * m + baby[gamma]
            if k < r and mul_gen(k, G, coeffs, p) == T:
                return k
        gamma = add_gen(gamma, neg_step, coeffs, p)
    return None


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task_id": "T-9151",
        "seed": SEED,
        "curves_total": len(CURVES),
        "pairs_per_curve": PAIRS_PER_CURVE,
        "dlogs_per_curve": DLOGS_PER_CURVE,
        "all_nonsingular_ok": True,
        "all_bijection_ok": True,
        "all_inverse_ok": True,
        "all_group_preservation_ok": True,
        "all_dlog_equality_ok": True,
        "all_point_on_short_ok": True,
        "total_pairs_checked": 0,
        "total_pairs_ok": 0,
        "total_dlogs_checked": 0,
        "total_dlogs_ok": 0,
        "total_domain_points": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| p | coeffs | #E | map on short | bijection | group pairs | "
          "dlogs |", file=sys.stderr)
    print("|---:|---|---:|---|---|---|---|", file=sys.stderr)

    for idx, (p, coeff_raw) in enumerate(CURVES):
        coeffs = tuple(c % p for c in coeff_raw)
        a1, a2, a3, a4, a6 = coeffs
        prime_ok = is_prime_trial(p)
        b2, b4, b6, b8, c4, c6, delta = invariants(a1, a2, a3, a4, a6, p)
        nonsing = (delta != 0)
        A4 = (-27 * c4) % p
        A6 = (-54 * c6) % p
        sq = sqrt_table(p)
        pts = enum_general(coeffs, p, sq)
        spts = enum_short(A4, A6, p, sq)
        inv36 = pow(36 % p, -1, p)
        inv108 = pow(108 % p, -1, p)
        inv2 = pow(2, -1, p)
        inv_a4 = pow((a1 - 4) % p, -1, p)  # not used; keep deterministic no-op removed
        # Map and image check.
        mapped = []
        image_ok = True
        for P in pts:
            x, y = P
            X = (36 * x + 3 * b2) % p
            Y = 108 * (2 * y + a1 * x + a3) % p
            mapped.append((X, Y))
            if (Y * Y - (pow(X, 3, p) + A4 * X + A6)) % p != 0:
                image_ok = False
                violations += 1
        bijection_ok = (len(pts) == len(spts) and
                        set(mapped) == set(spts) and image_ok)
        if not bijection_ok:
            violations += 1
        inverse_ok = True
        for (x, y), (X, Y) in zip(pts, mapped):
            xr = (X - 3 * b2) % p * inv36 % p
            yr = (Y * inv108 % p - a1 * xr - a3) % p * inv2 % p
            if (xr, yr) != (x, y):
                inverse_ok = False
                violations += 1
        short_coeffs = (0, 0, 0, A4, A6)
        rng = random.Random(SEED * 1000 + idx * 17 + p)
        pair_ok = 0
        checked = 0
        for _ in range(PAIRS_PER_CURVE):
            P1 = pts[rng.randrange(len(pts))]
            P2 = pts[rng.randrange(len(pts))]
            S = add_gen(P1, P2, coeffs, p)
            lhs = None
            if S is not None:
                x, y = S
                lhs = ((36 * x + 3 * b2) % p,
                       (108 * (2 * y + a1 * x + a3)) % p)
            def to_short(Pt):
                if Pt is None:
                    return None
                x, y = Pt
                return ((36 * x + 3 * b2) % p,
                        (108 * (2 * y + a1 * x + a3)) % p)
            rhs = add_gen(to_short(P1), to_short(P2), short_coeffs, p)
            checked += 1
            if lhs == rhs:
                pair_ok += 1
            else:
                violations += 1

        # Discrete-log equality on a cyclic subgroup generated by Pgen.
        N = len(pts) + 1
        Pgen = None
        r = 0
        for cand in pts:
            ordc = point_order(cand, N, coeffs, p)
            if ordc > r:
                r = ordc
                Pgen = cand
        dlog_ok = 0
        if Pgen is not None and r > 1:
            G_short = None
            xs, ys = Pgen
            G_short = ((36 * xs + 3 * b2) % p,
                       (108 * (2 * ys + a1 * xs + a3)) % p)
            for _ in range(DLOGS_PER_CURVE):
                k = rng.randrange(1, r)
                Q_gen = mul_gen(k, Pgen, coeffs, p)
                if Q_gen is None:
                    continue
                xq, yq = Q_gen
                Q_short = ((36 * xq + 3 * b2) % p,
                           (108 * (2 * yq + a1 * xq + a3)) % p)
                k_rec = bsgs_short(G_short, Q_short, r, A4, A6, p)
                if k_rec == k and mul_gen(k_rec, Pgen, coeffs, p) == Q_gen:
                    dlog_ok += 1
                else:
                    violations += 1

        local_ok = (prime_ok and nonsing and image_ok and bijection_ok and
                    inverse_ok and checked == PAIRS_PER_CURVE and
                    pair_ok == checked and
                    dlog_ok == DLOGS_PER_CURVE)
        if not local_ok:
            violations += 1
        out["all_nonsingular_ok"] &= (prime_ok and nonsing)
        out["all_bijection_ok"] &= bijection_ok
        out["all_inverse_ok"] &= inverse_ok
        out["all_group_preservation_ok"] &= (pair_ok == checked)
        out["all_dlog_equality_ok"] &= (dlog_ok == DLOGS_PER_CURVE)
        out["all_point_on_short_ok"] &= image_ok
        out["total_pairs_checked"] += checked
        out["total_pairs_ok"] += pair_ok
        out["total_dlogs_checked"] += DLOGS_PER_CURVE
        out["total_dlogs_ok"] += dlog_ok
        out["total_domain_points"] += len(pts)
        out.update({
            f"p{idx}": p,
            f"a1_{idx}": coeff_raw[0],
            f"a2_{idx}": coeff_raw[1],
            f"a3_{idx}": coeff_raw[2],
            f"a4_{idx}": coeff_raw[3],
            f"a6_{idx}": coeff_raw[4],
            f"order{idx}": N,
            f"short_points{idx}": len(spts),
            f"group_pairs_ok{idx}": pair_ok,
            f"dlogs_ok{idx}": dlog_ok,
            f"bijection_ok{idx}": bijection_ok,
            f"inverse_ok{idx}": inverse_ok,
            f"ok{idx}": local_ok,
        })
        print(f"| {p} | {coeff_raw} | {N} | {len(spts)} | {bijection_ok} | "
              f"{pair_ok}/{checked} | {dlog_ok}/{DLOGS_PER_CURVE} |",
              file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_nonsingular_ok"]
        and out["all_bijection_ok"]
        and out["all_inverse_ok"]
        and out["all_group_preservation_ok"]
        and out["all_dlog_equality_ok"]
        and out["all_point_on_short_ok"]
        and out["total_pairs_ok"] == len(CURVES) * PAIRS_PER_CURVE
        and out["total_dlogs_ok"] == len(CURVES) * DLOGS_PER_CURVE
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9151 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"pairs={out['total_pairs_ok']}/{out['total_pairs_checked']}, "
        f"dlogs={out['total_dlogs_ok']}/{out['total_dlogs_checked']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
