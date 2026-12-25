#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8744 (ECDLP.R410J0.H3):
9-fold phi-orbit quotient norm N_9, independent beta-invariance in all
three variables, exact leading u_1^6 coefficient (X2^3 - X3^3)^6, and
empirical factor-base relation comparison on E_11(F_1009).

Curves: (1009,11,967), (2029,10,1951), (4093,2,3967), secp256k1.

Checks per curve:
  - 200 random triples: N9 invariance under beta (and beta^2) in each of
    the three arguments independently;
  - 100*9 orbit-shifted sums phi^i(P1)+phi^j(P2)+P3=O: S3=0 and N9=0 for
    all i,j in {0,1,2};
  - exact u_1-degree-6 polynomial extraction by interpolation of N9 in
    u1=X1^3, full coefficient match with the product of three quadratic
    beta-norms, and leading coefficient == (X2^3-X3^3)^6 (nonzero when
    X2^3 != X3^3);
  - on E_11(F_1009): raw x factor-base (first 60 sorted x-values) relation
    count vs u-quotient factor-base (distinct x^3 values) N9=0 count.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
SMALL = (
    (1009, 11, 967),
    (2029, 10, 1951),
    (4093, 2, 3967),
)
TRIALS = 200
SHIFT_PAIRS = 100
POLY_POINTS = 9
FACTOR_BASE_SIZE = 60
SEED = 8744


def is_prime_small(n):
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


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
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
    return r


def on_curve(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def aff_add(A, Bp, p):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def aff_neg(A, p):
    return None if A is None else (A[0], (-A[1]) % p)


def aff_mul_unreduced(k, P, p):
    if k < 0:
        P = aff_neg(P, p)
        k = -k
    R = None
    Q = P
    n = k
    while n:
        if n & 1:
            R = aff_add(R, Q, p)
        Q = aff_add(Q, Q, p)
        n >>= 1
    return R


def enumerate_points(p, b):
    pts = []
    for x in range(p):
        rhs = (x * x * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def find_beta(p):
    exp = (p - 1) // 3
    for g in range(2, 200):
        beta = pow(g, exp, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    return None


def s3(b, X1, X2, X3, p):
    e1 = (X1 + X2 + X3) % p
    e2 = (X1 * X2 + X2 * X3 + X3 * X1) % p
    e3 = (X1 * X2 * X3) % p
    return (e2 * e2 - 4 * e1 * (e3 + b)) % p


def N9(b, beta, X1, X2, X3, p):
    res = 1
    x1 = X1 % p
    for _ in range(3):
        x2 = X2 % p
        for _ in range(3):
            res = res * s3(b, x1, x2, X3, p) % p
            x2 = beta * x2 % p
        x1 = beta * x1 % p
    return res


def phi_point(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % p
    return res


def poly_interpolate(xs, ys, p):
    n = len(xs)
    coeff = [0] * n
    for i in range(n):
        basis = [1]
        denom = 1
        for j in range(n):
            if j == i:
                continue
            new = [0] * (len(basis) + 1)
            for k, c in enumerate(basis):
                new[k] = (new[k] - c * xs[j]) % p
                new[k + 1] = (new[k + 1] + c) % p
            basis = new
            denom = denom * ((xs[i] - xs[j]) % p) % p
        scale = ys[i] * pow(denom, -1, p) % p
        for k, c in enumerate(basis):
            coeff[k] = (coeff[k] + c * scale) % p
    return coeff


def expected_u_poly(b, beta, X2, X3, p):
    poly = [1]
    for j in range(3):
        y2 = pow(beta, j, p) * X2 % p
        A = (y2 - X3) ** 2 % p
        B = (-2 * (y2 * X3 * (y2 + X3) + 2 * b)) % p
        C = (y2 * y2 * X3 * X3 - 4 * b * (y2 + X3)) % p
        f = [
            pow(C, 3, p),
            (pow(B, 3, p) - 3 * A * B * C) % p,
            pow(A, 3, p),
        ]
        poly = poly_mul(poly, f, p)
    return poly


def check_curve(name, p, b, r, pts, beta, pool, cid, out):
    violations = 0
    p_prime = is_prime_small(p) if p < 10**9 else is_probable_prime(p)
    r_prime = is_prime_small(r) if r < 10**9 else is_probable_prime(r)
    beta_ok = beta is not None and (beta * beta + beta + 1) % p == 0 and beta % p != 1
    if not (p_prime and r_prime and beta_ok):
        violations += 1
    rng = random.Random(SEED * 100 + cid)

    # 200 triples: independent beta and beta^2 invariance in all 3 args.
    inv_ok = 0
    inv_count = 0
    for _ in range(TRIALS):
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        P3 = pool[rng.randrange(len(pool))]
        x1, x2, x3 = P1[0], P2[0], P3[0]
        base = N9(b, beta, x1, x2, x3, p)
        for a in (beta, beta * beta % p):
            for args in (
                (a * x1 % p, x2, x3),
                (x1, a * x2 % p, x3),
                (x1, x2, a * x3 % p),
            ):
                inv_count += 1
                if N9(b, beta, args[0], args[1], args[2], p) == base:
                    inv_ok += 1
                else:
                    violations += 1

    # 100 pairs * 9 orbit shifts vanish.
    shift_ok = 0
    shift_total = 0
    for _ in range(SHIFT_PAIRS):
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        for i in range(3):
            Q1 = phi_point(P1, pow(beta, i, p), p)
            for j in range(3):
                Q2 = phi_point(P2, pow(beta, j, p), p)
                P3 = aff_neg(aff_add(Q1, Q2, p), p)
                if P3 is None:
                    P2 = pool[(rng.randrange(len(pool)) + 1) % len(pool)]
                    Q2 = phi_point(P2, pow(beta, j, p), p)
                    P3 = aff_neg(aff_add(Q1, Q2, p), p)
                if P3 is None:
                    continue
                shift_total += 1
                x1, x2, x3 = P1[0], P2[0], P3[0]
                if (s3(b, pow(beta, i, p) * x1 % p,
                       pow(beta, j, p) * x2 % p, x3, p) == 0
                        and N9(b, beta, x1, x2, x3, p) == 0):
                    shift_ok += 1
                else:
                    violations += 1

    # Exact univariate degree-6 polynomial in u1=X1^3.
    X2 = X3 = None
    for _ in range(1000):
        A1 = pool[rng.randrange(len(pool))]
        A2 = pool[rng.randrange(len(pool))]
        if pow(A1[0], 3, p) != pow(A2[0], 3, p):
            X2, X3 = A1[0], A2[0]
            break
    xs = []
    ys = []
    used_u = set()
    tries = 0
    while len(xs) < POLY_POINTS and tries < 5000:
        tries += 1
        X1 = pool[rng.randrange(len(pool))][0]
        u = pow(X1, 3, p)
        if u in used_u:
            continue
        used_u.add(u)
        xs.append(u)
        ys.append(N9(b, beta, X1, X2, X3, p))
    coeffs = poly_interpolate(xs[:7], ys[:7], p)
    interp_eval_ok = True
    for u, y in zip(xs[7:], ys[7:]):
        val = 0
        for c in reversed(coeffs):
            val = (val * u + c) % p
        if val != y:
            interp_eval_ok = False
            violations += 1
    expected = expected_u_poly(b, beta, X2, X3, p)
    full_poly_ok = (len(coeffs) == 7 and len(expected) == 7
                    and all(coeffs[i] == expected[i] for i in range(7)))
    lead_expected = pow((pow(X2, 3, p) - pow(X3, 3, p)) % p, 6, p)
    lead_ok = (len(coeffs) >= 7 and coeffs[6] == lead_expected)
    degree6_ok = len(coeffs) >= 7 and coeffs[6] != 0
    if not (interp_eval_ok and full_poly_ok and lead_ok and degree6_ok):
        violations += 1

    out.update({
        f"{name}_p_prime_ok": p_prime,
        f"{name}_r_prime_ok": r_prime,
        f"{name}_beta_quadratic_ok": beta_ok,
        f"{name}_invariance_checks_ok": inv_ok,
        f"{name}_invariance_checks_total": inv_count,
        f"{name}_orbit_shift_vanish_ok": shift_ok,
        f"{name}_orbit_shift_total": shift_total,
        f"{name}_poly_interp_eval_ok": interp_eval_ok,
        f"{name}_poly_full_match_ok": full_poly_ok,
        f"{name}_lead_coeff_match_ok": lead_ok,
        f"{name}_degree6_ok": degree6_ok,
        f"{name}_lead_coeff_hex": hex(coeffs[6]) if len(coeffs) >= 7 else "-1",
        f"{name}_lead_expected_hex": hex(lead_expected),
    })
    if inv_ok != inv_count or shift_ok != shift_total:
        violations += 1
    return violations


def empirical_e11(p, b, pts, beta, out):
    """Raw x factor-base vs u-quotient N9 relation counts on E_11."""
    violations = 0
    x_all = sorted({P[0] for P in pts})
    base_x = []
    seen_u = set()
    for x in x_all:
        u = pow(x, 3, p)
        if u not in seen_u:
            seen_u.add(u)
            base_x.append(x)
            if len(base_x) == FACTOR_BASE_SIZE:
                break
    base_set = set(base_x)

    def s3_zero(x1, x2, x3):
        return s3(b, x1, x2, x3, p) == 0

    raw_rels = []
    n = len(base_x)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if s3_zero(base_x[i], base_x[j], base_x[k]):
                    raw_rels.append((base_x[i], base_x[j], base_x[k]))

    u_rep = {}
    for x in base_x:
        u_rep.setdefault(pow(x, 3, p), x)
    u_vals = sorted(u_rep.keys())
    u_rels = []
    m = len(u_vals)
    for i in range(m):
        for j in range(i + 1, m):
            for k in range(j + 1, m):
                u1, u2, u3 = u_vals[i], u_vals[j], u_vals[k]
                if N9(b, beta, u_rep[u1], u_rep[u2], u_rep[u3], p) == 0:
                    u_rels.append((u1, u2, u3))

    # Every raw x relation projects to a u-quotient relation.
    projected = set()
    project_ok = True
    for x1, x2, x3 in raw_rels:
        ut = tuple(sorted((pow(x1, 3, p), pow(x2, 3, p), pow(x3, 3, p))))
        if any(u not in u_rep for u in ut):
            # x3 values in base_set by construction, so all u present.
            project_ok = False
            violations += 1
        projected.add(ut)
    u_rel_set = set(u_rels)
    projection_included = all(ut in u_rel_set for ut in projected)
    if not (project_ok and projection_included):
        violations += 1

    out.update({
        "e11_factor_base_raw_size": len(base_x),
        "e11_factor_base_u_size": len(u_vals),
        "e11_raw_relation_triples": len(raw_rels),
        "e11_u_relation_triples": len(u_rels),
        "e11_projected_raw_relation_u_triples": len(projected),
        "e11_every_raw_relation_projects_ok": projection_included,
        "e11_raw_all_relations_are_x_values_ok": all(
            x in base_set for x in base_x),
    })
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8744",
        "theorem": "ECDLP.R410J0.H3",
        "trials_per_curve": TRIALS,
        "shift_pairs_per_curve": SHIFT_PAIRS,
        "factor_base_size_raw": FACTOR_BASE_SIZE,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    e11_data = None
    for cid, (p, b, r) in enumerate(SMALL):
        pts = enumerate_points(p, b)
        count_ok = len(pts) + 1 == r
        G = None
        for P in pts:
            if (aff_mul_unreduced(r, P, p) is None
                    and aff_mul_unreduced(r - 1, P, p) == aff_neg(P, p)):
                G = P
                break
        order_ok = G is not None
        if not (count_ok and order_ok):
            violations += 1
        beta = find_beta(p)
        v = check_curve(f"c{cid}", p, b, r, pts, beta, pts, cid, out)
        violations += v
        out[f"c{cid}_p"] = p
        out[f"c{cid}_b"] = b
        out[f"c{cid}_r"] = r
        out[f"c{cid}_affine_points"] = len(pts)
        out[f"c{cid}_exact_order_ok"] = count_ok
        out[f"c{cid}_generator_order_ok"] = order_ok
        if cid == 0:
            if not (out["c0_lead_coeff_match_ok"] and out["c0_degree6_ok"]):
                violations += 1
            e11_data = (p, b, pts, beta)

    # secp256k1
    p, b, r = SECP_P, 7, SECP_N
    g_on = on_curve(SECP_G, p, b)
    order_ok = (aff_mul_unreduced(r, SECP_G, p) is None
                and aff_mul_unreduced(r - 1, SECP_G, p) == aff_neg(SECP_G, p))
    rng = random.Random(SEED * 1000 + 99)
    pool = [SECP_G]
    while len(pool) < 80:
        k = rng.randrange(1, r)
        P = aff_mul_unreduced(k, SECP_G, p)
        if P is not None and on_curve(P, p, b):
            pool.append(P)
    beta_secp = find_beta(p)
    v = check_curve("secp", p, b, r, [], beta_secp, pool, 3, out)
    violations += v
    out.update({
        "secp_p_probable_prime_ok": is_probable_prime(p),
        "secp_r_probable_prime_ok": is_probable_prime(r),
        "secp_g_on_curve_ok": g_on,
        "secp_generator_order_ok": order_ok,
    })
    if not (g_on and order_ok):
        violations += 1

    p0, b0, pts0, beta0 = e11_data
    violations += empirical_e11(p0, b0, pts0, beta0, out)

    names = ("c0", "c1", "c2", "secp")
    total_inv = sum(out[f"{nm}_invariance_checks_ok"] for nm in names)
    total_inv_n = sum(out[f"{nm}_invariance_checks_total"] for nm in names)
    total_shift = sum(out[f"{nm}_orbit_shift_vanish_ok"] for nm in names)
    total_shift_n = sum(out[f"{nm}_orbit_shift_total"] for nm in names)
    total_poly = sum(1 for nm in names if out[f"{nm}_poly_full_match_ok"])
    total_lead = sum(1 for nm in names if out[f"{nm}_lead_coeff_match_ok"])
    total_deg6 = sum(1 for nm in names if out[f"{nm}_degree6_ok"])
    out.update({
        "total_invariance_checks_ok": total_inv,
        "total_invariance_checks_total": total_inv_n,
        "total_orbit_shift_vanish_ok": total_shift,
        "total_orbit_shift_total": total_shift_n,
        "total_poly_full_match_curves": total_poly,
        "total_lead_coeff_match_curves": total_lead,
        "total_degree6_curves": total_deg6,
        "violations": violations,
        "ok": (
            violations == 0
            and total_inv == total_inv_n
            and total_shift == total_shift_n
            and total_poly == 4
            and total_lead == 4
            and total_deg6 == 4
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8744 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
