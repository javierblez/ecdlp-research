#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8742 (ECDLP.R410J0.H1):
Semaev S_3 symmetric collapse, collinearity vanishing, and doubling
specialization on j=0 curves y^2=x^3+b.

Curves:
  (p,b,r) = (1009, 11, 967), (2029, 10, 1951), (4093, 2, 3967)
  plus exact secp256k1 (b=7, order n, unreduced [n]G=O).

Checks:
  - symmetric form S3 = e2^2 - 4 e1(e3+b) equals expanded cubic and is
    permutation invariant;
  - 300 collinear point triples per curve (1,200 total) with Vieta data
    give S3=0 and expanded S3=0;
  - 300 non-collinear controls per curve give nonzero equal S3 forms;
  - exhaustive affine doublings on all three small curves and 100 random
    secp256k1 doublings satisfy the doubling specialization and S3=0;
  - small curve orders verified by exhaustive point enumeration and
    unreduced generator order checks; secp G on curve with unreduced
    [n]G=O, [n-1]G=-G.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)
SMALL = (
    (1009, 11, 967),
    (2029, 10, 1951),
    (4093, 2, 3967),
)
TRIALS = 300
SECP_DBL_TRIALS = 100
SEED = 8742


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


def s3_sym(b, x1, x2, x3, p):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = (x1 * x2 * x3) % p
    return (e2 * e2 - 4 * e1 * (e3 + b)) % p


def s3_exp(b, x1, x2, x3, p):
    return (
        (x1 - x2) ** 2 * x3 ** 2
        - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3
        + (x1 ** 2 * x2 ** 2 - 4 * b * (x1 + x2))
    ) % p


def s3_double_formula(b, x, X3, p):
    return (-4 * (pow(x, 3, p) + b) * X3 + x * (pow(x, 3, p) - 8 * b)) % p


def double_x(P, p, b):
    x, y = P
    if y % p == 0:
        return None
    lam = (3 * x * x) * pow((2 * y) % p, -1, p) % p
    x2 = (lam * lam - 2 * x) % p
    return x2


def check_curve_small(p, b, r, cid, out):
    violations = 0
    p_prime = is_prime_small(p)
    r_prime = is_prime_small(r)
    pts = enumerate_points(p, b)
    count_ok = len(pts) + 1 == r
    # find generator of exact order r
    G = None
    for P in pts:
        if (aff_mul_unreduced(r, P, p) is None
                and aff_mul_unreduced(r - 1, P, p) == aff_neg(P, p)):
            G = P
            break
    order_ok = G is not None and on_curve(G, p, b)
    if not (p_prime and r_prime and count_ok and order_ok):
        violations += 1

    rng = random.Random(SEED * 100 + cid)
    # 300 collinear triples
    col_ok = 0
    vieta_ok = 0
    attempts = 0
    while col_ok < TRIALS and attempts < 50000:
        attempts += 1
        P1 = pts[rng.randrange(len(pts))]
        P2 = pts[rng.randrange(len(pts))]
        if P1 == P2 or P1[0] == P2[0]:
            continue
        P3 = aff_neg(aff_add(P1, P2, p), p)
        if P3 is None:
            continue
        x1, x2, x3 = P1[0], P2[0], P3[0]
        if len({x1, x2, x3}) != 3:
            continue
        lam = (P2[1] - P1[1]) * pow((P2[0] - P1[0]) % p, -1, p) % p
        c = (P1[1] - lam * P1[0]) % p
        h1 = (x1 + x2 + x3) % p == (lam * lam) % p
        h2 = (x1 * x2 + x2 * x3 + x3 * x1) % p == (-2 * lam * c) % p
        h3 = (x1 * x2 * x3) % p == (c * c - b) % p
        if h1 and h2 and h3:
            vieta_ok += 1
        else:
            violations += 1
        if s3_sym(b, x1, x2, x3, p) == 0 and s3_exp(b, x1, x2, x3, p) == 0:
            col_ok += 1
        else:
            violations += 1

    # 300 non-collinear controls
    noncol_ok = 0
    sym_exp_ok = 0
    attempts = 0
    while noncol_ok < TRIALS and attempts < 50000:
        attempts += 1
        P1 = pts[rng.randrange(len(pts))]
        P2 = pts[rng.randrange(len(pts))]
        P3 = pts[rng.randrange(len(pts))]
        x1, x2, x3 = P1[0], P2[0], P3[0]
        sv = s3_sym(b, x1, x2, x3, p)
        ev = s3_exp(b, x1, x2, x3, p)
        if sv == ev:
            sym_exp_ok += 1
        else:
            violations += 1
        if sv != 0:
            noncol_ok += 1

    # exhaustive affine doublings
    dbl_ok = 0
    dbl_formula_ok = 0
    for P in pts:
        x = P[0]
        x2 = double_x(P, p, b)
        if x2 is None:
            continue
        if s3_sym(b, x, x, x2, p) == 0:
            dbl_ok += 1
        else:
            violations += 1
        if (s3_sym(b, x, x, x2, p)
                == s3_double_formula(b, x, x2, p)):
            dbl_formula_ok += 1
        else:
            violations += 1

    out.update({
        f"c{cid}_p": p,
        f"c{cid}_b": b,
        f"c{cid}_r": r,
        f"c{cid}_p_prime_ok": p_prime,
        f"c{cid}_r_prime_ok": r_prime,
        f"c{cid}_affine_points": len(pts),
        f"c{cid}_exact_order_ok": count_ok,
        f"c{cid}_generator_order_ok": order_ok,
        f"c{cid}_collinear_triples_ok": col_ok,
        f"c{cid}_vieta_ok": vieta_ok,
        f"c{cid}_noncollinear_controls_ok": noncol_ok,
        f"c{cid}_sym_eq_exp_ok": sym_exp_ok,
        f"c{cid}_exhaustive_doublings_ok": dbl_ok,
        f"c{cid}_exhaustive_doubling_formula_ok": dbl_formula_ok,
        f"c{cid}_affine_points_total": len(pts),
    })
    if col_ok != TRIALS or noncol_ok != TRIALS or sym_exp_ok < TRIALS or dbl_ok != len(pts):
        violations += 1
    return violations, len(pts), dbl_ok


def check_secp(out):
    violations = 0
    p, b, r = SECP_P, 7, SECP_N
    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    g_on = on_curve(SECP_G, p, b)
    nG = aff_mul_unreduced(r, SECP_G, p)
    nm1G = aff_mul_unreduced(r - 1, SECP_G, p)
    order_ok = nG is None and nm1G == aff_neg(SECP_G, p)
    if not (p_prime and r_prime and g_on and order_ok):
        violations += 1

    rng = random.Random(SEED * 1000 + 1)
    pool = [SECP_G]
    while len(pool) < 80:
        k = rng.randrange(1, r)
        P = aff_mul_unreduced(k, SECP_G, p)
        if P is not None and on_curve(P, p, b):
            pool.append(P)

    col_ok = 0
    vieta_ok = 0
    attempts = 0
    while col_ok < TRIALS and attempts < 10000:
        attempts += 1
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        if P1 == P2 or P1[0] == P2[0]:
            continue
        P3 = aff_neg(aff_add(P1, P2, p), p)
        if P3 is None:
            continue
        x1, x2, x3 = P1[0], P2[0], P3[0]
        if len({x1, x2, x3}) != 3:
            continue
        lam = (P2[1] - P1[1]) * pow((P2[0] - P1[0]) % p, -1, p) % p
        c = (P1[1] - lam * P1[0]) % p
        if ((x1 + x2 + x3) % p == (lam * lam) % p
                and (x1 * x2 + x2 * x3 + x3 * x1) % p == (-2 * lam * c) % p
                and (x1 * x2 * x3) % p == (c * c - b) % p):
            vieta_ok += 1
        else:
            violations += 1
        if s3_sym(b, x1, x2, x3, p) == 0 and s3_exp(b, x1, x2, x3, p) == 0:
            col_ok += 1
        else:
            violations += 1

    noncol_ok = 0
    sym_exp_ok = 0
    attempts = 0
    while noncol_ok < TRIALS and attempts < 10000:
        attempts += 1
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        P3 = pool[rng.randrange(len(pool))]
        x1, x2, x3 = P1[0], P2[0], P3[0]
        sv = s3_sym(b, x1, x2, x3, p)
        ev = s3_exp(b, x1, x2, x3, p)
        if sv == ev:
            sym_exp_ok += 1
        else:
            violations += 1
        if sv != 0:
            noncol_ok += 1

    dbl_ok = 0
    dbl_formula_ok = 0
    for _ in range(SECP_DBL_TRIALS):
        P = pool[rng.randrange(len(pool))]
        x = P[0]
        x2 = double_x(P, p, b)
        if s3_sym(b, x, x, x2, p) == 0:
            dbl_ok += 1
        else:
            violations += 1
        if s3_sym(b, x, x, x2, p) == s3_double_formula(b, x, x2, p):
            dbl_formula_ok += 1
        else:
            violations += 1

    out.update({
        "secp_p_probable_prime_ok": p_prime,
        "secp_r_probable_prime_ok": r_prime,
        "secp_g_on_curve_ok": g_on,
        "secp_unreduced_rG_is_O_ok": nG is None,
        "secp_unreduced_rm1G_is_negG_ok": nm1G == aff_neg(SECP_G, p),
        "secp_pool_points": len(pool),
        "secp_collinear_triples_ok": col_ok,
        "secp_vieta_ok": vieta_ok,
        "secp_noncollinear_controls_ok": noncol_ok,
        "secp_sym_eq_exp_ok": sym_exp_ok,
        "secp_doublings_ok": dbl_ok,
        "secp_doubling_formula_ok": dbl_formula_ok,
    })
    if not (col_ok == TRIALS and noncol_ok == TRIALS
            and sym_exp_ok == TRIALS and dbl_ok == SECP_DBL_TRIALS):
        violations += 1
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8742",
        "theorem": "ECDLP.R410J0.H1",
        "trials_per_curve": TRIALS,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    total_col = 0
    total_noncol = 0
    total_small_dbl = 0
    total_small_points = 0
    for cid, (p, b, r) in enumerate(SMALL):
        v, npts, ndbl = check_curve_small(p, b, r, cid, out)
        violations += v
        total_col += out[f"c{cid}_collinear_triples_ok"]
        total_noncol += out[f"c{cid}_noncollinear_controls_ok"]
        total_small_dbl += ndbl
        total_small_points += npts
    violations += check_secp(out)
    total_col += out["secp_collinear_triples_ok"]
    total_noncol += out["secp_noncollinear_controls_ok"]

    out.update({
        "total_collinear_triples_ok": total_col,
        "total_noncollinear_controls_ok": total_noncol,
        "total_small_exhaustive_doublings_ok": total_small_dbl,
        "total_small_affine_points": total_small_points,
        "total_doublings_ok": total_small_dbl + out["secp_doublings_ok"],
        "violations": violations,
        "ok": (
            violations == 0
            and total_col == 4 * TRIALS
            and total_noncol == 4 * TRIALS
            and total_small_dbl == total_small_points
            and out["secp_doublings_ok"] == SECP_DBL_TRIALS
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8742 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
