#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8743 (ECDLP.R410J0.H2):
Semaev S_3 diagonal CM beta-equivariance, trivial phi-orbit vanishing,
and exact 3-fold beta-norm descent to u_1 = X_1^3.

Curves: (1009,11,967), (2029,10,1951), (4093,2,3967), secp256k1.

Checks per curve:
  - 300 random x-triples: diagonal beta and beta^2 equivariance
    S3(beta x1,beta x2,beta x3)=beta*S3 and beta^2 analogue;
  - trivial phi-orbit vanishing S3(b;x,beta*x,beta^2*x)=0 (exhaustive on
    all affine points of E_11(F_1009), all small-curve points, and 300
    secp256k1 points);
  - 300 base collinear triples P1+P2+P3=O plus 300*3 orbit-shift triples
    phi^i(P1)+P2_i+P3_i=O (i=0,1,2): exact 3-fold beta-norm identity
    LHS=S3(X1)S3(beta X1)S3(beta^2 X1)=RHS(A,B,C,X1^3) and vanishing;
  - 100 non-vanishing random triples per curve also satisfy the exact
    norm identity.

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
TRIALS = 300
NONZERO_TRIALS = 100
SEED = 8743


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


def abc_coeffs(b, X2, X3, p):
    A = (X2 - X3) ** 2 % p
    B = (-2 * (X2 * X3 * (X2 + X3) + 2 * b)) % p
    C = (X2 * X2 * X3 * X3 - 4 * b * (X2 + X3)) % p
    return A, B, C


def norm_lhs(b, beta, X1, X2, X3, p):
    return (
        s3(b, X1, X2, X3, p)
        * s3(b, beta * X1 % p, X2, X3, p)
        * s3(b, beta * beta % p * X1 % p, X2, X3, p)
    ) % p


def norm_rhs(b, beta, X1, X2, X3, p):
    A, B, C = abc_coeffs(b, X2, X3, p)
    u = pow(X1, 3, p)
    return (
        pow(A, 3, p) * (u * u % p)
        + (pow(B, 3, p) - 3 * A * B * C) * u
        + pow(C, 3, p)
    ) % p


def phi_point(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])


def check_curve(name, p, b, r, pts, beta, pool, cid, out):
    violations = 0
    p_prime = is_prime_small(p) if p < 10**9 else is_probable_prime(p)
    r_prime = is_prime_small(r) if r < 10**9 else is_probable_prime(r)
    beta_ok = beta is not None and (beta * beta + beta + 1) % p == 0 and beta % p != 1
    if not (p_prime and r_prime and beta_ok):
        violations += 1
    rng = random.Random(SEED * 100 + cid)

    # Diagonal beta and beta^2 equivariance on 300 triples.
    eq_ok = 0
    for _ in range(TRIALS):
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        P3 = pool[rng.randrange(len(pool))]
        x1, x2, x3 = P1[0], P2[0], P3[0]
        sx = s3(b, x1, x2, x3, p)
        sx_b = s3(b, beta * x1 % p, beta * x2 % p, beta * x3 % p, p)
        sx_b2 = s3(b, beta * beta % p * x1 % p,
                   beta * beta % p * x2 % p,
                   beta * beta % p * x3 % p, p)
        if sx_b == beta * sx % p and sx_b2 == beta * beta % p * sx % p:
            eq_ok += 1
        else:
            violations += 1

    # Trivial phi-orbit vanishing.
    orbit_ok = 0
    orbit_total = len(pts) if name.startswith("c") else TRIALS
    if name.startswith("c"):
        for P in pts:
            x = P[0]
            if s3(b, x, beta * x % p, beta * beta % p * x % p, p) == 0:
                orbit_ok += 1
            else:
                violations += 1
    else:
        for _ in range(TRIALS):
            P = pool[rng.randrange(len(pool))]
            x = P[0]
            if s3(b, x, beta * x % p, beta * beta % p * x % p, p) == 0:
                orbit_ok += 1
            else:
                violations += 1

    # 300 collinear base triples + 3 orbit shifts per triple.
    base_ok = 0
    base_vanish_ok = 0
    shift_ok = 0
    shift_vanish_ok = 0
    for _ in range(TRIALS):
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        if P1[0] == P2[0]:
            P2 = pool[(rng.randrange(len(pool)) + 1) % len(pool)]
        P3 = aff_neg(aff_add(P1, P2, p), p)
        if P3 is None:
            P3 = pool[rng.randrange(len(pool))]
            P1 = aff_neg(aff_add(P2, P3, p), p)
        if P3 is None:
            continue
        x1, x2, x3 = P1[0], P2[0], P3[0]
        lhs = norm_lhs(b, beta, x1, x2, x3, p)
        rhs = norm_rhs(b, beta, x1, x2, x3, p)
        if lhs == rhs:
            base_ok += 1
        else:
            violations += 1
        if lhs == 0 and rhs == 0:
            base_vanish_ok += 1
        else:
            violations += 1
        # Orbit shifts phi^i(P1) + P2_i + P3_i = O.
        Q = P1
        for i in range(3):
            P2i = pool[rng.randrange(len(pool))]
            P3i = aff_neg(aff_add(Q, P2i, p), p)
            if P3i is None:
                P2i = pool[(rng.randrange(len(pool)) + 1) % len(pool)]
                P3i = aff_neg(aff_add(Q, P2i, p), p)
            if P3i is None:
                continue
            xi = Q[0]
            x2i, x3i = P2i[0], P3i[0]
            lhsi = norm_lhs(b, beta, xi, x2i, x3i, p)
            rhsi = norm_rhs(b, beta, xi, x2i, x3i, p)
            if lhsi == rhsi:
                shift_ok += 1
            else:
                violations += 1
            if lhsi == 0 and rhsi == 0:
                shift_vanish_ok += 1
            else:
                violations += 1
            Q = phi_point(Q, beta, p)

    # Exact norm identity on 100 non-vanishing random x-triples.
    nz_ok = 0
    nz_attempts = 0
    while nz_ok < NONZERO_TRIALS and nz_attempts < 5000:
        nz_attempts += 1
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        P3 = pool[rng.randrange(len(pool))]
        x1, x2, x3 = P1[0], P2[0], P3[0]
        lhs = norm_lhs(b, beta, x1, x2, x3, p)
        rhs = norm_rhs(b, beta, x1, x2, x3, p)
        if lhs != rhs:
            violations += 1
        elif lhs != 0:
            nz_ok += 1

    if not (eq_ok == TRIALS and orbit_ok == orbit_total
            and base_ok == TRIALS and base_vanish_ok == TRIALS
            and shift_ok == 3 * TRIALS and shift_vanish_ok == 3 * TRIALS
            and nz_ok == NONZERO_TRIALS):
        violations += 1

    out.update({
        f"{name}_p_prime_ok": p_prime,
        f"{name}_r_prime_ok": r_prime,
        f"{name}_beta_hex": hex(beta) if beta is not None else "-1",
        f"{name}_beta_quadratic_ok": beta_ok,
        f"{name}_diag_equiv_ok": eq_ok,
        f"{name}_orbit_vanish_ok": orbit_ok,
        f"{name}_orbit_total": orbit_total,
        f"{name}_base_descent_ok": base_ok,
        f"{name}_base_vanish_ok": base_vanish_ok,
        f"{name}_shift_descent_ok": shift_ok,
        f"{name}_shift_vanish_ok": shift_vanish_ok,
        f"{name}_nonzero_descent_ok": nz_ok,
    })
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8743",
        "theorem": "ECDLP.R410J0.H2",
        "trials_per_curve": TRIALS,
        "nonzero_trials_per_curve": NONZERO_TRIALS,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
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

    # secp256k1
    p, b, r = SECP_P, 7, SECP_N
    g_on = on_curve(SECP_G, p, b)
    negG = aff_neg(SECP_G, p)
    order_ok = (aff_mul_unreduced(r, SECP_G, p) is None
                and aff_mul_unreduced(r - 1, SECP_G, p) == negG)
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
        "secp_pool_points": len(pool),
    })
    if not (g_on and order_ok):
        violations += 1

    total_diag = sum(out[f"{nm}_diag_equiv_ok"]
                     for nm in ("c0", "c1", "c2", "secp"))
    total_orbit = sum(out[f"{nm}_orbit_vanish_ok"]
                      for nm in ("c0", "c1", "c2", "secp"))
    total_base = sum(out[f"{nm}_base_descent_ok"]
                     for nm in ("c0", "c1", "c2", "secp"))
    total_shift = sum(out[f"{nm}_shift_descent_ok"]
                      for nm in ("c0", "c1", "c2", "secp"))
    out.update({
        "total_diag_equiv_ok": total_diag,
        "total_orbit_vanish_ok": total_orbit,
        "total_base_descent_ok": total_base,
        "total_shift_descent_ok": total_shift,
        "violations": violations,
        "ok": (
            violations == 0
            and out["c0_orbit_vanish_ok"] == out["c0_orbit_total"]
            and out["c0_orbit_total"] == 966
            and total_diag == 4 * TRIALS
            and total_base == 4 * TRIALS
            and total_shift == 12 * TRIALS
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8743 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
