#!/usr/bin/env python3
"""T-10092: exact 2D Gauss GLV lattice reduction and Babai decomposition
benchmark on pseudo-Mersenne j=0 curves y^2 = x^3 + b over F_p.

Pure Python standard library; self-contained; prints a per-curve table and a
final scalar-key JSON line ECDLP_RESULT_JSON: {...}.
"""
import json
import math
import random
import sys
import time

# ---------------------------------------------------------------------------
# Basic number theory
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            continue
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


def sqrt_mod(a, p):
    """Tonelli-Shanks square root modulo odd prime p; None if nonsquare."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def sum_sq_3(p):
    """Find a,b with p=a^2+3b^2 and a == 1 (mod 3) (for p==1 mod 3)."""
    t = sqrt_mod(p - 3, p)
    if t is None:
        raise ValueError("p is not 1 mod 3 or -3 nonsquare")
    for root in (t, p - t):
        r0, r1 = p, root
        while r1 * r1 > p:
            r0, r1 = r1, r0 % r1
        a = r1
        rem = p - a * a
        if rem >= 0 and rem % 3 == 0:
            b2 = rem // 3
            b = math.isqrt(b2)
            if b * b == b2:
                if a % 3 != 1:
                    a = -a
                return a, b
    raise ValueError("Cornacchia representation failed")

# ---------------------------------------------------------------------------
# Curve arithmetic: y^2 = x^3 + b (a=0), Jacobian coordinates
# ---------------------------------------------------------------------------

INF = None


def jac_double(P, p):
    X, Y, Z = P
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    YY = (Y * Y) % p
    S = (4 * X * YY) % p
    M = (3 * X * X) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * YY * YY) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_add(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1Z1 = (Z1 * Z1) % p
    Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p
    U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 * Z2Z2) % p
    S2 = (Y2 * Z1 * Z1Z1) % p
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    if H == 0:
        if R == 0:
            return jac_double(P, p)
        return (0, 1, 0)
    H2 = (H * H) % p
    H3 = (H * H2) % p
    U1H2 = (U1 * H2) % p
    X3 = (R * R - H3 - 2 * U1H2) % p
    Y3 = (R * (U1H2 - X3) - S1 * H3) % p
    Z3 = (H * Z1 * Z2) % p
    return (X3, Y3, Z3)


def to_affine(P, p):
    X, Y, Z = P
    if Z == 0:
        return INF
    z2 = (Z * Z) % p
    z3 = (z2 * Z) % p
    zi = pow(Z, -1, p)
    return ((X * zi * zi) % p, (Y * zi * zi * zi) % p)


def from_affine(P):
    if P is None:
        return (0, 1, 0)
    return (P[0], P[1], 1)


def scalar_mul(k, P, p):
    """Return affine k*P for integer k (supports negative)."""
    if P is None or k == 0:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = (0, 1, 0)
    Q = from_affine(P)
    while k:
        if k & 1:
            R = jac_add(R, Q, p)
        Q = jac_double(Q, p)
        k >>= 1
    return to_affine(R, p)


def find_point(p, b, x_start=1):
    """Find a non-infinity affine point on y^2=x^3+b, deterministic x scan."""
    x = x_start
    while x < x_start + 2000:
        rhs = (pow(x, 3, p) + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = sqrt_mod(rhs, p)
            if y is not None and y != 0:
                return (x % p, y)
        x += 1
    raise RuntimeError("no point found")

# ---------------------------------------------------------------------------
# CM order candidates and curve search
# ---------------------------------------------------------------------------

def trace_candidates(p):
    a, b = sum_sq_3(p)
    vals = [2 * a, -2 * a, a + 3 * b, -(a + 3 * b), a - 3 * b, -(a - 3 * b)]
    out = []
    for t in vals:
        if t not in out:
            out.append(t)
    return out


def find_prime_order_curve(p, seed):
    """Find deterministic b, trace t, prime order r, and generator P."""
    traces = trace_candidates(p)
    rng = random.Random(seed)
    # Try b values in a deterministic shuffled small range (1..64) then random.
    bs = list(range(1, 65))
    rng.shuffle(bs)
    for idx in range(4000):
        b = bs[idx] if idx < len(bs) else rng.randrange(1, p)
        b %= p
        if b == 0:
            continue
        cand_orders = []
        for t in traces:
            r = p + 1 - t
            if r > 3 and r % 3 == 1 and is_prime(r):
                cand_orders.append((t, r))
        if not cand_orders:
            continue
        # Find one point on curve.
        try:
            P = find_point(p, b, x_start=1 + (idx % 97))
        except RuntimeError:
            continue
        # Identify which prime candidate annihilates P.
        found = None
        for t, r in cand_orders:
            if scalar_mul(r, P, p) is None:
                found = (t, r)
                break
        if found is None:
            continue
        t, r = found
        # Verify r*P=O and P nonzero (already), and (r+? no) direct.
        # Ensure P is a generator of the prime order group: any non-O point is.
        if scalar_mul(r, P, p) is not None:
            continue
        return b, t, r, P
    raise RuntimeError(f"could not find prime-order curve for p={p}")

# ---------------------------------------------------------------------------
# 2D Gauss reduction, Eisenstein norm, GLV eigenvalue, Babai
# ---------------------------------------------------------------------------

def nearest_div(num, den):
    if den < 0:
        num = -num
        den = -den
    return (2 * num + den) // (2 * den)


def gauss_reduce(b1, b2):
    """Exact 2D Gauss reduction under Euclidean squared norm."""
    while True:
        n1 = b1[0] * b1[0] + b1[1] * b1[1]
        n2 = b2[0] * b2[0] + b2[1] * b2[1]
        if n2 < n1:
            b1, b2 = b2, b1
            n1, n2 = n2, n1
        dot = b1[0] * b2[0] + b1[1] * b2[1]
        q = nearest_div(dot, n1)
        if q == 0:
            return b1, b2
        b2 = (b2[0] - q * b1[0], b2[1] - q * b1[1])


def eis_norm(v):
    u, w = v
    return u * u - u * w + w * w


def find_lambda(r, P, beta, p):
    s = sqrt_mod(r - 3, r)
    if s is None:
        raise ValueError("no sqrt(-3) mod r")
    inv2 = pow(2, -1, r)
    roots = [((s - 1) * inv2) % r, ((-s - 1) * inv2) % r]
    phiP = ((beta * P[0]) % p, P[1])
    for lam in roots:
        if (lam * lam + lam + 1) % r != 0:
            continue
        if scalar_mul(lam, P, p) == phiP:
            return lam
    raise ValueError("no eigenvalue root matches phi(P)")


def babai_decompose(k, b1, b2, lam, r):
    """Babai rounding of t=(k,0) against reduced lattice basis rows b1,b2."""
    det = b1[0] * b2[1] - b1[1] * b2[0]
    if det == 0:
        raise ZeroDivisionError
    # Solve t = alpha*b1 + beta*b2 (real); round coefficients.
    # alpha = (t_x*b2y - t_y*b2x)/det, beta = (b1x*t_y - b1y*t_x)/det
    a_num = k * b2[1]
    b_num = -b1[1] * k
    alpha = nearest_div(a_num, det)
    bet = nearest_div(b_num, det)
    wx = alpha * b1[0] + bet * b2[0]
    wy = alpha * b1[1] + bet * b2[1]
    k1 = k - wx
    k2 = -wy
    if (k1 + k2 * lam - k) % r != 0:
        raise AssertionError("Babai congruence failed")
    return k1, k2


def main():
    t0 = time.time()
    ms = [16, 20, 24, 28, 32, 36, 42, 48]
    # Pseudo-Mersenne primes p=2^m-c ==1 mod 3: first valid small odd multiple of 3
    curves_spec = []
    for m in ms:
        found = None
        for c in range(3, 20000, 6):
            p = (1 << m) - c
            if p > 3 and p % 3 == 1 and is_prime(p):
                # Require at least one CM trace giving a prime order r == 1 mod 3.
                traces = trace_candidates(p)
                if any((p + 1 - t) > 3 and (p + 1 - t) % 3 == 1
                       and is_prime(p + 1 - t) for t in traces):
                    found = (m, c, p)
                    break
        if found is None:
            raise RuntimeError(f"no pseudo-Mersenne prime for m={m}")
        curves_spec.append(found)

    records = []
    global_min_ratio = float("inf")
    global_max_ratio = 0.0
    global_max_bound_ratio = 0.0
    global_min_area_ratio = float("inf")
    all_norm_ok = True
    all_bounds_ok = True
    all_babai_congruence_ok = True
    all_point_checks_ok = True
    all_beta_order3_ok = True
    all_lambda_eigen_ok = True
    all_gauss_reduced_ok = True
    all_hasse_prime_order_ok = True
    total_samples = 0

    for idx, (m, c, p) in enumerate(curves_spec):
        b, trace, r, P = find_prime_order_curve(p, seed=9000 + idx)
        # r is the order of the nonzero point P; Hasse upper bound < 2r
        # therefore forces the curve order to equal r exactly.
        hasse_ok = (2 * r > p + 1 + 2 * math.isqrt(p) + 1)
        if not hasse_ok:
            all_hasse_prime_order_ok = False
        # beta of exact order 3 in F_p^*
        beta = None
        g = 2
        while g < p:
            cand = pow(g, (p - 1) // 3, p)
            if cand != 1 and (cand * cand * cand) % p == 1:
                beta = cand
                break
            g += 1
        if beta is None:
            raise RuntimeError("no beta of order 3")
        beta_ok = (beta != 1 and (beta * beta * beta) % p == 1)
        if not beta_ok:
            all_beta_order3_ok = False
        lam = find_lambda(r, P, beta, p)
        lam_ok = ((lam * lam + lam + 1) % r == 0
                  and scalar_mul(lam, P, p) == ((beta * P[0]) % p, P[1]))
        if not lam_ok:
            all_lambda_eigen_ok = False
        # GLV kernel lattice L = <(r,0), (-lam,1)>.
        b1, b2 = gauss_reduce((r, 0), (-lam % r, 1))
        norm_b1 = eis_norm(b1)
        norm_r_ok = (norm_b1 == r)
        if not norm_r_ok:
            all_norm_ok = False
        # Verify lattice membership of reduced rows and determinant.
        if (b1[0] + b1[1] * lam) % r != 0 or (b2[0] + b2[1] * lam) % r != 0:
            raise AssertionError("reduced basis not in GLV lattice")
        det_abs = abs(b1[0] * b2[1] - b1[1] * b2[0])
        if det_abs != r:
            raise AssertionError("Gauss lattice determinant changed")
        eucl_sq = b1[0] * b1[0] + b1[1] * b1[1]
        eucl_sq2 = b2[0] * b2[0] + b2[1] * b2[1]
        dot12 = b1[0] * b2[0] + b1[1] * b2[1]
        gauss_ok = (eucl_sq <= eucl_sq2 and 2 * abs(dot12) <= eucl_sq)
        if not gauss_ok:
            all_gauss_reduced_ok = False
        lam_ratio = math.sqrt(eucl_sq / r)
        bounds_ok = (math.sqrt(2.0 / 3.0) - 1e-15 <= lam_ratio <= math.sqrt(2.0) + 1e-15)
        if not bounds_ok:
            all_bounds_ok = False
        global_min_ratio = min(global_min_ratio, lam_ratio)
        global_max_ratio = max(global_max_ratio, lam_ratio)

        # 1000 random scalars per curve.
        rng = random.Random(77000 + idx)
        max_abs = 0
        curve_point_ok = True
        phiP = ((beta * P[0]) % p, P[1])
        for _ in range(1000):
            k = rng.randrange(1, r)
            k1, k2 = babai_decompose(k, b1, b2, lam, r)
            if (k1 + k2 * lam - k) % r != 0:
                all_babai_congruence_ok = False
            max_abs = max(max_abs, abs(k1), abs(k2))
            lhs = scalar_mul(k, P, p)
            rhs = scalar_mul(k1, P, p)
            if k2 != 0:
                addend = scalar_mul(k2, phiP, p)
                rhs = to_affine(jac_add(from_affine(rhs), from_affine(addend), p), p)
            if lhs != rhs:
                curve_point_ok = False
        if not curve_point_ok:
            all_point_checks_ok = False
        bound_ratio = max_abs / math.sqrt(r)
        area_ratio = ((2 * max_abs + 1) ** 2) / r
        global_max_bound_ratio = max(global_max_bound_ratio, bound_ratio)
        global_min_area_ratio = min(global_min_area_ratio, area_ratio)
        total_samples += 1000
        rec = {
            "m": m,
            "c": c,
            "p": p,
            "b": b,
            "trace": trace,
            "r": r,
            "beta": beta,
            "lambda": lam,
            "gauss_b1": b1,
            "gauss_b2": b2,
            "eis_norm_b1": norm_b1,
            "lambda_ratio": lam_ratio,
            "bounds_ok": bounds_ok,
            "max_abs_k": max_abs,
            "bound_over_sqrt_r": bound_ratio,
            "box_area_ratio": area_ratio,
            "point_checks_ok": curve_point_ok,
        }
        records.append(rec)
        print(
            f"m={m} p={p} b={b} r={r} beta={beta} lambda={lam} "
            f"b1={b1} N={norm_b1} lam1/sqrt(r)={lam_ratio:.9f} "
            f"B={max_abs} B/sqrt(r)={bound_ratio:.9f} "
            f"(2B+1)^2/r={area_ratio:.9f} point_ok={curve_point_ok}"
        )

    # Final compact table and scalar-result JSON.
    print("SUMMARY_TABLE")
    print("m,p,r,b,trace,beta,lambda,b1x,b1y,norm_b1,lambda_ratio,max_abs_k,bound_over_sqrt_r,box_area_ratio,point_checks_ok")
    for rec in records:
        print(
            f"{rec['m']},{rec['p']},{rec['r']},{rec['b']},{rec['trace']},"
            f"{rec['beta']},{rec['lambda']},{rec['gauss_b1'][0]},"
            f"{rec['gauss_b1'][1]},{rec['eis_norm_b1']},"
            f"{rec['lambda_ratio']:.12f},{rec['max_abs_k']},"
            f"{rec['bound_over_sqrt_r']:.12f},{rec['box_area_ratio']:.12f},"
            f"{rec['point_checks_ok']}"
        )
    elapsed = time.time() - t0
    print(f"LOCAL_ELAPSED_SECONDS: {elapsed:.3f}")
    result = {
        "ok": True,
        "num_curves": len(records),
        "all_eis_norm_eq_r": all_norm_ok,
        "all_lambda_bounds_ok": all_bounds_ok,
        "all_babai_congruences_ok": all_babai_congruence_ok,
        "all_point_checks_ok": all_point_checks_ok,
        "all_beta_order3_ok": all_beta_order3_ok,
        "all_lambda_eigen_ok": all_lambda_eigen_ok,
        "all_gauss_reduced_ok": all_gauss_reduced_ok,
        "all_hasse_prime_order_ok": all_hasse_prime_order_ok,
        "total_samples": total_samples,
        "min_lambda_ratio": round(global_min_ratio, 12),
        "max_lambda_ratio": round(global_max_ratio, 12),
        "max_bound_over_sqrt_r": round(global_max_bound_ratio, 12),
        "min_box_area_ratio": round(global_min_area_ratio, 12),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
