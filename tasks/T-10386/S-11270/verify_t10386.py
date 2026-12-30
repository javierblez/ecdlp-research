#!/usr/bin/env python3
"""T-10386: Rational Velu 5-isogenies and quarter-field interval factor bases.

Pure-standard-library deterministic verification:
  1. Construct the first 16 primes p >= 1009 carrying a curve E: y^2=x^3+x+b
     with prime order r (r != p, r > 5) and a Gal(F_{p^2}/F_p)-stable cyclic
     5-torsion kernel whose x-coordinates form an irreducible quadratic factor
     of psi_5(x).
  2. Build the rational Velu 5-isogeny phi: E -> E' and verify E'(F_p)
     membership, exact bijectivity, homomorphism on 100 deterministic pairs,
     and phi([n]G) = [n]phi(G) for all 1 <= n < r.
  3. Compare the quarter-field +/-pair overlap K against the exact
     hypergeometric null and print the per-curve table plus pooled Stouffer Z.
"""
import json
import math
import sys
from fractions import Fraction

# ---------- polynomial arithmetic over F_p, coefficients low -> high ----------

def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def degree(a):
    a = trim(a[:])
    return -1 if (len(a) == 1 and a[0] == 0) else len(a) - 1

def poly_add(a, b, p):
    n = max(len(a), len(b))
    c = [0] * n
    for i in range(len(a)):
        c[i] = (c[i] + a[i]) % p
    for i in range(len(b)):
        c[i] = (c[i] + b[i]) % p
    return trim(c)

def poly_sub(a, b, p):
    n = max(len(a), len(b))
    c = [0] * n
    for i in range(len(a)):
        c[i] = (c[i] + a[i]) % p
    for i in range(len(b)):
        c[i] = (c[i] - b[i]) % p
    return trim(c)

def poly_mul(a, b, p):
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [0]
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                c[i + j] = (c[i + j] + ai * bj) % p
    return trim(c)

def poly_divmod(a, b, p):
    a = trim(a[:])
    b = trim(b[:])
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError
    inv_lc = pow(b[-1], p - 2, p)
    if len(a) < len(b):
        return [0], a
    q = [0] * (len(a) - len(b) + 1)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        d = len(a) - len(b)
        coef = a[-1] * inv_lc % p
        q[d] = coef
        if coef:
            for i in range(len(b)):
                a[d + i] = (a[d + i] - coef * b[i]) % p
        trim(a)
    return trim(q), a

def poly_mod(a, m, p):
    return poly_divmod(a, m, p)[1]

def poly_monic(a, p):
    a = trim(a[:])
    if degree(a) < 0:
        return [0]
    inv = pow(a[-1], p - 2, p)
    return [(x * inv) % p for x in a]

def poly_gcd(a, b, p):
    a = trim(a[:])
    b = trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    return poly_monic(a, p)

def poly_powmod(base, exp, mod, p):
    res = [1]
    base = poly_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, base, p), mod, p)
        base = poly_mod(poly_mul(base, base, p), mod, p)
        exp >>= 1
    return res

def poly_eval(poly, x, p):
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % p
    return acc

def poly_deriv(poly, p):
    if len(poly) <= 1:
        return [0]
    return trim([(i * poly[i]) % p for i in range(1, len(poly))])

# ---------- 5-division polynomial and quadratic factor extraction ----------

def psi5_poly(a, b, p):
    # psi_5 = 32 f^2 T4 - psi_3^3, f = x^3 + a x + b
    f = [b % p, a % p, 0, 1]
    f2 = poly_mul(f, f, p)
    T4 = [(-8 * b * b - a * a * a) % p,
          (-4 * a * b) % p,
          (-5 * a * a) % p,
          (20 * b) % p,
          (5 * a) % p,
          0,
          1]
    psi3 = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3]
    term1 = poly_mul([32], poly_mul(f2, T4, p), p)
    psi3_3 = poly_mul(poly_mul(psi3, psi3, p), psi3, p)
    return poly_monic(poly_sub(term1, psi3_3, p), p)

def equal_degree_split(f, p):
    """Split monic f (product of distinct monic irreducible quadratics) into quadratics."""
    f = poly_monic(f, p)
    d = degree(f)
    if d == 2:
        return [f]
    if d <= 0:
        return []
    exp = (p * p - 1) // 2
    for trial in range(2):
        c = 0
        while c < p:
            a = [c % p, 1] if trial == 0 else [c % p, 0, 1]
            t = poly_sub(poly_powmod(a, exp, f, p), [1], p)
            h = poly_gcd(f, t, p)
            dh = degree(h)
            if 0 < dh < d:
                q, _ = poly_divmod(f, h, p)
                return equal_degree_split(h, p) + equal_degree_split(q, p)
            c += 1
    raise RuntimeError("equal-degree quadratic splitting failed")

def fp2_mul(x, y, s1, s2, p):
    # F_{p^2} = F_p[t]/(t^2 - s1 t + s2)
    u1, v1 = x
    u2, v2 = y
    return ((u1 * u2 - s2 * v1 * v2) % p,
            (u1 * v2 + u2 * v1 + s1 * v1 * v2) % p)

def fp2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

def fp2_sub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)

def fp2_inv(x, s1, s2, p):
    u, v = x
    norm = (u * u + s1 * u * v + s2 * v * v) % p
    invn = pow(norm, p - 2, p)
    return (((u + v * s1) * invn) % p, ((-v) * invn) % p)

def fp2_div(x, y, s1, s2, p):
    return fp2_mul(x, fp2_inv(y, s1, s2, p), s1, s2, p)

def fp2_scalar(c, p):
    return (c % p, 0)

def fp2_x_double(x, a, b, s1, s2, p):
    # x([2]P) = (x^4 - 2 a x^2 - 8 b x + a^2) / (4 (x^3 + a x + b))
    x2 = fp2_mul(x, x, s1, s2, p)
    x3 = fp2_mul(x2, x, s1, s2, p)
    x4 = fp2_mul(x2, x2, s1, s2, p)
    num = x4
    num = fp2_add(num, fp2_mul(fp2_scalar(-2 * a, p), x2, s1, s2, p), p)
    num = fp2_add(num, fp2_mul(fp2_scalar(-8 * b, p), x, s1, s2, p), p)
    num = fp2_add(num, fp2_scalar(a * a, p), p)
    den = fp2_add(x3, fp2_add(fp2_mul(fp2_scalar(a, p), x, s1, s2, p),
                              fp2_scalar(b, p), p), p)
    den = fp2_mul(fp2_scalar(4, p), den, s1, s2, p)
    return fp2_div(num, den, s1, s2, p)

def factor_defines_stable_kernel(h, a, b, p):
    # h = x^2 + c1 x + c0 => h = (x-x1)(x-x2) with s1=x1+x2, s2=x1*x2
    c0 = h[0] % p
    c1 = h[1] % p
    s1 = (-c1) % p
    s2 = c0
    t = (0, 1)                     # root x1 = t in F_{p^2}
    x2 = ((s1) % p, (-1) % p)      # other root s1 - t
    return fp2_x_double(t, a, b, s1, s2, p) == x2, s1, s2

def find_valid_quadratic_kernel(a, b, p):
    psi = psi5_poly(a, b, p)
    xp = poly_powmod([0, 1], p, psi, p)
    linear_part = poly_gcd(psi, poly_sub(xp, [0, 1], p), p)
    if degree(linear_part) > 0:
        return None, {"linear_deg": degree(linear_part), "quad_factors": 0, "valid": 0}
    xp2 = poly_powmod(xp, p, psi, p)
    g = poly_gcd(psi, poly_sub(xp2, [0, 1], p), p)
    if degree(g) < 2:
        return None, {"linear_deg": 0, "quad_factors": 0, "valid": 0}
    facs = equal_degree_split(g, p)
    valid = []
    for h in facs:
        ok, s1, s2 = factor_defines_stable_kernel(h, a, b, p)
        if ok:
            valid.append((s1, s2))
    if not valid:
        return None, {"linear_deg": 0, "quad_factors": len(facs), "valid": 0}
    valid.sort()
    return valid[0], {"linear_deg": 0, "quad_factors": len(facs), "valid": len(valid)}

# ---------- finite-field, primality, point counting ----------

def primes_from(n, count_limit=5000):
    # Enough primes above n; sieve modest bound.
    bound = max(20000, n + 20000)
    sieve = bytearray(b"\x01") * (bound + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(bound ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:bound + 1:i] = b"\x00" * (((bound - i * i) // i) + 1)
    return [i for i in range(n, bound + 1) if sieve[i]][:count_limit]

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

def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r

def count_points(a, b, p, qr):
    s = 0
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        if v:
            s += 1 if qr[v] else -1
    return p + 1 + s

def enumerate_points(a, b, p):
    pts = []
    for x in range(p):
        f = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(f, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts

# ---------- elliptic-curve group law ----------

def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(n, P, a, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R

# ---------- Velu 5-isogeny <-> rational functions over F_p ----------

def velu5_data(s1, s2, a, b, p):
    # Codomain coefficients: v = sum t_Q, w = sum (u_Q + x_Q t_Q)
    v = (6 * (s1 * s1 - 2 * s2) + 4 * a) % p
    w = (10 * (s1 * s1 % p * s1 - 3 * s1 * s2) + 6 * a * s1 + 8 * b) % p
    a2 = (a - 5 * v) % p
    b2 = (b - 7 * w) % p
    # D = (x-x1)(x-x2) = x^2 - s1 x + s2
    D = [s2 % p, (-s1) % p, 1]
    D2 = poly_mul(D, D, p)
    # N1/D = sum_i t_i/(x-x_i), t_i = 6 x_i^2 + 2a
    N1 = [(-s1 * (6 * s2 + 2 * a)) % p, v % p]
    # N2 = numerator of sum_i u_i/(x-x_i)^2, u_i = 4(x_i^3+a x_i+b)
    n2_x2 = (4 * (s1 * s1 % p * s1 - 3 * s1 * s2 + a * s1 + 2 * b)) % p
    n2_x1 = (-8 * (s2 * (s1 * s1 - 2 * s2) + 2 * a * s2 + b * s1)) % p
    n2_x0 = (4 * (s2 * s2 % p * s1 + a * s2 * s1 + b * (s1 * s1 - 2 * s2))) % p
    N2 = [n2_x0, n2_x1, n2_x2]
    # X(x) = x + N1/D + N2/D^2 = P(x)/Q(x)
    P = poly_add(poly_mul([0, 1], D2, p), poly_mul(N1, D, p), p)
    P = poly_add(P, N2, p)
    Q = D2
    # Yfactor = dX/dx = (P' Q - P Q') / Q^2
    Pp = poly_deriv(P, p)
    Qp = poly_deriv(Q, p)
    Ynum = poly_sub(poly_mul(Pp, Q, p), poly_mul(P, Qp, p), p)
    return a2, b2, P, Q, Ynum

def velu_eval(x, y, P, Q, Ynum, p):
    Qv = poly_eval(Q, x, p)
    invQ = pow(Qv, p - 2, p)
    X = poly_eval(P, x, p) * invQ % p
    invQ2 = invQ * invQ % p
    Y = y * poly_eval(Ynum, x, p) % p * invQ2 % p
    return (X, Y)

# ---------- main ----------

def main():
    TARGET = 16
    curves = []
    for p in primes_from(1009):
        qr = bytearray(p)
        for x in range(1, p):
            qr[x * x % p] = 1
        chosen = None
        for b in range(1, p):
            if (4 + 27 * b * b) % p == 0:
                continue
            r = count_points(1, b, p, qr)
            if r <= 5 or r == p or not is_prime(r):
                continue
            ker, kerr = find_valid_quadratic_kernel(1, b, p)
            if ker is None:
                continue
            s1, s2 = ker
            chosen = {"p": p, "a": 1, "b": b, "r": r, "sigma1": s1,
                      "sigma2": s2, "kernel_info": kerr}
            break
        if chosen is not None:
            curves.append(chosen)
            if len(curves) == TARGET:
                break

    table = []
    total_hom_checks = 0
    total_dlp_checks = 0
    total_violations = 0
    for idx, c in enumerate(curves, 1):
        p = c["p"]
        a = c["a"]
        b = c["b"]
        r = c["r"]
        s1 = c["sigma1"]
        s2 = c["sigma2"]
        a2, b2, P, Q, Ynum = velu5_data(s1, s2, a, b, p)
        c["a_prime"] = a2
        c["b_prime"] = b2

        # Enumerate both groups exactly.
        E_pts = enumerate_points(a, b, p)
        Ep_pts = enumerate_points(a2, b2, p)
        if len(E_pts) != r - 1 or len(Ep_pts) != r - 1:
            total_violations += 1
        Ep_set = set(Ep_pts)

        # Full map + E'(F_p) membership + exact bijectivity.
        phi_map = {None: None}
        image = set()
        eq_viol = 0
        mem_viol = 0
        for pt in E_pts:
            q = velu_eval(pt[0], pt[1], P, Q, Ynum, p)
            phi_map[pt] = q
            if (q[1] * q[1] - (q[0] * q[0] % p * q[0] + a2 * q[0] + b2)) % p != 0:
                eq_viol += 1
            if q not in Ep_set:
                mem_viol += 1
            image.add(q)
        bij_viol = abs(len(image) - (r - 1))
        if len(image) != r - 1:
            bij_viol = 1
        total_violations += eq_viol + mem_viol + bij_viol

        # Deterministic generator G: lexicographically smallest affine point.
        G = min(E_pts)
        Gp = phi_map[G]
        # DLP preservation for every 1 <= n < r.
        dlp_viol = 0
        curE = None
        curEp = None
        for n in range(1, r):
            curE = ec_add(curE, G, a, p)
            curEp = ec_add(curEp, Gp, a2, p)
            if phi_map[curE] != curEp:
                dlp_viol += 1
        total_dlp_checks += r - 1
        total_violations += dlp_viol

        # Homomorphism on 100 deterministic pairs.
        hom_viol = 0
        for i in range(1, 101):
            n1 = (i * i * 7 + 3 * i + 11) % r
            n2 = (i * 53 + 17) % r
            if n1 == 0:
                n1 = 1
            if n2 == 0:
                n2 = 1
            P1 = ec_mul(n1, G, a, p)
            P2 = ec_mul(n2, G, a, p)
            lhs = phi_map[ec_add(P1, P2, a, p)]
            rhs = ec_add(phi_map[P1], phi_map[P2], a2, p)
            if lhs != rhs:
                hom_viol += 1
        total_hom_checks += 100
        total_violations += hom_viol

        # Quarter-field interval factor bases and +/- pair overlap.
        B = p // 4
        F_E = [pt for pt in E_pts if pt[0] < B]
        F_Ep = [pt for pt in Ep_pts if pt[0] < B]
        F_Ep_set = set(F_Ep)
        phi_F = {phi_map[pt] for pt in F_E}
        inter = phi_F & F_Ep_set
        if len(inter) % 2 != 0:
            total_violations += 1
        K = len(inter) // 2
        M = len(F_E) // 2
        Mp = len(F_Ep) // 2
        N = (r - 1) // 2
        mu_frac = Fraction(M * Mp, N)
        var_frac = Fraction(M * Mp * (N - M) * (N - Mp), N * N * (N - 1))
        mu = float(mu_frac)
        sigma = math.sqrt(float(var_frac))
        z = (K - mu) / sigma
        row = {
            "index": idx,
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "sigma1": s1,
            "sigma2": s2,
            "a_prime": a2,
            "b_prime": b2,
            "quad_factors": c["kernel_info"]["quad_factors"],
            "valid_kernels": c["kernel_info"]["valid"],
            "N": N,
            "M": M,
            "M_prime": Mp,
            "K": K,
            "mu": mu,
            "sigma": sigma,
            "z": z,
            "violations": {
                "curve_eq": eq_viol,
                "membership": mem_viol,
                "bijectivity": bij_viol,
                "homomorphism_100": hom_viol,
                "dlp_all_n": dlp_viol,
            },
        }
        table.append(row)
        print("curve %2d: p=%d b=%d r=%d (s1,s2)=(%d,%d) N=%d M=%d M'=%d K=%d z=%.6f"
              % (idx, p, b, r, s1, s2, N, M, Mp, K, z), flush=True)

    max_abs_z = max(abs(row["z"]) for row in table)
    pooled_Z = sum(row["z"] for row in table) / math.sqrt(len(table))
    clause1 = (len(curves) == TARGET and total_violations == 0)
    clause2 = (max_abs_z <= 3.0)
    clause3 = (abs(pooled_Z) <= 2.5)
    supports = clause1 and clause2 and clause3
    out = {
        "ok": True,
        "curves_certified": len(curves),
        "total_violations": total_violations,
        "homomorphism_checks": total_hom_checks,
        "dlp_checks": total_dlp_checks,
        "max_abs_z": round(max_abs_z, 6),
        "pooled_Z": round(pooled_Z, 6),
        "clause1": clause1,
        "clause2": clause2,
        "clause3": clause3,
        "supports_hypothesis": supports,
        "table": table,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    return 0

if __name__ == "__main__":
    sys.exit(main())
