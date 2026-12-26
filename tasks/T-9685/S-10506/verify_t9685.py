#!/usr/bin/env python3
"""
T-9685: Root count and valid curve-lift rate of S_3(x, x^2, x_R) = 0
on prime-order E(F_p). Pure-stdlib verification.

Curve suite (prime-order, non-anomalous, E_i : y^2 = x^3 + x + b_i):
  E1: p=4001,  a=1, b=27, r=4019
  E2: p=8009,  a=1, b=77, r=7919
  E3: p=12007, a=1, b=28, r=12043
  E4: p=16001, a=1, b=26, r=15859

Protocol:
  1. Verify |E_i(F_p)| = r_i via Legendre-symbol point counting (no sqrt needed).
  2. Sample N=500 distinct target x-coordinates x_R of R in E_i(F_p)\{O},
     deterministic seed 20261226, without replacement.
  (O denotes the point at infinity.)
  3. For each x_R form g_{x_R}(x) = S_3(x, x^2, x_R) (monic degree 6),
     find all distinct F_p roots via gcd(g, x^p - x) = gcd(g, x^p mod g - x)
     then Cantor-Zassenhaus linear splitting.
  4. u(x_R) = # distinct F_p roots; v(x_R) = # valid curve-lifting roots
     (both y1^2=x^3+ax+b and y2^2=x^6+a x^2+b residues, and
     lifted P1=(x,y1), P2=(x^2,y2) satisfy ±P1 ± P2 = R).
  5. Report mean u_i, mean v_i, SE_i, z_i = (mean_v - 0.25)/SE_i and
     CONFIRMED/REFUTED verdict vs |z_i| >= 3.0 on at least 3 of 4 curves.

Pure Python, runs well under 60 s. Output unbuffered.
"""
import random
import json
import math
import sys
import time

SEED = 20261226
N = 500

CURVES = [
    {"id": "E1", "p": 4001,  "a": 1, "b": 27, "r": 4019},
    {"id": "E2", "p": 8009,  "a": 1, "b": 77, "r": 7919},
    {"id": "E3", "p": 12007, "a": 1, "b": 28, "r": 12043},
    {"id": "E4", "p": 16001, "a": 1, "b": 26, "r": 15859},
]


def log(msg):
    print(msg, flush=True)


# ----------------------------------------------------------------------
# Finite field helpers
# ----------------------------------------------------------------------
def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    return -1 if e == p - 1 else 1


def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    M = S
    c = pow(z, Q, p)
    t = pow(a, Q, p)
    R = pow(a, (Q + 1) // 2, p)
    while True:
        if t == 1:
            return R
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(M - i - 1):
            b = (b * b) % p
        R = (R * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        M = i


# ----------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (short Weierstrass y^2 = x^3 + ax + b)
# ----------------------------------------------------------------------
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
        m = ((3 * x1 * x1 + a) % p) * pow(2 * y1, p - 2, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


# ----------------------------------------------------------------------
# Polynomials over F_p, coefficients low-to-high degree.
# ----------------------------------------------------------------------
def poly_trim(f):
    f = list(f)
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_sub(f, g, p):
    n = max(len(f), len(g))
    r = list(f) + [0] * (n - len(f))
    for i in range(len(g)):
        r[i] = (r[i] - g[i]) % p
    return poly_trim(r)


def poly_mul(f, g, p):
    if f == [0] or g == [0]:
        return [0]
    r = [0] * (len(f) + len(g) - 1)
    for i in range(len(f)):
        fi = f[i]
        if fi == 0:
            continue
        for j in range(len(g)):
            r[i + j] = (r[i + j] + fi * g[j]) % p
    return poly_trim(r)


def poly_mod(f, g, p):
    f = poly_trim(f[:])
    dg = len(g) - 1
    if dg == 0:
        # constant nonzero divisor divides everything with remainder 0
        return [0] if g[0] != 0 else f
    inv_lead = pow(g[-1], p - 2, p)
    while len(f) - 1 >= dg:
        c = (f[-1] * inv_lead) % p
        if c != 0:
            shift = len(f) - 1 - dg
            for j in range(len(g)):
                f[shift + j] = (f[shift + j] - c * g[j]) % p
            f[-1] = 0
        while len(f) > 1 and f[-1] == 0:
            f.pop()
        if len(f) - 1 < dg:
            break
    return f if f else [0]


def poly_divmod(f, g, p):
    f = poly_trim(f[:])
    dg = len(g) - 1
    inv_lead = pow(g[-1], p - 2, p)
    q = [0] * max(1, len(f) - dg)
    while len(f) - 1 >= dg and not (len(f) == 1 and f[0] == 0):
        c = (f[-1] * inv_lead) % p
        shift = len(f) - 1 - dg
        q[shift] = c
        for j in range(len(g)):
            f[shift + j] = (f[shift + j] - c * g[j]) % p
        while len(f) > 1 and f[-1] == 0:
            f.pop()
        if len(f) - 1 < dg:
            break
    return poly_trim(q), (f if f else [0])


def poly_gcd(f, g, p):
    f = poly_trim(f[:])
    g = poly_trim(g[:])
    while g != [0]:
        f, g = g, poly_mod(f, g, p)
    inv = pow(f[-1], p - 2, p)
    return [(c * inv) % p for c in f]


def poly_powmod(base, exp, modpoly, p):
    result = [1]
    b = poly_trim(base[:])
    while exp > 0:
        if exp & 1:
            result = poly_mod(poly_mul(result, b, p), modpoly, p)
        b = poly_mod(poly_mul(b, b, p), modpoly, p)
        exp >>= 1
    return result


def split_linear(f, p, rng):
    """f monic squarefree over F_p splitting into linear factors -> list of roots."""
    f = poly_trim(f[:])
    d = len(f) - 1
    if d == 0:
        return []
    if d == 1:
        return [((-f[0]) % p) * pow(f[1], p - 2, p) % p]
    while True:
        t = rng.randrange(p)
        w = poly_powmod([t % p, 1], (p - 1) // 2, f, p)
        g1 = poly_gcd(f, poly_sub(w, [1], p), p)
        d1 = len(g1) - 1
        if 0 < d1 < d:
            g2, _rem = poly_divmod(f, g1, p)
            return split_linear(g1, p, rng) + split_linear(g2, p, rng)


# ----------------------------------------------------------------------
# Semaev S_3 specialization: g(x) = S_3(x, x^2, x_R) (monic degree 6).
# ----------------------------------------------------------------------
def semaev3_spec_coeffs(x_R, a, b, p):
    x_R %= p
    x2 = (x_R * x_R) % p
    c0 = (a * a - 4 * b * x_R) % p
    c1 = (-2 * a * x_R - 4 * b) % p
    c2 = (x2 - 2 * a * x_R - 4 * b) % p
    c3 = (-2 * x2 - 2 * a) % p
    c4 = (x2 - 2 * x_R) % p
    c5 = (-2 * x_R) % p
    c6 = 1 % p
    return [c0, c1, c2, c3, c4, c5, c6]


# ----------------------------------------------------------------------
# Curve: count points via Legendre symbol; sample target x-coordinates.
# ----------------------------------------------------------------------
def count_and_build_xmap(curve):
    """Returns (n_non_O_points, x_to_point) where x_to_point maps each x that
    occurs on the curve to ONE representative point (x, y)."""
    p = curve["p"]; a = curve["a"]; b = curve["b"]
    n = 0
    x_to_pt = {}
    for x in range(p):
        rhs = ((x * x) % p * x + a * x + b) % p
        lr = legendre(rhs, p)
        if lr == 0:
            n += 1
            x_to_pt[x] = (x, 0)
        elif lr == 1:
            n += 2
            y = tonelli_shanks(rhs, p)
            x_to_pt.setdefault(x, (x, y))
    return n, x_to_pt


# ----------------------------------------------------------------------
# Valid curve-lift check
# ----------------------------------------------------------------------
def valid_lift(xroot, x_R, a, b, p, R, Rneg):
    x2 = (xroot * xroot) % p
    rhs1 = ((xroot * xroot) % p * xroot + a * xroot + b) % p
    rhs2 = ((x2 * x2) % p * x2 + a * x2 + b) % p
    if legendre(rhs1, p) != 1 or legendre(rhs2, p) != 1:
        return False
    y1 = tonelli_shanks(rhs1, p)
    y2 = tonelli_shanks(rhs2, p)
    if y1 is None or y2 is None:
        return False
    P1s = [(xroot, y1), (xroot, (-y1) % p)]
    P2s = [(x2, y2), (x2, (-y2) % p)]
    for P1 in P1s:
        for P2 in P2s:
            s = ec_add(P1, P2, a, p)
            if s == R or s == Rneg:
                return True
    return False


# ----------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------
def main():
    rng = random.Random(SEED)
    t0 = time.time()
    curve_results = []
    confirmed_count = 0

    for ci, curve in enumerate(CURVES):
        p = curve["p"]; a = curve["a"]; b = curve["b"]; r = curve["r"]
        log(f"## {curve['id']}: p={p}, a={a}, b={b}, r={r}")

        n_pts, x_to_pt = count_and_build_xmap(curve)
        order_ok = (1 + n_pts == r)
        log(f"  |E(F_p)| = 1 + {n_pts} = {1 + n_pts}  order verify: {'OK' if order_ok else 'FAIL'} (expected {r})")
        if not order_ok:
            log("  ORDER MISMATCH — skipping curve.")
            curve_results.append({
                "curve": curve["id"], "p": p, "a": a, "b": b, "r": r,
                "order_verified": False,
            })
            continue

        distinct_xs = sorted(x_to_pt.keys())
        sampled_xs = rng.sample(distinct_xs, N)
        log(f"  sampled {len(sampled_xs)} distinct target x-coordinates")

        u_vals = []
        v_vals = []
        lift_checked = 0
        lift_ok = 0
        for k, x_R in enumerate(sampled_xs):
            R = x_to_pt[x_R]
            Rneg = ec_neg(R, p)
            g = semaev3_spec_coeffs(x_R, a, b, p)
            h = poly_powmod([0, 1], p, g, p)              # x^p mod g
            g1 = poly_gcd(g, poly_sub(h, [0, 1], p), p)   # gcd(g, x^p - x)
            u = len(g1) - 1
            u_vals.append(u)
            roots = split_linear(g1, p, rng) if u > 0 else []
            v = 0
            for xroot in roots:
                lift_checked += 1
                if valid_lift(xroot, x_R, a, b, p, R, Rneg):
                    v += 1
                    lift_ok += 1
            v_vals.append(v)
            if (k + 1) % 50 == 0:
                log(f"  processed {k + 1}/{N} targets (u_sum={sum(u_vals)}, v_sum={sum(v_vals)})")

        mean_u = sum(u_vals) / N
        mean_v = sum(v_vals) / N
        var_v = sum((v - mean_v) ** 2 for v in v_vals) / (N - 1)
        se = math.sqrt(var_v / N) if N > 1 else 0.0
        z = (mean_v - 0.25) / se if se > 0 else 0.0
        threshold_met = abs(z) >= 3.0
        if threshold_met:
            confirmed_count += 1
        verdict_curve = "CONFIRMED" if threshold_met else "refuted (below threshold)"

        log(f"  mean u = {mean_u:.6f}  (generic baseline 1.0)")
        log(f"  mean v = {mean_v:.6f}  (random baseline 0.25)")
        log(f"  sample var(v) = {var_v:.6f}")
        log(f"  SE(v) = {se:.6f}")
        log(f"  z = ({mean_v:.6f} - 0.25) / {se:.6f} = {z:.6f}")
        log(f"  |z| >= 3.0 ? {threshold_met}  ->  {verdict_curve}")
        log(f"  lift checks: {lift_checked}, valid lifts: {lift_ok}")
        log("")

        curve_results.append({
            "curve": curve["id"], "p": p, "a": a, "b": b, "r": r,
            "order_verified": True, "N": N,
            "mean_u": mean_u, "mean_v": mean_v, "var_v": var_v,
            "se": se, "z": z, "threshold_met": threshold_met,
        })

    final_verdict = "CONFIRMED" if confirmed_count >= 3 else "REFUTED"
    log("# Verdict")
    log(f"Curves with |z| >= 3.0: {confirmed_count} of 4")
    log(f"Hypothesis (|z_i| >= 3.0 on at least 3 of 4 curves): {final_verdict}")
    log("")
    log("Elapsed: %.2f s" % (time.time() - t0))

    result = {
        "ok": True,
        "seed": SEED,
        "N": N,
        "curves": curve_results,
        "confirmed_count": confirmed_count,
        "verdict": final_verdict,
        "hypothesis": "|z_i| >= 3.0 on at least 3 of 4 curves",
        "elapsed_s": round(time.time() - t0, 3),
    }
    print(json.dumps(result))


if __name__ == "__main__":
    main()
