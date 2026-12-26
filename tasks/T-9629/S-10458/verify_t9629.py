#!/usr/bin/env python3
"""T-9629 verification: LLL/Babai 2D GLV scalar decomposition norm ratios on
prime-order j = 0 CM curves. Pure stdlib Python, deterministic fixed seed."""
import json
import math
import random
from fractions import Fraction

# --- modular arithmetic -----------------------------------------------------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    M, c, t, R = S, pow(z, Q, p), pow(n, Q, p), pow(n, (Q + 1) // 2, p)
    while True:
        if t == 1:
            return R
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(M - i - 1):
            b = (b * b) % p
        R = (R * b) % p
        c = (b * b) % p
        t = (t * c) % p
        M = i

def modinv(a, p):
    return pow(a % p, p - 2, p)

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

# --- elliptic curve y^2 = x^3 + b over F_p ----------------------------------

def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1) * modinv(2 * y1, p) % p
    else:
        m = (y2 - y1) * modinv((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    if k < 0:
        return ec_neg(ec_mul(-k, P, p), p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R

def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

# --- 2D Lagrange-Gauss reduction -------------------------------------------

def lagrange_gauss(b1, b2):
    def n2(v):
        return v[0] * v[0] + v[1] * v[1]
    def dot(a, b):
        return a[0] * b[0] + a[1] * b[1]
    b1 = [int(b1[0]), int(b1[1])]
    b2 = [int(b2[0]), int(b2[1])]
    while True:
        if n2(b2) < n2(b1):
            b1, b2 = b2, b1
        mu = Fraction(dot(b1, b2), n2(b1))
        mu = int(round(mu))
        if mu == 0:
            return (b1[0], b1[1]), (b2[0], b2[1])
        b2[0] -= mu * b1[0]
        b2[1] -= mu * b1[1]

# --- Babai nearest-plane decomposition -------------------------------------

def babai(k, v1, v2):
    v1s = (Fraction(v1[0]), Fraction(v1[1]))
    v2 = (Fraction(v2[0]), Fraction(v2[1]))
    def dot(a, b):
        return a[0] * b[0] + a[1] * b[1]
    mu = dot(v2, v1s) / dot(v1s, v1s)
    v2s = (v2[0] - mu * v1s[0], v2[1] - mu * v1s[1])
    t = (Fraction(k), Fraction(0))
    c2 = int(round(dot(t, v2s) / dot(v2s, v2s)))
    t = (t[0] - c2 * v2[0], t[1] - c2 * v2[1])
    c1 = int(round(dot(t, v1s) / dot(v1s, v1s)))
    t = (t[0] - c1 * v1s[0], t[1] - c1 * v1s[1])
    assert t[0].denominator == 1 and t[1].denominator == 1
    return int(t[0]), int(t[1])

# --- main experiment ---------------------------------------------------------

CURVES = [
    {"id": "E1", "p": 4003, "b": 2,  "r": 4111, "beta": 822},
    {"id": "E2", "p": 8011, "b": 14, "r": 8191, "beta": 7921},
    {"id": "E3", "p": 12043, "b": 5,  "r": 11827, "beta": 8879},
    {"id": "E4", "p": 16069, "b": 2,  "r": 15823, "beta": 14117},
]

SEED = 9629
N = 1000
N_POINTS = 100

results = []

for C in CURVES:
    p, b, r, beta = C["p"], C["b"], C["r"], C["beta"]
    rec = {"curve": C["id"], "p": p, "b": b, "r": r, "beta": beta}
    # 1. verify r prime, beta^2 + beta + 1 = 0 mod p
    rec["r_is_prime"] = is_prime(r)
    rec["beta_ok"] = (beta * beta + beta + 1) % p == 0
    # 2. smallest-x generator P
    P = None
    for x in range(p):
        alpha = (x * x * x + b) % p
        if legendre(alpha, p) == 1:
            y = tonelli_shanks(alpha, p)
            P = (x, y)
            break
    rec["P_x"] = P[0] if P else None
    rec["P_y"] = P[1] if P else None
    assert P is not None and ec_mul(r, P, p) is None, "P must have order r"
    rec["rP_is_O"] = True
    # 3. eigenvalue lambda: root of lambda^2 + lambda + 1 = 0 mod r with phi(P) = [lambda]P
    s = tonelli_shanks((-3) % r, r)
    inv2 = modinv(2, r)
    roots = [((-1 + s) * inv2) % r, ((-1 - s) * inv2) % r]
    phiP = ((beta * P[0]) % p, P[1])
    lam = None
    for cand in roots:
        if ec_mul(cand, P, p) == phiP:
            lam = cand
            break
    rec["lambda_roots"] = roots
    rec["lambda"] = lam
    assert lam is not None, "no eigenvalue matches phi(P)"
    # 4. Lagrange-Gauss reduction of {(r, 0), (-lambda, 1)}
    v1, v2 = lagrange_gauss((r, 0), ((-lam) % r, 1))
    det = abs(v1[0] * v2[1] - v1[1] * v2[0])
    n1 = math.hypot(v1[0], v1[1])
    n2_ = math.hypot(v2[0], v2[1])
    rec["v1"] = list(v1)
    rec["v2"] = list(v2)
    rec["det"] = det
    rec["norm1_over_sqrtr"] = n1 / math.sqrt(r)
    rec["norm2_over_sqrtr"] = n2_ / math.sqrt(r)
    rec["det_equals_r"] = det == r
    # 5. Babai decomposition over N deterministic scalars
    rng = random.Random(SEED)
    ratios = []
    max_ratio = 0.0
    mean_ratio = 0.0
    congruence_ok = 0
    for _ in range(N):
        k = rng.randrange(1, r)
        k1, k2 = babai(k, v1, v2)
        if (k1 + lam * k2 - k) % r == 0:
            congruence_ok += 1
        ratio = max(abs(k1), abs(k2)) / math.sqrt(r)
        ratios.append(ratio)
        if ratio > max_ratio:
            max_ratio = ratio
    mean_ratio = sum(ratios) / N
    rec["congruence_ok"] = congruence_ok
    rec["max_ratio"] = max_ratio
    rec["mean_ratio"] = mean_ratio
    # 6. curve-equation check on N_POINTS distinct points
    pts = []
    for x in range(p):
        alpha = (x * x * x + b) % p
        if legendre(alpha, p) == 1:
            y = tonelli_shanks(alpha, p)
            pts.append((x, y))
            if len(pts) >= N_POINTS:
                break
    rng2 = random.Random(SEED + 1)
    curve_ok = 0
    checked = 0
    for j in range(min(N_POINTS, len(pts))):
        Pt = pts[j]
        k = rng2.randrange(1, r)
        k1, k2 = babai(k, v1, v2)
        lhs = ec_add(ec_mul(k1, Pt, p), ec_mul(k2, phiP if False else ((beta * Pt[0]) % p, Pt[1]), p), p)
        rhs = ec_mul(k, Pt, p)
        checked += 1
        if lhs == rhs:
            curve_ok += 1
    rec["curve_points_checked"] = checked
    rec["curve_eq_ok"] = curve_ok
    rec["curve_eq_all"] = curve_ok == checked
    results.append(rec)
    print(f"{C['id']}: p={p} r={r} beta_ok={rec['beta_ok']} P=({P[0]},{P[1]}) "
          f"lambda={lam} v1={v1} v2={v2} det={det} "
          f"||v1||/sqrt(r)={rec['norm1_over_sqrtr']:.6f} "
          f"||v2||/sqrt(r)={rec['norm2_over_sqrtr']:.6f} "
          f"congruence {congruence_ok}/{N} curve_eq {curve_ok}/{checked} "
          f"max_ratio={max_ratio:.6f} mean_ratio={mean_ratio:.6f}")

overall_congruence = all(r["congruence_ok"] == N for r in results)
overall_curve = all(r["curve_eq_all"] for r in results)
worst = max(r["max_ratio"] for r in results)
mean_worst = sum(r["mean_ratio"] for r in results) / len(results)
worst_curve = max(results, key=lambda r: r["max_ratio"])
hypothesis = (overall_congruence and overall_curve
              and worst <= 0.85 and mean_worst <= 0.50)

print()
print(f"ALL congruence checks: {overall_congruence}  ({sum(r['congruence_ok'] for r in results)}/{N*len(results)})")
print(f"ALL curve-equation checks: {overall_curve}")
print(f"WORST max ratio over all curves: {worst:.6f} (curve {worst_curve['curve']})")
print(f"MEAN of per-curve mean ratios: {mean_worst:.6f}")
print(f"HYPOTHESIS (worst<=0.85, mean<=0.50, 100% exact): {'SUPPORTED' if hypothesis else 'REFUTED'}")

out = {
    "ok": bool(hypothesis),
    "task": "T-9629",
    "curves": results,
    "worst_ratio": worst,
    "mean_ratio": mean_worst,
    "overall_congruence": overall_congruence,
    "overall_curve_eq": overall_curve,
    "hypothesis_supported": bool(hypothesis),
}
print(f"ECDLP_RESULT_JSON: {json.dumps(out)}")
