"""T-9801: exact population z_rho between x(P) and doubling carry c(P)
on y^2 = x^3 + x + b over F_p, (p,b) in (4001,27),(8009,77),(12007,28),(16001,26).
c(P) = floor( x([2]P~) mod p^2 / p ), P~ = minimal Hensel lift of P to Z/p^2.
Pure stdlib, exact Fraction Pearson correlation. Deterministic, seconds."""
import json, math
from fractions import Fraction

CURVES = [(4001, 27), (8009, 77), (12007, 28), (16001, 26)]

def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def sqrt_mod(a, p):  # p = 1 mod 4 here in general; Tonelli-Shanks
    a %= p
    if a == 0: return 0
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while legendre(z, p) != -1: z += 1
    M, c, t, R = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1: t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (M - i - 1), p)
        M, c, t, R = i, b * b % p, t * b * b % p, R * b % p
    return R

rows = []
for idx, (p, b) in enumerate(CURVES, 1):
    p2 = p * p
    xs, cs = [], []
    lift_ok = dbl_ok = cross_ok = 0
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if legendre(rhs, p) == -1: continue
        y0 = sqrt_mod(rhs, p)
        for y in ({0} if y0 == 0 else (y0, p - y0)):
            assert (y * y - x * x * x - x - b) % p == 0
            assert y != 0, "order-2 point would break Hensel lift"  # r odd
            # Hensel lift: y~ = y - f(y)/(2y) mod p^2, f = y^2 - x^3 - x - b (x fixed)
            f = y * y - x * x * x - x - b
            yt = (y - f * pow(2 * y, -1, p2)) % p2
            assert yt % p == y and (yt * yt - x * x * x - x - b) % p2 == 0
            lift_ok += 1
            # double on Z/p^2: lam = (3x^2+1)/(2 y~)
            lam = (3 * x * x + 1) * pow(2 * yt, -1, p2) % p2
            X = (lam * lam - 2 * x) % p2
            Y = (lam * (x - X) - yt) % p2
            assert (Y * Y - X * X * X - X - b) % p2 == 0
            dbl_ok += 1
            # cross-check mod p against F_p doubling
            lam_p = (3 * x * x + 1) * pow(2 * y, -1, p) % p
            assert X % p == (lam_p * lam_p - 2 * x) % p
            cross_ok += 1
            xs.append(x); cs.append(X // p)
    n = len(xs); r = n + 1  # + point at infinity; no order-2 points asserted above
    sx, sc = sum(xs), sum(cs)
    sxx = sum(v * v for v in xs); scc = sum(v * v for v in cs)
    sxc = sum(a * c for a, c in zip(xs, cs))
    cov = Fraction(n * sxc - sx * sc, n * n)
    varx = Fraction(n * sxx - sx * sx, n * n)
    varc = Fraction(n * scc - sc * sc, n * n)
    rho = float(cov) / math.sqrt(float(varx) * float(varc))
    z_r = rho * math.sqrt(r)
    z_n = rho * math.sqrt(n)
    rows.append({"i": idx, "p": p, "b": b, "r": r, "n": n, "sum_c": sc,
                 "mean_c": sc / n, "rho": rho, "z_rho_sqrt_r": z_r,
                 "z_rho_sqrt_n": z_n, "abs_z_gt_3": abs(z_r) > 3,
                 "lift_checks": lift_ok, "dbl_checks": dbl_ok,
                 "cross_checks": cross_ok})
    print(f"E{idx} p={p} b={b} r={r} n={n} rho={rho:.6f} z_rho={z_r:.4f} "
          f"|z|>3: {abs(z_r) > 3}", flush=True)

above = sum(1 for row in rows if row["abs_z_gt_3"])
below = 4 - above
print(json.dumps({"ok": True, "rows": rows, "curves_abs_z_gt_3": above,
                  "curves_abs_z_le_3": below,
                  "criterion_at_least_3_le_3": below >= 3}))
