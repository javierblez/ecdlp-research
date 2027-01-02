#!/usr/bin/env python3
"""T-11203: Low-x factor-base invariance and x-coordinate decorrelation
along horizontal rational 5-isogeny walks on prime-order E(F_p).

Pure-stdlib deterministic verifier. For each of four prime-order curves
  E^(1)/F_2003: y^2=x^3+x+63 (r=1973, r_twist=2035)
  E^(2)/F_3023: y^2=x^3+x+92 (r=3083, r_twist=2965)
  E^(3)/F_4003: y^2=x^3+x+18 (r=4093, r_twist=3915)
  E^(4)/F_5023: y^2=x^3+x+58 (r=4943, r_twist=5105)
it certifies p, r, exact Legendre point counts, r_twist=2(p+1)-r,
5 || r_twist, p==3 mod 4, p != 1 mod 5.  For each step it picks the
smallest non-square d, constructs the unique rational 5-torsion subgroup
of the quadratic twist d*y^2=x^3+a*x+b (via the twist model
Y^2=X^3+a*d^2*X+b*d^3), obtains S={x1,x2} of its two nonidentity x-pairs,
applies the given Velu 5-isogeny formulas to obtain E_{k+1} and the
x-coordinate map, iterates 6 steps, verifies all 7 j-invariants distinct,
all 7 exact point counts r, and verifies every x in X_k maps to a valid
x' in X_{k+1} (bijection on affine x-coordinate sets).

For all 28 curves computes m=(r-1)/2, H=#{x in X: x<p//4}, binomial
z_hit=(H-m*q_p)/sqrt(m*q_p*(1-q_p)), q_p=(p//4)/p.  For all 24 steps
computes exact full-set Pearson correlation rho between x and x(phi(x)),
z_corr=rho*sqrt(m-1), and Stouffer scores Z_hit=sum(z_hit)/sqrt(28),
Z_corr=sum(z_corr)/sqrt(24).  Verdict supports iff all |z_hit|<=3.5,
|Z_hit|<=2.5, |z_corr|<=3.5, |Z_corr|<=2.5 and all structural checks pass;
otherwise refutes.  Process exits 0 after completing all computations.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
import math

CURVES = [
    (1, 2003, 1, 63, 1973, 2035),
    (2, 3023, 1, 92, 3083, 2965),
    (3, 4003, 1, 18, 4093, 3915),
    (4, 5023, 1, 58, 4943, 5105),
]
STEPS = 6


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        k >>= 1
    return R


def smallest_nonsquare(p):
    d = 2
    while legendre(d, p) != -1:
        d += 1
    return d


def j_invariant(a, b, p):
    disc = (4 * a * a * a + 27 * b * b) % p
    if disc == 0:
        return None
    return (1728 * 4 * a * a * a % p) * pow(disc, p - 2, p) % p


def x_coordinate_set(p, a, b, chi):
    xs = []
    for x in range(p):
        val = (x * x % p * x + a * x + b) % p
        if chi[val] == 1:
            xs.append(x)
    return xs


def find_5_torsion_x(p, a, b, r_twist, d):
    """Return sorted two x-coordinates on E_k of the rational 5-torsion
    subgroup via the standard twist model Y^2=X^3+a*d^2*X+b*d^3 and
    x_E = X/d."""
    A = a * d * d % p
    B = b * d * d * d % p
    h = r_twist // 5
    dinv = pow(d, p - 2, p)
    X = 0
    while True:
        rhs = (X * X % p * X + A * X + B) % p
        Y = sqrt_mod(rhs, p)
        if Y is not None and Y != 0:
            R = ec_mul(h, (X, Y), p, A)
            if R is not None and ec_mul(5, R, p, A) is None:
                x1 = R[0] * dinv % p
                R2 = ec_add(R, R, p, A)
                x2 = R2[0] * dinv % p
                if x1 != x2:
                    return sorted((x1, x2))
        X += 1
        if X > p:
            raise RuntimeError("no rational 5-torsion point found")


def velu_step(p, a, b, r_twist, d):
    xs = find_5_torsion_x(p, a, b, r_twist, d)
    ts = [(2 * (3 * x * x + a)) % p for x in xs]
    us = [(4 * (x * x % p * x + a * x + b)) % p for x in xs]
    v = sum(ts) % p
    w = sum((us[i] + xs[i] * ts[i]) % p for i in range(2)) % p
    a2 = (a - 5 * v) % p
    b2 = (b - 7 * w) % p
    return xs, ts, us, v, w, a2, b2


def velu_x_map(x, p, xs, ts, us):
    val = x % p
    for i in range(2):
        dx = (x - xs[i]) % p
        if dx == 0:
            return None
        inv = pow(dx, p - 2, p)
        val = (val + ts[i] * inv + us[i] * inv % p * inv) % p
    return val


def mean_sd_integers(vals):
    m = len(vals)
    s = sum(vals)
    ss = sum(v * v for v in vals)
    vx = m * ss - s * s
    return s, vx


def main():
    out = {
        "task": "T-11203",
        "curves_walks": len(CURVES),
        "total_curves": len(CURVES) * (STEPS + 1),
        "total_steps": len(CURVES) * STEPS,
        "all_curves_certified": True,
        "all_walk_j_distinct": True,
        "all_orders_preserved": True,
        "all_point_images_valid": True,
        "all_point_images_bijective": True,
        "total_point_image_checks": 0,
        "point_image_violations": 0,
        "threshold_max_abs_z_hit": 3.5,
        "threshold_abs_Z_hit": 2.5,
        "threshold_max_abs_z_corr": 3.5,
        "threshold_abs_Z_corr": 2.5,
        "max_abs_z_hit": 0.0,
        "max_abs_z_corr": 0.0,
    }
    sum_z_hit = 0.0
    sum_z_corr = 0.0
    curve_count = 0
    for (idx, p, a0, b0, r, r_twist) in CURVES:
        pref = f"p{p}"
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        if not (p_prime and r_prime and p > 3 and p % 4 == 3
                and p % 5 != 1 and p % 3 != 0
                and 2 * (p + 1) - r == r_twist
                and r_twist % 5 == 0 and (r_twist // 5) % 5 != 0
                and r % 5 != 0):
            out["all_curves_certified"] = False
        # Build Legendre table once per p.
        chi = [-1] * p
        chi[0] = 0
        for y in range(1, (p + 1) // 2):
            chi[y * y % p] = 1
        d = smallest_nonsquare(p)
        if legendre(d, p) != -1 or pow(d, (p - 1) // 2, p) != p - 1:
            out["all_curves_certified"] = False
        out[f"{pref}_r"] = r
        out[f"{pref}_r_twist"] = r_twist
        out[f"{pref}_d"] = d
        a, b = a0, b0
        xs_sets = []
        jvals = []
        for step in range(STEPS + 1):
            cpref = f"{pref}_s{step}"
            pc = point_count(p, a, b)
            jv = j_invariant(a, b, p)
            X = x_coordinate_set(p, a, b, chi)
            m_expected = (r - 1) // 2
            if pc != r or jv is None or len(X) != m_expected:
                out["all_curves_certified"] = False
                out["all_orders_preserved"] = False
            if p % 5 != 1:
                pass
            # Binomial low-x hit statistic, using exact integer variance.
            m = len(X)
            c = p // 4
            H = sum(1 for x in X if x < c)
            z_hit = (H * p - m * c) / math.sqrt(m * c * (p - c))
            out[f"{cpref}_H"] = H
            out[f"{cpref}_z_hit"] = round(z_hit, 9)
            out[f"{cpref}_m"] = m
            out[f"{cpref}_j"] = jv
            if abs(z_hit) > out["max_abs_z_hit"]:
                out["max_abs_z_hit"] = round(abs(z_hit), 9)
            sum_z_hit += z_hit
            xs_sets.append((X, a, b))
            jvals.append(jv)
            curve_count += 1
            if step == STEPS:
                break
            xs_kernel, ts, us, v, w, a_next, b_next = velu_step(
                p, a, b, r_twist, d)
            out[f"{cpref}_sval1"] = xs_kernel[0]
            out[f"{cpref}_sval2"] = xs_kernel[1]
            # Point-image verification on the entire affine x-coordinate set.
            X_next_expected = None
            image = []
            for x in X:
                xp = velu_x_map(x, p, xs_kernel, ts, us)
                if xp is None:
                    out["point_image_violations"] += 1
                    out["all_point_images_valid"] = False
                else:
                    image.append(xp)
                out["total_point_image_checks"] += 1
            # Build next X set to check exact image membership/bijection.
            X_next = x_coordinate_set(p, a_next, b_next, chi)
            if len(set(image)) != len(image) or set(image) != set(X_next):
                out["all_point_images_bijective"] = False
            if any(xp is None or xp not in set(X_next) for xp in image):
                out["all_point_images_valid"] = False
            # Pearson correlation between x and x(phi(x)) over full X set.
            # We use the exact list image aligned with X.
            mcorr = len(X)
            sx = sum(X)
            sy = sum(image)
            sxx = sum(x * x for x in X)
            syy = sum(y * y for y in image)
            sxy = sum(x * y for x, y in zip(X, image))
            num = mcorr * sxy - sx * sy
            vx = mcorr * sxx - sx * sx
            vy = mcorr * syy - sy * sy
            den = math.sqrt(vx * vy)
            rho = num / den if den != 0 else 0.0
            z_corr = rho * math.sqrt(mcorr - 1)
            spref = f"{cpref}_step{step}"
            out[f"{spref}_rho"] = round(rho, 9)
            out[f"{spref}_z_corr"] = round(z_corr, 9)
            if abs(z_corr) > out["max_abs_z_corr"]:
                out["max_abs_z_corr"] = round(abs(z_corr), 9)
            sum_z_corr += z_corr
            a, b = a_next, b_next
        if len(set(jvals)) != STEPS + 1:
            out["all_walk_j_distinct"] = False
        for j, jv in enumerate(jvals):
            out[f"{pref}_j{j}"] = jv
    out["Z_hit"] = round(sum_z_hit / math.sqrt(len(CURVES) * (STEPS + 1)), 9)
    out["Z_corr"] = round(sum_z_corr / math.sqrt(len(CURVES) * STEPS), 9)
    out["max_abs_z_hit"] = round(out["max_abs_z_hit"], 9)
    out["max_abs_z_corr"] = round(out["max_abs_z_corr"], 9)
    out["all_z_hit_within_3p5"] = out["max_abs_z_hit"] <= 3.5
    out["Z_hit_within_2p5"] = abs(out["Z_hit"]) <= 2.5
    out["all_z_corr_within_3p5"] = out["max_abs_z_corr"] <= 3.5
    out["Z_corr_within_2p5"] = abs(out["Z_corr"]) <= 2.5
    out["structural_checks_ok"] = bool(
        out["all_curves_certified"]
        and out["all_walk_j_distinct"]
        and out["all_orders_preserved"]
        and out["all_point_images_valid"]
        and out["all_point_images_bijective"]
        and out["point_image_violations"] == 0
        and out["curves_walks"] == len(CURVES)
        and out["total_curves"] == len(CURVES) * (STEPS + 1)
        and out["total_steps"] == len(CURVES) * STEPS)
    out["all_thresholds_ok"] = bool(
        out["all_z_hit_within_3p5"]
        and out["Z_hit_within_2p5"]
        and out["all_z_corr_within_3p5"]
        and out["Z_corr_within_2p5"])
    out["verdict"] = ("supports"
                      if out["structural_checks_ok"]
                      and out["all_thresholds_ok"] else "refutes")
    out["ok"] = bool(out["structural_checks_ok"])
    # Print concise tables for report construction.
    print("T-11203 horizontal 5-isogeny low-x/décorrelation census")
    print("curve p    r     step  H     m     z_hit")
    for (idx, p, a0, b0, r, r_twist) in CURVES:
        pref = f"p{p}"
        for step in range(STEPS + 1):
            cp = f"{pref}_s{step}"
            print(f"{idx:>5} {p:>4} {r:>4} {step:>4} "
                  f"{out[cp+'_H']:>5} {out[cp+'_m']:>5} "
                  f"{out[cp+'_z_hit']:+.6f}")
    print("step p    k  rho          z_corr")
    for (idx, p, a0, b0, r, r_twist) in CURVES:
        pref = f"p{p}"
        for step in range(STEPS):
            sp = f"{pref}_s{step}_step{step}"
            print(f"{p:>5} {step:>2} {out[sp+'_rho']:+.9f} "
                  f"{out[sp+'_z_corr']:+.6f}")
    print(f"Z_hit={out['Z_hit']:+.6f} Z_corr={out['Z_corr']:+.6f} "
          f"max|z_hit|={out['max_abs_z_hit']:.6f} "
          f"max|z_corr|={out['max_abs_z_corr']:.6f} "
          f"verdict={out['verdict']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
