#!/usr/bin/env python3
"""Exact statistics for the degree-3 Velu isogeny x'=(x^3+4b)/x^2 on j=0 prime-order curves."""
import json, math
from fractions import Fraction

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p-1)//2, p) != 1: return None
    if p % 4 == 3: return pow(a, (p+1)//4, p)
    # Tonelli-Shanks
    q, s = p-1, 0
    while q % 2 == 0: q //= 2; s += 1
    if s == 1: return pow(a, (p+1)//4, p)
    z = 2
    while pow(z, (p-1)//2, p) != p-1: z += 1
    c = pow(z, q, p); r = pow(a, (q+1)//2, p); t = pow(a, q, p); m = s
    while t != 1:
        i, t2 = 1, (t*t) % p
        while t2 != 1: t2 = (t2*t2) % p; i += 1
        b = pow(c, 1 << (m-i-1), p)
        r = (r*b) % p; c = (b*b) % p; t = (t*c) % p; m = i
    return r

def affine_points_x(p, b):
    """Return list of x with multiplicity (2 for nonzero-square rhs, 1 for rhs==0)."""
    out = []
    for x in range(1, p):  # exclude x=0
        rhs = (x*x*x + b) % p
        if rhs == 0:
            out.append(x)
        elif pow(rhs, (p-1)//2, p) == 1:
            out.append(x); out.append(x)
    return out

def point_count_affine(p, b):
    """Affine point count including x=0."""
    n = 0
    for x in range(p):
        rhs = (x*x*x + b) % p
        if rhs == 0: n += 1
        elif pow(rhs, (p-1)//2, p) == 1: n += 2
    return n

def is_sq_or_zero(a, p):
    a %= p
    return a == 0 or pow(a, (p-1)//2, p) == 1

curves = [("E1", 4003, 2, 4111), ("E2", 8011, 14, 8191),
          ("E3", 12043, 5, 11827), ("E4", 16069, 2, 15823)]

results = []
all_ok = True
for name, p, b, r in curves:
    # 1. group order (including O) and x=0 membership
    affine = point_count_affine(p, b)
    total = affine + 1
    order_ok = (total == r)
    x0_on = (pow(b, (p-1)//2, p) == 1)  # b != 0
    # 2. enumerate S: x != 0, with each point once
    xs = affine_points_x(p, b)
    N = len(xs)
    X = []; Xp = []
    bad_target = 0
    for x in xs:
        x2 = x*x % p
        xp = ((x*x*x + 4*b) % p) * pow(x2, p-2, p) % p
        if not is_sq_or_zero((xp*xp*xp - 27*b) % p, p):
            bad_target += 1
        # For each occurrence (one or two points), same x' value
        X.append(x); Xp.append(xp)
    assert bad_target == 0, (name, bad_target)
    # 3. exact Pearson correlation (covariance exact, variances exact via Fraction)
    n = len(X)
    sx = sum(X); sx2 = sum(v*v for v in X); sx4 = sum(v**4 for v in X)
    sx2p = sum(v*v for v in Xp); sx4p = sum(v**4 for v in Xp); sxpp = sum(a*c for a,c in zip(X,Xp))
    mu = Fraction(sx, n); mu_p = Fraction(sum(Xp), n)
    cov = Fraction(sxpp, n) - mu*mu_p
    varx = Fraction(sx2, n) - mu*mu
    varxp = Fraction(sx2p, n) - mu_p*mu_p
    rho2 = cov*cov / (varx*varxp)
    rho = math.sqrt(float(rho2)) * (1 if cov > 0 else -1)
    # 4. joint lower-half frequency (x < p/2 and x' < p/2)
    f = sum(1 for a,c in zip(X,Xp) if a*2 < p and c*2 < p) / n
    zrho = rho * math.sqrt(r)
    zf = 2*(f - Fraction(1,4))*math.sqrt(r)
    hit = (abs(rho) > 3/math.sqrt(r)) or (abs(f - 0.25) > 3/(2*math.sqrt(r)))
    all_ok &= order_ok and bad_target == 0
    results.append(dict(name=name, p=p, b=b, r=r, N=N, x0_points=(1 if x0_on else 0),
        group_order_affine=affine, group_order_incl_O=total, order_verified=order_ok,
        target_x_membership_verified=(bad_target == 0),
        rho=rho, z_rho=zrho, f=f, z_f=zf,
        threshold_rho=3/math.sqrt(r), threshold_f=3/(2*math.sqrt(r)),
        hit_threshold=bool(hit)))

hits = sum(1 for x in results if x["hit_threshold"])
verdict = "CONFIRMS" if hits >= 3 else "FALSIFIES"
out = dict(ok=(all_ok and hits is not None), task="T-9773", verdict=verdict,
           curves_hit=hits, curves_total=len(results), results=results,
           summary=dict(N=[x["N"] for x in results],
                        rho=[round(x["rho"],12) for x in results],
                        z_rho=[round(x["z_rho"],6) for x in results],
                        f=[round(x["f"],12) for x in results],
                        z_f=[round(x["z_f"],6) for x in results]))
print(json.dumps(out, separators=(",", ":")))
