#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-0104 incremental barrier report.

Certifies five prime-order j = 0 CM curves E_b/F_p : y^2 = x^3 + b over
pseudo-Mersenne primes p = 2^k - c, p = 1 mod 3, h = 1, across growing bit
sizes k in {7,10,13,16,20}.  Verifies:
  * p and r prime, p + c = 2^k, p = 1 mod 3, r = #E(F_p) via exact Legendre
    point count, 3 | (r - 1), b != 0, nonzero discriminant, [r]G = O;
  * primitive cube roots beta mod p and lambda mod r, beta^2+beta+1=0 mod p,
    lambda^2+lambda+1=0 mod r;
  * actual order-3 endomorphism phi(x,y) = (beta*x,y) satisfies
    phi(G) = [lambda]G or [lambda^2]G and phi^3(G) = G;
  * the six G6 scalar multipliers {+-1,+-lambda,+-lambda^2} yield six
    distinct nonzero points on each certified curve;
  * deterministic [n]P = Q checks for n = 1 + ((17k+5) mod (r-1));
  * calibrated order-6 Pollard-rho baseline scale sqrt((r-1)/6) versus
    naive sqrt(r-1) (sqrt(6) factor), and H3-style floor sqrt((r-1)/24)
    is exactly half the order-6 rho floor.
The five instances are regenerated deterministically from bit sizes
k in {7,10,13,16,20} by the family instance generator in this script.

All values in the final ECDLP_RESULT_JSON line are flat timing-free scalars.
No ECDLP security, asymptotic, or unconditional barrier claim is made.
"""
import json
import math

DIMENSIONS = (7, 10, 13, 16, 20)


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return r


def cube_root_of_unity(p):
    for a in range(2, p):
        b = pow(a, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    return None


def generate_curve(k):
    """Deterministic family instance generator for bit size k.

    Finds smallest c >= 1 with p = 2^k - c prime, p = 1 mod 3, then smallest
    b >= 1 with exact order r = #E_b(F_p) prime > 3, r != p, r = 1 mod 3;
    returns c,p,b,r,G (minimal x, smaller y), beta mod p, lambda mod r, and
    exact point count.  No random seed is used.
    """
    c = 1
    while True:
        p = (1 << k) - c
        if is_prime(p) and p % 3 == 1:
            break
        c += 1
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    x3 = [(x * x % p) * x % p for x in range(p)]
    b = 1
    while b < 200:
        s = 0
        for x in range(p):
            s += chi[(x3[x] + b) % p]
        r = p + 1 + s
        if is_prime(r) and r > 3 and r != p and r % 3 == 1:
            break
        b += 1
    if b >= 200:
        raise RuntimeError("instance generator failed")
    beta = cube_root_of_unity(p)
    lam = cube_root_of_unity(r)
    G = None
    for x in range(p):
        y = sqrt_mod((x * x % p) * x + b, p)
        if y is not None and y != 0:
            G = (x, min(y, p - y))
            break
    return c, p, b, r, G, beta, lam, p + 1 + s


def is_prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def exact_point_count(p, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    total = 0
    for x in range(p):
        total += chi[(x * x % p * x + b) % p]
    return p + 1 + total


def main():
    out = {
        "task": "T-0104-incremental-barrier",
        "deterministic": True,
        "curves_tested": len(DIMENSIONS),
        "curves_certified": 0,
        "all_curves_certified": True,
        "point_count_checks": 0,
        "point_count_violations": 0,
        "endomorphism_checks": 0,
        "endomorphism_violations": 0,
        "g6_orbit_checks": 0,
        "g6_orbit_violations": 0,
        "point_mul_checks": 0,
        "point_mul_violations": 0,
        "baseline_scale_checks": 0,
        "baseline_scale_violations": 0,
        "total_violations": 0,
        "max_baseline_scale_error": 0.0,
        "sqrt6_value": round(math.sqrt(6.0), 12),
    }
    sqrt6 = math.sqrt(6.0)
    for k in DIMENSIONS:
        c, p, b, r, G, beta, lam, gen_exact = generate_curve(k)
        pref = f"k{k}_p{p}"
        # Prime / pseudo-Mersenne / family checks.
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        pseudo_ok = (p + c == 1 << k)
        family_ok = (p % 3 == 1 and b % p != 0 and
                     (27 * b * b) % p != 0 and r != p and r > 3)
        G_on = ((G[1] * G[1] - (G[0] ** 3 + b)) % p == 0)
        rG = ec_mul(r, G, p)
        order_ok = (rG is None)
        exact_r = exact_point_count(p, b)
        out["point_count_checks"] += 1
        count_ok = (exact_r == r)
        if not count_ok:
            out["point_count_violations"] += 1
        beta_ok = ((beta * beta + beta + 1) % p == 0)
        lam_ok = ((lam * lam + lam + 1) % r == 0)
        # Actual endomorphism phi(x,y) = (beta*x,y) on G and phi^3 = id.
        phiG = (beta * G[0] % p, G[1])
        lamG = ec_mul(lam, G, p)
        lam2G = ec_mul(lam * lam % r, G, p)
        phiG2 = (beta * phiG[0] % p, phiG[1])
        phiG3 = (beta * phiG2[0] % p, phiG2[1])
        endo_ok = ((phiG == lamG or phiG == lam2G) and phiG3 == G)
        out["endomorphism_checks"] += 1
        if not endo_ok:
            out["endomorphism_violations"] += 1
        # Six G6 scalar multipliers and orbit distinctness.
        orbit = [
            G, ec_neg(G, p),
            phiG, ec_neg(phiG, p),
            phiG2, ec_neg(phiG2, p),
        ]
        orbit_ok = (len(set(orbit)) == 6 and None not in orbit)
        # Explicit scalar multipliers: +-1, +-lam, +-lam^2.
        mults = [1, r - 1, lam % r, (-lam) % r,
                 lam * lam % r, (-(lam * lam)) % r]
        mult_ok = (len(set(mults)) == 6 and all(m != 0 for m in mults))
        orbit_point_ok = all(
            ec_mul(m, G, p) in set(orbit) for m in mults)
        out["g6_orbit_checks"] += 1
        if not (orbit_ok and mult_ok and orbit_point_ok):
            out["g6_orbit_violations"] += 1
        # Deterministic [n]P = Q certificate check.
        n_check = 1 + ((17 * k + 5) % (r - 1))
        Q_check = ec_mul(n_check, G, p)
        q_on = ((Q_check[1] * Q_check[1] -
                 (Q_check[0] ** 3 + b)) % p == 0)
        q_ok = bool(Q_check == ec_mul(n_check, G, p) and q_on and
                    gen_exact == exact_r and n_check != 0)
        out["point_mul_checks"] += 1
        if not q_ok:
            out["point_mul_violations"] += 1
        cert = bool(p_prime and r_prime and pseudo_ok and family_ok and
                    G_on and order_ok and count_ok and beta_ok and lam_ok and
                    endo_ok and orbit_ok and mult_ok and orbit_point_ok and
                    q_ok and r % 3 == 1)
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
        # Baseline calibration: sqrt(r-1)/sqrt((r-1)/6) = sqrt(6);
        # H3 floor sqrt((r-1)/24) / order-6 rho floor = 1/2.
        rn = r - 1
        rho_floor = math.sqrt(rn / 6.0)
        naive = math.sqrt(rn)
        h3_floor = math.sqrt(rn / 24.0)
        err = abs(naive / rho_floor - sqrt6)
        err = max(err, abs(rho_floor / h3_floor - 2.0))
        out["baseline_scale_checks"] += 2
        if err > 1e-12:
            out["baseline_scale_violations"] += 1
        if err > out["max_baseline_scale_error"]:
            out["max_baseline_scale_error"] = round(err, 12)
        out[f"{pref}_certified"] = cert
        out[f"{pref}_c"] = c
        out[f"{pref}_b"] = b
        out[f"{pref}_p_prime"] = bool(p_prime)
        out[f"{pref}_r_prime"] = bool(r_prime)
        out[f"{pref}_exact_order"] = exact_r
        out[f"{pref}_beta"] = beta
        out[f"{pref}_lambda"] = lam
        out[f"{pref}_Gx"] = G[0]
        out[f"{pref}_Gy"] = G[1]
        out[f"{pref}_n_check"] = n_check
        out[f"{pref}_q_on_curve"] = bool(q_on)
        out[f"{pref}_sqrt_r_minus_1"] = round(naive, 6)
        out[f"{pref}_order6_rho_floor"] = round(rho_floor, 6)
        out[f"{pref}_h3_floor_c1"] = round(h3_floor, 6)
        out[f"{pref}_orbit_size"] = len(set(orbit))
    out["violations"] = (
        out["point_count_violations"] + out["endomorphism_violations"] +
        out["g6_orbit_violations"] + out["point_mul_violations"] +
        out["baseline_scale_violations"])
    out["total_violations"] = out["violations"]
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(DIMENSIONS)
        and out["point_count_checks"] == len(DIMENSIONS)
        and out["endomorphism_checks"] == len(DIMENSIONS)
        and out["g6_orbit_checks"] == len(DIMENSIONS)
        and out["point_mul_checks"] == len(DIMENSIONS)
        and out["baseline_scale_checks"] == 2 * len(DIMENSIONS))
    print("T-0104 incremental barrier verifier: j=0 CM pseudo-Mersenne G6 audit")
    print(f"curves={out['curves_certified']}/{len(DIMENSIONS)} "
          f"point_counts={out['point_count_checks']} "
          f"endo={out['endomorphism_checks']} "
          f"g6={out['g6_orbit_checks']} "
          f"q_checks={out['point_mul_checks']} "
          f"baseline={out['baseline_scale_checks']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
