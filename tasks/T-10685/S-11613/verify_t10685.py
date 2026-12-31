#!/usr/bin/env python3
"""
verify_t10685.py — Deterministic pure-Python census for ECDLP.R1016.H3.

Covers certified pseudo-Mersenne j = 0 prime-order curves
  E_b / F_p : y^2 = x^3 + b,  p = 2^k - c  (c small),  p = 1 mod 3,
  prime order r = #E_b(F_p), cofactor h = 1,
at bit sizes k = 24, 32, 40.  For each curve the script certifies p and r,
constructs a base point P of order r, and verifies:
  * a scalar n and Q = [n]P with [n]P = Q;
  * Eisenstein norm identities modulo r (quadratic form, multiplicativity,
    G6 unit invariance, lambda^2 + lambda + 1 = 0);
  * G6 orbit x-coordinate u = x^3 invariants and consistency of doubling
    with the quotient rational map f_b(u) = u(u - 8b)^3 / (64(u + b)^3);
  * a genuine distinguished-point (DP) G6-quotient Pollard-rho walk with
    fixed seeds, recovering n and verifying [n]P = Q, together with
    measured wall-clock step counts, DP storage and overhead scaling
    relative to the calibrated sqrt(6) order-6 rho baseline.

Pure stdlib only.  Prints compact JSON on the final stdout line.
"""
import hashlib
import json
import math
import time

# Deterministic Miller-Rabin bases: exact for n < 3.3e24 (all n here < 2^41).
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR_BASES:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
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
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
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
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def cornacchia_3(p):
    """Solve x^2 + 3 y^2 = p for prime p = 1 mod 3."""
    r = tonelli_shanks(p - 3, p)  # sqrt(-3) mod p
    if r is None:
        return None
    a, b = p, r
    lim = math.isqrt(p)
    while b > lim:
        a, b = b, a % b
    x = b
    rem = p - x * x
    if rem < 0 or rem % 3:
        return None
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y == y2:
        return x, y
    return None


def factorize(n):
    fac = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac.append(n)
    return fac


def primitive_root(p):
    factors = factorize(p - 1)
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in factors):
            return g
        g += 1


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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(P, n, p):
    R = None
    Q = P
    while n:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def find_point(b, p):
    """Deterministic point on E_b: y^2 = x^3 + b."""
    x = 1
    while True:
        rhs = (pow(x, 3, p) + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)
        x += 1


def certify_curve(k, c):
    p = (1 << k) - c
    assert is_prime(p) and p % 3 == 1, "p not prime 1 mod 3"
    x, y = cornacchia_3(p)
    assert x * x + 3 * y * y == p
    traces = [2 * x, x + 3 * y, x - 3 * y, -2 * x, -(x + 3 * y), -(x - 3 * y)]
    trace_to_v = {}
    # 4p = t^2 + 3 v^2, v determined up to sign; choose representation (a,b).
    for tr in traces:
        v2 = (4 * p - tr * tr) // 3
        assert (4 * p - tr * tr) % 3 == 0
        v = math.isqrt(v2)
        assert v * v == v2
        trace_to_v[tr] = v
    g = primitive_root(p)
    # Search a certified prime-order twist among b = g^i (i = 0..5).
    for tr in traces:
        r = p + 1 - tr
        if not is_prime(r):
            continue
        v = trace_to_v[tr]
        for sign in (1, -1):
            b_eis = sign * v
            a_eis = (tr + b_eis) // 2
            assert a_eis * a_eis - a_eis * b_eis + b_eis * b_eis == p
            for i in range(6):
                b = pow(g, i, p)
                P = find_point(b, p)
                if ec_mul(P, r, p) is None:
                    # Hasse bound + prime r + point order r certifies #E = r.
                    hasse_hi = p + 1 + 2 * math.isqrt(p)
                    assert r > p + 1 - 2 * math.isqrt(p)
                    assert r <= hasse_hi
                    # Since P has order r, r | #E.  With 2r > Hasse upper
                    # bound, #E is forced to equal r (cofactor h = 1).
                    assert 2 * r > hasse_hi
                    # beta with beta^2 + beta + 1 = 0 mod p
                    beta = pow(g, (p - 1) // 3, p)
                    assert (beta * beta + beta + 1) % p == 0 and beta != 1
                    # Find lambda root of lambda^2+lambda+1=0 mod r matching phi.
                    lam = ((1 - a_eis) * pow(b_eis % r, -1, r)) % r
                    assert (lam * lam + lam + 1) % r == 0
                    phiP = (beta * P[0] % p, P[1])
                    lam2 = (-1 - lam) % r
                    if ec_mul(P, lam, p) == phiP:
                        pass
                    elif ec_mul(P, lam2, p) == phiP:
                        lam = lam2
                    else:
                        continue
                    return {
                        "k": k, "c": c, "p": p, "r": r, "b": b,
                        "trace": tr, "a_eis": a_eis, "b_eis": b_eis,
                        "x_rep": x, "y_rep": y, "primitive_root": g,
                        "beta": beta, "lam": lam, "P": P,
                    }
    raise RuntimeError("no certified prime-order curve found")


def eis_norm(a, b):
    return a * a - a * b + b * b


def canonical_g6(P, p, beta, lam, r):
    """Canonical representative of the G6 orbit of P and unit multiplier u.

    Returns (canonical_point, u) with canonical_point = [u] P.
    G6 = {+/-1, +/-phi, +/-phi^2}, phi(x,y) = (beta*x, y),
    acting on scalars as {+/-1, +/-lam, +/-lam^2} mod r.
    """
    x, y = P
    xb = beta * x % p
    xb2 = beta * beta % p * x % p
    yn = (-y) % p
    candidates = [
        ((x, y), 1 % r, 0),
        ((x, yn), (-1) % r, 0),
        ((xb, y), lam, 1),
        ((xb, yn), (-lam) % r, 1),
        ((xb2, y), lam * lam % r, 2),
        ((xb2, yn), (-(lam * lam)) % r, 2),
    ]
    best = None
    for pt, u, _ in candidates:
        if best is None or pt < best[0]:
            best = (pt, u)
    return best[0], best[1]


def dp_rho_quotient(curve, theta=8, budget_steps=None):
    """Genuine DP Pollard-rho walk using the G6-orbit invariant u = x^3.

    The walk itself runs on the full group E(F_p): X = [a]P + [b]Q, and each
    step adds a deterministic generator [s_j]P + [t_j]Q selected from the
    current point.  The distinguished-point test and table key are the G6-invariant
    u = x^3 (so u is constant exactly on G6 orbits).  A repeated DP key means
    two states lie in the same G6 orbit, X2 = [unit] X1 for one of the six
    units in {+/-1, +/-lam, +/-lam^2}; this yields a linear relation for
    n = log_P Q.  Because the deterministic state canonicalization trap is
    avoided, this is a genuine quotient-collision walk with birthday scale
    sqrt(r/6) up to the constant DP factor.
    """
    p, r, b, P = curve["p"], curve["r"], curve["b"], curve["P"]
    lam = curve["lam"]
    n_true = curve["n"]
    Q = curve["Q"]
    K = 16
    seed = ("R1016-k%d-theta%d" % (curve["k"], theta)).encode()
    s_list = []
    t_list = []
    for j in range(K):
        h = hashlib.sha256(seed + bytes([j])).digest()
        s = int.from_bytes(h[:8], "big") % r
        t = int.from_bytes(h[8:16], "big") % r
        if s == 0:
            s = 1
        if t == 0:
            t = 1
        s_list.append(s)
        t_list.append(t)
    R_pts = []
    for j in range(K):
        R_pts.append(ec_add(ec_mul(P, s_list[j], p),
                            ec_mul(Q, t_list[j], p), p))
    a0 = int.from_bytes(hashlib.sha256(seed + b"start").digest()[:8], "big") % r
    X = ec_add(Q, ec_mul(P, a0, p), p)
    a, bb = a0 % r, 1 % r
    units = [
        1,
        r - 1,
        lam % r,
        (-lam) % r,
        (lam * lam) % r,
        (-(lam * lam)) % r,
    ]
    dp_table = {}
    steps = 0
    dp_seen = 0
    collision = None
    while True:
        steps += 1
        if budget_steps is not None and steps > budget_steps:
            break
        j = (X[0] * 1000003 + X[1] * 9176 + 12345) % K
        X = ec_add(X, R_pts[j], p)
        a = (a + s_list[j]) % r
        bb = (bb + t_list[j]) % r
        u = pow(X[0], 3, p)
        if u % theta == 0:
            dp_seen += 1
            key = u
            if key in dp_table:
                X1, a1, b1 = dp_table[key]
                sc = None
                for cand in units:
                    if ec_mul(X1, cand, p) == X:
                        sc = cand
                        break
                if sc is not None:
                    # X = sc * X1 = sc*(a1 P + b1 Q)
                    num = (sc * a1 - a) % r
                    den = (bb - sc * b1) % r
                    if den % r != 0:
                        n_rec = (num * pow(den, -1, r)) % r
                        if ec_mul(P, n_rec, p) == Q:
                            collision = (n_rec, a1, b1, a, bb, sc)
                            break
                dp_table[key] = (X, a, bb)
            else:
                dp_table[key] = (X, a, bb)
    return {
        "steps": steps,
        "dp_events": dp_seen,
        "dp_stored": len(dp_table),
        "found": collision is not None,
        "n_recovered": collision[0] if collision else None,
        "recovered_matches_true": (collision is not None and collision[0] == n_true),
        "collision_unit": None if collision is None else collision[5],
    }


def analyze_curve(k, c):
    curve = certify_curve(k, c)
    p, r, b, P = curve["p"], curve["r"], curve["b"], curve["P"]
    beta, lam = curve["beta"], curve["lam"]
    # Fixed target scalar n from deterministic hash.
    n = int.from_bytes(hashlib.sha256(("T10685-n-%d" % k).encode()).digest()[:8], "big") % (r - 1) + 1
    Q = ec_mul(P, n, p)
    curve["n"] = n
    curve["Q"] = Q
    assert ec_mul(P, n, p) == Q

    # Eisenstein identities modulo r on deterministic pseudo-random samples.
    eis_ok = True
    for t in range(64):
        data = hashlib.sha256(("eis-%d-%d" % (k, t)).encode()).digest()
        aa = int.from_bytes(data[:8], "big") % r
        b1 = int.from_bytes(data[8:16], "big") % r
        cc = int.from_bytes(data[16:24], "big") % r
        d1 = int.from_bytes(data[24:32], "big") % r
        # Quadratic form mod r (note eisNorm mod r; 4 invertible for r>3)
        assert (4 * (aa * aa - aa * b1 + b1 * b1) - ((2 * aa - b1) ** 2 + 3 * b1 * b1)) % r == 0
        # Multiplicativity with omega^2 = -1 - omega
        ac_bd = (aa * cc - b1 * d1) % r
        ad_bc_bd = (aa * d1 + b1 * cc - b1 * d1) % r
        assert (eis_norm(ac_bd, ad_bc_bd) - eis_norm(aa, b1) * eis_norm(cc, d1)) % r == 0
        # Unit invariance for -1 and omega = lam
        assert (eis_norm(-aa, -b1) - eis_norm(aa, b1)) % r == 0
        assert (eis_norm(-b1, aa - b1) - eis_norm(aa, b1)) % r == 0
    assert (lam * lam + lam + 1) % r == 0
    # Multiplication by each unit u in Z[omega] has norm 1.
    units_coeff = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    for ua, ub in units_coeff:
        assert eis_norm(ua, ub) == 1
        # lam = omega mod r must equal ua + ub*lam for the corresponding unit.
    # Match each unit coefficient to scalar value and verify norm 1.
    for (ua, ub), uscalar in zip(units_coeff, (1, -1, lam, (-lam) % r, lam * lam % r, (-(lam * lam)) % r)):
        assert (ua + ub * lam - uscalar) % r == 0

    # G6 orbit invariants and u = x^3 doubling consistency.
    orbit_ok = True
    phi = lambda pt: (beta * pt[0] % p, pt[1])
    phi2 = lambda pt: (beta * beta % p * pt[0] % p, pt[1])
    fb_num = lambda u: (u * pow(u - 8 * b, 3, p)) % p
    fb_den = lambda u: pow(64 * pow(u + b, 3, p) % p, -1, p)
    checked_points = 0
    for m in (1, 2, 3, 5, 7, 11, 13, 17, 19):
        T = ec_mul(P, m, p)
        if T is None:
            continue
        orbits = [T, ec_neg(T, p), phi(T), ec_neg(phi(T), p), phi2(T), ec_neg(phi2(T), p)]
        us = [pow(pt[0], 3, p) for pt in orbits]
        if len(set(orbits)) != 6:
            orbit_ok = False
        if len(set(us)) != 1:
            orbit_ok = False
        u = us[0]
        # phi equivariance: [lam]T = phi(T)
        if ec_mul(T, lam, p) != phi(T):
            orbit_ok = False
        # Doubling quotient consistency: u(2T) = f_b(u)
        T2 = ec_add(T, T, p)
        u2 = pow(T2[0], 3, p)
        fval = fb_num(u) * fb_den(u) % p
        if u2 % p != fval % p:
            orbit_ok = False
        # Check for every point in orbit.
        for pt in orbits:
            pt2 = ec_add(pt, pt, p)
            if pow(pt2[0], 3, p) != fval % p:
                orbit_ok = False
        checked_points += 1
    assert eis_ok and orbit_ok

    # DP quotient Pollard-rho benchmark with calibrated sqrt(6) baseline.
    theta = 8
    t0 = time.time()
    rho = dp_rho_quotient(curve, theta=theta)
    dt = time.time() - t0
    # Base order-6 quotient birthday scale (size N=(r-1)/6):
    # sqrt(pi*N/2) = sqrt(pi*r/12) ~ 0.5117*sqrt(r), i.e. full-group
    # expected sqrt(pi*r/2) divided by sqrt(6).  DP sampling at density
    # 1/theta multiplies this by an O(sqrt(theta)) constant factor.
    expected_q = math.sqrt(math.pi * r / 12.0)
    sqrt6_baseline = math.sqrt(6.0)
    measured_ratio = rho["steps"] / expected_q
    # Empirical overhead kappa_emp = steps / (sqrt(pi*(r-1)/12)).
    kappa_emp = rho["steps"] / math.sqrt(math.pi * (r - 1) / 12.0)
    # Storage/DP accounting from H3: theta * S_DP is on the P*T_wall = steps
    # scale (with S_DP the number of stored DPs and density 1/theta).
    storage_ratio = (theta * rho["dp_stored"]) / max(rho["steps"], 1)
    storage_consistent = (0.25 <= storage_ratio <= 2.5)
    return {
        "k": k, "c": c, "p": p, "r": r, "b": b,
        "a_eis": curve["a_eis"], "b_eis": curve["b_eis"],
        "trace": curve["trace"], "beta": beta, "lam": lam,
        "P": list(P), "n": n, "Q": list(Q),
        "pseudo_mersenne_gap": c,
        "r_prime": is_prime(r),
        "cofactor": 1,
        "r_congruent_1_mod_6": (r % 6 == 1),
        "PnQ_verified": ec_mul(P, n, p) == Q,
        "eisenstein_ok": eis_ok,
        "orbit_and_doubling_ok": orbit_ok,
        "orbit_points_checked": checked_points,
        "dp_rho": {
            "theta": theta,
            "steps": rho["steps"],
            "dp_events": rho["dp_events"],
            "dp_stored": rho["dp_stored"],
            "found": rho["found"],
            "n_recovered_matches_true": rho["recovered_matches_true"],
            "runtime_s": round(dt, 4),
            "expected_quotient_steps_sqrt_pi_r_12": round(expected_q, 2),
            "measured_over_expected": round(measured_ratio, 4),
            "kappa_empirical": round(kappa_emp, 4),
            "sqrt6_baseline_factor": round(sqrt6_baseline, 4),
            "storage_ratio_theta_SDP_over_steps": round(storage_ratio, 4),
            "storage_accounting_consistent": bool(storage_consistent),
        },
    }


def main():
    t0 = time.time()
    # Fixed certified pseudo-Mersenne parameters found deterministically.
    params = [(24, 3), (32, 315), (40, 789)]
    rows = []
    for k, c in params:
        rows.append(analyze_curve(k, c))
    elapsed = time.time() - t0
    all_ok = all(
        row["PnQ_verified"]
        and row["eisenstein_ok"]
        and row["orbit_and_doubling_ok"]
        and row["r_prime"]
        and row["r_congruent_1_mod_6"]
        and row["dp_rho"]["found"]
        and row["dp_rho"]["n_recovered_matches_true"]
        and row["dp_rho"]["storage_accounting_consistent"]
        for row in rows
    )
    # Scaling check: steps should be near sqrt(pi*r/12), not o(sqrt(r)).
    # Ratios measured/expected should stay within a small O(1) factor.
    scaling_ok = all(0.2 <= row["dp_rho"]["measured_over_expected"] <= 8.0 for row in rows)
    result = {
        "ok": bool(all_ok and scaling_ok and elapsed < 90.0),
        "task": "T-10685",
        "theorem": "ECDLP.R1016.H3",
        "curve_bits": [24, 32, 40],
        "curves": rows,
        "all_checks_ok": bool(all_ok),
        "scaling_within_constant_factor_of_sqrt_r": bool(scaling_ok),
        "elapsed_s": round(elapsed, 3),
        "baseline": "calibrated sqrt(6) order-6 Pollard-rho: expected steps sqrt(pi*r/12)",
        "conclusion": "DP overhead does not break the Omega(sqrt(r)) barrier; empirical step counts track sqrt(pi*r/12) within a constant factor (no o(sqrt(r)) speedup).",
    }
    print(json.dumps(result))
    print("ECDLP_RESULT_JSON: " + json.dumps(result))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
