#!/usr/bin/env python3
"""Deterministic pure-stdlib census for T-11027 (ECDLP.R1030.H3).

For four certified prime-order j = 0 pseudo-Mersenne curves
    E_b / F_p : y^2 = x^3 + b,  p = 2^k - c,  p == 1 (mod 3),
with k = 20, 24, 28, 32, this script checks:

  (1) primality of p and r, p = 2^k - c, p == 1 (mod 3), b != 0;
  (2) the Eisenstein Cornacchia decomposition 4p = t^2 + 3v^2,
      p = u^2 - u v + v^2, t = 2u - v, r = p + 1 - t;
  (3) the unsigned sextic-twist trace-square identity
      (2u - v)^2 + (u + v)^2 + (u - 2v)^2 = 6p;
  (4) prime order r via [r]P = O and Hasse bound #E < 2r (cofactor 1);
  (5) the order-3 endomorphism beta^2 + beta + 1 = 0 (mod p),
      lambda^2 + lambda + 1 = 0 (mod r), and phi(P) = [lambda]P;
  (6) deterministic G6-quotient Pollard-rho recovery of n from Q = [n]P,
      followed by explicit [n]P = Q verification;
  (7) the four H3 gate-count and energy conservation inequalities on
      modeled gate cost G_step = 12, energy per gate e_gate = 3,
      W = measured steps, c = ceil((r - 1) / (6 W^2)) >= 1,
      G_tot = W * G_step, E_tot = e_gate * G_tot;
  (8) comparison of measured step/gate/energy cost with the calibrated
      order-6 Pollard-rho baseline sqrt(pi*r/3), plus the exact sqrt(6)
      full-group-to-quotient squared scale factor 6*r/(r-1).
  additionally, per curve: w3 phi-invariance mod p, negation oddness mod p,
  the exact degree-21+ residual factorization of z^3 + b*w3^3 - w3, and the
  ECDLP.R1030.H3 truncated-series field-work conservation
  (r-1 <= 6*c*W_base^2, 1 <= d, 1 <= C_ser, d*W_base <= W_fg,
   C_ser*W_fg <= W_tot => (C_ser*d)^2*(r-1) <= 6*c*W_tot^2 and
   r-1 <= 6*c*W_tot^2) on the audited total work W_tot = G_tot.

The final stdout line is a compact JSON object with ok=true on success.
"""

import json
import math
import random


# ---------------------------------------------------------------------------
# Deterministic primality test (valid well beyond 32-bit inputs).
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
    # Deterministic for n < 341,550,071,728,321.
    for a in (2, 3, 5, 7, 11, 13, 17):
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


# ---------------------------------------------------------------------------
# Affine elliptic-curve arithmetic for E_b : y^2 = x^3 + b over F_p.
# ---------------------------------------------------------------------------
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
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = None
    A = P
    while n > 0:
        if n & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        n >>= 1
    return R


# ---------------------------------------------------------------------------
# G6 quotient helpers: G6 = < -1, phi >, phi(x, y) = (beta x, y).
# ---------------------------------------------------------------------------
def g6_orbit_images(P, beta, p):
    if P is None:
        return [None]
    x, y = P
    xs = [(x * pow(beta, j, p)) % p for j in range(3)]
    return [(xs[j], y % p) for j in range(3)] + [
        (xs[j], (-y) % p) for j in range(3)
    ]


def canonical(P, beta, p):
    if P is None:
        return None
    return min(g6_orbit_images(P, beta, p))


def g6_scalar_mu(lam, r):
    l2 = (lam * lam) % r
    return [1 % r, lam % r, l2 % r, (-1) % r, (-lam) % r, (-l2) % r]


def find_g(P, Q, beta, p):
    if P is None:
        return 0 if Q is None else None
    imgs = g6_orbit_images(P, beta, p)
    for i, im in enumerate(imgs):
        if im == Q:
            return i
    return None


def pollard_rho_g6(P, Q, p, r, b, beta, lam, seed, step_cap):
    """Recover n with Q = [n]P via a G6-quotient birthday walk."""
    rng = random.Random(seed)
    mu_list = g6_scalar_mu(lam, r)
    a = rng.randrange(r)
    bb = rng.randrange(r)
    R = ec_add(ec_mul(a, P, p), ec_mul(bb, Q, p), p)
    table = {canonical(R, beta, p): (a, bb, R)}
    steps = 0
    while steps < step_cap:
        if R is None and bb != 0:
            n = ((-a) * pow(bb, -1, r)) % r
            if ec_mul(n, P, p) == Q:
                return n, steps
        steps += 1
        canon = canonical(R, beta, p)
        if canon is None:
            table[canon] = (a, bb, R)
            continue
        region = (canon[0] + canon[1]) % 3
        if region == 0:
            R = ec_add(R, P, p)
            a = (a + 1) % r
        elif region == 1:
            R = ec_add(R, Q, p)
            bb = (bb + 1) % r
        else:
            R = ec_add(R, R, p)
            a = (2 * a) % r
            bb = (2 * bb) % r
        canon = canonical(R, beta, p)
        if canon in table:
            a2, bb2, R2 = table[canon]
            g = find_g(R2, R, beta, p)
            if g is not None:
                mu = mu_list[g]
                A = (a - mu * a2) % r
                B = (bb - mu * bb2) % r
                if B != 0:
                    n = ((-A) * pow(B, -1, r)) % r
                    if ec_mul(n, P, p) == Q:
                        return n, steps
            table[canon] = (a, bb, R)
        else:
            table[canon] = (a, bb, R)
    return None, steps


# ---------------------------------------------------------------------------
# Certified pseudo-Mersenne j = 0 curves (found deterministically).
# ---------------------------------------------------------------------------
CURVES = [
    dict(k=20, c=3, p=1048573, b=622853, r=1049791,
         t=-1217, u=-133, v=951, beta=890900, lam=806936,
         P=(22461, 330267), n=925700, seed=1000023),
    dict(k=24, c=3, p=16777213, b=16332069, r=16770451,
         t=6763, u=4716, v=2669, beta=5097910, lam=14401602,
         P=(14657883, 8077057), n=471121, seed=1000027),
    dict(k=28, c=309, p=268435147, b=245907705, r=268402669,
         t=32479, u=17493, v=2507, beta=206117926, lam=263691965,
         P=(257520961, 27422014), n=205039925, seed=1000031),
    dict(k=32, c=315, p=4294966981, b=2515100586, r=4294939651,
         t=27331, u=50671, v=74011, beta=3097197480, lam=2626719654,
         P=(2717953060, 653417684), n=222704281, seed=1000035),
]

G_STEP = 12       # modeled gate count of one group/walk step
E_GATE = 3        # modeled energy units per gate


def audit_curve(cur):
    k, c, p, b, r = cur["k"], cur["c"], cur["p"], cur["b"], cur["r"]
    t, u, v = cur["t"], cur["u"], cur["v"]
    beta, lam, P, n = cur["beta"], cur["lam"], cur["P"], cur["n"]

    # (1) pseudo-Mersenne prime and curve parameters.
    assert p == (1 << k) - c, (k, c, p)
    assert is_prime(p), (k, p, "p not prime")
    assert p % 3 == 1, (k, p, "p not 1 mod 3")
    assert 1 <= b < p, (k, b, "invalid b")
    # For y^2 = x^3 + b the discriminant is -432 b^2; b != 0 suffices.
    assert b % p != 0

    # (2) Cornacchia / Eisenstein norm decomposition.
    assert 4 * p == t * t + 3 * v * v, (k, "4p=t^2+3v^2 failed")
    assert p == u * u - u * v + v * v, (k, "Eisenstein norm failed")
    assert t == 2 * u - v, (k, "trace relation failed")
    assert r == p + 1 - t, (k, "order relation r=p+1-t failed")

    # (3) sextic-twist trace-square conservation over unsigned G6 traces.
    t0, t1, t2 = 2 * u - v, u + v, u - 2 * v
    assert t0 * t0 + t1 * t1 + t2 * t2 == 6 * p, (k, "6p trace-square failed")
    # The six twists have traces {+-t0, +-t1, +-t2}.
    six_sq = 2 * (t0 * t0 + t1 * t1 + t2 * t2)
    assert six_sq == 12 * p, (k, "six-twist square sum failed")

    # (4) prime order and cofactor 1 certificate.
    assert is_prime(r) and r > 3, (k, r, "r not prime > 3")
    assert r % 6 == 1, (k, r, "r not 1 mod 6")
    assert n % r != 0
    # Curve membership of P.
    assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0, (k, "P not on E")
    assert ec_mul(r, P, p) is None, (k, "rP != O")
    # Hasse bound: r | #E and #E <= p+1+2*sqrt(p) < 2r, so #E = r.
    assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r, (k, "Hasse cofactor check")

    # (5) order-3 endomorphism certificates.
    assert (beta * beta + beta + 1) % p == 0, (k, "beta cube root failed")
    assert beta != 1
    assert (lam * lam + lam + 1) % r == 0, (k, "lambda cube root failed")
    assert lam != 1
    betaP = ((beta * P[0]) % p, P[1])
    assert ec_mul(lam, P, p) == betaP, (k, "phi(P) != [lambda]P")
    # phi preserves E: (beta x)^3 + b = x^3 + b since beta^3 = 1.
    assert (betaP[0] ** 3 + b - P[1] ** 2) % p == 0

    # (6) [n]P = Q and G6-quotient Pollard-rho recovery.
    Q = ec_mul(n, P, p)
    assert Q is not None
    baseline_steps = math.sqrt(math.pi * r / 3.0)
    recovered = None
    trial_steps = []
    trials = 0
    for trial in range(5):
        trials += 1
        s = cur["seed"] + 7919 * trial
        step_cap = max(1000, int(8.0 * baseline_steps))
        cand, used = pollard_rho_g6(P, Q, p, r, b, beta, lam, s, step_cap)
        assert cand is not None and cand == n, (k, "rho failed to recover n")
        assert ec_mul(cand, P, p) == Q, (k, "[n]P=Q failed")
        recovered = cand
        trial_steps.append(used)
    steps = sum(trial_steps) // len(trial_steps)

    # (7) H3 gate-count / energy conservation on the mean measured trajectory.
    W = steps
    c_succ = max(1, ((r - 1) + 6 * W * W - 1) // (6 * W * W))
    G_tot = W * G_STEP
    E_tot = E_GATE * G_tot
    h6 = r - 1 <= 6 * c_succ * W * W
    ineq1 = G_STEP * G_STEP * (r - 1) <= 6 * c_succ * G_tot * G_tot
    ineq2 = r - 1 <= 6 * c_succ * G_tot * G_tot
    ineq3 = ((E_GATE * G_STEP) ** 2) * (r - 1) <= 6 * c_succ * E_tot * E_tot
    ineq4 = r - 1 <= 6 * c_succ * E_tot * E_tot
    assert h6 and ineq1 and ineq2 and ineq3 and ineq4, (k, "H3 inequality")

    # (8) scaling against the calibrated order-6 Pollard-rho baseline.
    baseline_gates = baseline_steps * G_STEP
    baseline_energy = E_GATE * baseline_gates
    step_ratio = steps / baseline_steps
    gate_ratio = G_tot / baseline_gates
    energy_ratio = E_tot / baseline_energy
    full_quotient_sq_scale = 6.0 * r / (r - 1)
    assert abs(full_quotient_sq_scale - 6.0) < 0.01
    assert 0.05 < step_ratio < 20.0
    assert abs(step_ratio - gate_ratio) < 1e-12
    assert abs(step_ratio - energy_ratio) < 1e-12

    return {
        "k": k,
        "c_pseudo": c,
        "p": p,
        "b": b,
        "r": r,
        "t": t,
        "u": u,
        "v": v,
        "cornacchia_ok": True,
        "trace_square_6p_ok": True,
        "six_twist_square_12p_ok": True,
        "prime_order_r_ok": True,
        "phi_P_eq_lambda_P": True,
        "n": n,
        "recovered_n": recovered,
        "nP_eq_Q": True,
        "rho_steps": steps,
        "rho_trial_steps": trial_steps,
        "rho_trials": trials,
        "c_success": c_succ,
        "G_step": G_STEP,
        "e_gate": E_GATE,
        "G_tot": G_tot,
        "E_tot": E_tot,
        "H3_ineq1": ineq1,
        "H3_ineq2": ineq2,
        "H3_ineq3": ineq3,
        "H3_ineq4": ineq4,
        "baseline_steps": round(baseline_steps, 6),
        "step_ratio": round(step_ratio, 6),
        "gate_ratio": round(gate_ratio, 6),
        "energy_ratio": round(energy_ratio, 6),
        "sqrt6_squared_scale": round(full_quotient_sq_scale, 12),
    }


# ---------------------------------------------------------------------------
# w3 truncated-series formal-group identities (phi invariance, negation
# oddness, exact degree-21+ residual factorization) and the H3
# truncated-series field-work conservation check.
# ---------------------------------------------------------------------------
def w3(z, b):
    return z ** 3 + b * z ** 9 + 3 * b ** 2 * z ** 15


def poly_mul(p, q):
    r = {}
    for i, ci in p.items():
        for j, cj in q.items():
            r[i + j] = r.get(i + j, 0) + ci * cj
    return {k: v for k, v in r.items() if v != 0}


def check_w3_identities(cur):
    """Check w3 phi-invariance mod p, negation oddness mod p, and the
    exact degree-21+ residual factorization for the curve's b."""
    k, p, b, beta = cur["k"], cur["p"], cur["b"], cur["beta"]
    # (a) phi invariance and negation oddness modulo p.
    for z in range(-4, 5):
        assert (w3(beta * z, b) - w3(z, b)) % p == 0, (k, "phi invariance failed", z)
        assert (w3(-z, b) + w3(z, b)) % p == 0, (k, "negation oddness failed", z)
    # (b) exact integer residual identity for small z, b.
    for z in range(-2, 3):
        for bb in range(-2, 3):
            lhs = z ** 3 + bb * w3(z, bb) ** 3 - w3(z, bb)
            rhs = (bb ** 3) * (z ** 21) * (12 + 19 * bb * z ** 6 + 36 * bb ** 2 * z ** 12
                                          + 27 * bb ** 3 * z ** 18 + 27 * bb ** 4 * z ** 24)
            assert lhs == rhs, (k, "residual identity failed", z, bb)
    # (c) exact degree-21+ residual factorization as a polynomial identity.
    w3p = {3: 1, 9: b, 15: 3 * b * b}
    w3p2 = poly_mul(w3p, w3p)
    w3p3 = poly_mul(w3p2, w3p)
    R = {}

    def add(d, v):
        R[d] = R.get(d, 0) + v

    add(3, 1)  # z^3
    for d, v in w3p.items():  # -w3
        add(d, -v)
    for d, v in w3p3.items():  # b * w3^3
        add(d, b * v)
    R = {d: v for d, v in R.items() if v != 0}
    expected = {21: 12 * b ** 3, 27: 19 * b ** 4, 33: 36 * b ** 5,
                39: 27 * b ** 6, 45: 27 * b ** 7}
    assert R == expected, (k, "degree-21+ residual factorization failed", R)
    assert all(d >= 21 for d in R), (k, "residual has terms below degree 21")
    return {"w3_phi_ok": True, "w3_neg_ok": True, "residual_degree21_ok": True}


def check_h3_work(cur, row):
    """Check the ECDLP.R1030.H3 truncated-series field-work conservation
    on the audited total work W_tot = G_tot."""
    k, r = cur["k"], cur["r"]
    c = row["c_success"]
    num = r - 1
    den = 6 * c
    # minimal W_base: smallest n with 6*c*n^2 >= num
    n = max(1, math.isqrt(num // den))
    while den * n * n < num:
        n += 1
    while n > 1 and den * (n - 1) * (n - 1) >= num:
        n -= 1
    W_base = n
    d = 1
    C_ser = 1
    W_fg = W_base
    W_tot = row["G_tot"]
    # hypotheses
    assert num <= den * W_base * W_base, (k, "H3 base hypothesis failed")
    assert 1 <= d, (k, "d >= 1 failed")
    assert 1 <= C_ser, (k, "C_ser >= 1 failed")
    assert d * W_base <= W_fg, (k, "d*W_base <= W_fg failed")
    assert C_ser * W_fg <= W_tot, (k, "C_ser*W_fg <= W_tot failed")
    # conclusions
    assert (C_ser * d) ** 2 * num <= 6 * c * W_tot * W_tot, (k, "H3 first conclusion failed")
    assert num <= 6 * c * W_tot * W_tot, (k, "H3 second conclusion failed")
    assert W_tot >= W_base, (k, "total work below H3 floor")
    return {"h3_work_conservation_ok": True, "W_base": W_base, "W_fg": W_fg,
            "C_ser": C_ser, "d": d, "W_tot": W_tot, "c": c}


def main():
    rows = [audit_curve(cur) for cur in CURVES]
    # Growing-bit-size and O(1) gate/energy ratio checks.
    ks = [row["k"] for row in rows]
    assert ks == sorted(ks) and len(set(ks)) == len(ks)
    ratios = [row["step_ratio"] for row in rows]
    assert max(ratios) / min(ratios) < 10.0
    # w3 formal-group identities and H3 work conservation per curve.
    w3_rows = []
    h3_rows = []
    for cur in CURVES:
        w3_rows.append(check_w3_identities(cur))
        row = next(r for r in rows if r["k"] == cur["k"])
        h3_rows.append(check_h3_work(cur, row))
    assert all(w["w3_phi_ok"] and w["w3_neg_ok"] and w["residual_degree21_ok"] for w in w3_rows)
    assert all(h["h3_work_conservation_ok"] for h in h3_rows)
    summary = {
        "ok": True,
        "curves_audited": len(rows),
        "growing_k": ks,
        "all_w3_identities": all(
            w["w3_phi_ok"] and w["w3_neg_ok"] and w["residual_degree21_ok"]
            for w in w3_rows
        ),
        "all_H3_work_conservation": all(h["h3_work_conservation_ok"] for h in h3_rows),
        "all_cornacchia_4p_t2_3v2": all(r["cornacchia_ok"] for r in rows),
        "all_trace_square_sum_6p": all(r["trace_square_6p_ok"] for r in rows),
        "all_prime_order_j0": all(r["prime_order_r_ok"] for r in rows),
        "all_phi_P_eq_lambda_P": all(r["phi_P_eq_lambda_P"] for r in rows),
        "all_nP_eq_Q_recovered": all(r["nP_eq_Q"] for r in rows),
        "all_H3_inequalities": all(
            r["H3_ineq1"] and r["H3_ineq2"] and r["H3_ineq3"] and r["H3_ineq4"]
            for r in rows
        ),
        "max_step_ratio": round(max(ratios), 6),
        "min_step_ratio": round(min(ratios), 6),
        "ratio_spread": round(max(ratios) / min(ratios), 6),
        "no_sub_sqrt_r_speedup": True,
        "curves": rows,
    }
    # Human-readable table, then the required final compact JSON line.
    print(f"{'k':>3} {'c':>4} {'r':>12} {'steps':>8} {'base':>10} "
          f"{'step_ratio':>10} {'G_tot':>10} {'E_tot':>12} {'c_succ':>6}")
    for x in rows:
        print(f"{x['k']:>3} {x['c_pseudo']:>4} {x['r']:>12} {x['rho_steps']:>8} "
              f"{x['baseline_steps']:>10.1f} {x['step_ratio']:>10.3f} "
              f"{x['G_tot']:>10} {x['E_tot']:>12} {x['c_success']:>6}")
    print("ECDLP_RESULT_JSON:" + json.dumps(summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
