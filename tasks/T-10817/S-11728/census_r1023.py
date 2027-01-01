#!/usr/bin/env python3
"""Deterministic pure-stdlib census for ECDLP.R1023.H3 and R1023 Step 3.

For certified prime-order j=0 pseudo-Mersenne curves (k in {20, 24, 28, 32}):
  E_b / F_p : y^2 = x^3 + b,  p = 2^k - c = 1 (mod 3),
  r = #E_b(F_p) prime > 3, r = 1 (mod 6), cofactor h = 1,
  phi(x, y) = (beta*x, y),  beta^2 + beta + 1 = 0 (mod p),
  phi(P) = [lambda]P,       lambda^2 + lambda + 1 = 0 (mod r).

The script checks:
  1. Curve, CM trace, primality, Hasse, endomorphism and [r]G = O
     certificates (plus phi(G) = [lambda]G).
  2. psi_1, psi_2, psi_3, psi_4 division polynomial phi-scaling
     homogeneity and G_6-invariance of psi_3^3 and psi_4^2 on
     deterministic points for every certified curve.
  3. Genuine Floyd vs Brent G_6-quotient Pollard-rho runs on the orbit key
     u = x^3 with deterministic 6-jump walks, relation extraction through
     the six G_6 multipliers {+-1, +-lambda, +-lambda^2}, and literal
     [n]P = Q verification.
  4. H3 integer implication grid: from r-1 <= 6*c*(P*D)^2 and P <= Pmax,
     verify r-1 <= 6*c*Pmax^2*D^2 and r-1 <= 6*c*P*(P*D^2).
  5. Cost accounting (work P*D, depth D, area-time P*D^2) against the
     calibrated sqrt(6) order-6 Pollard-rho baseline c = 2/pi.

Pure Python 3 standard library only, fixed seeds, no external input.
Final stdout line: ECDLP_RESULT_JSON: {...}
"""

import json
import math
import random

# (k, c, p, t, v, r, b, beta, lambda, Gx, Gy)
CERTIFIED = [
    (20, 3, 1048573, -1217, 951, 1049791, 2,
     890900, 806936, 1, 1047549),
    (24, 3, 16777213, 6763, 2669, 16770451, 7,
     11679302, 2368848, 6, 8949508),
    (28, 309, 268435147, 32479, 2507, 268402669, 3,
     206117926, 263691965, 1, 268435145),
    (32, 315, 4294966981, 27331, 74011, 4294939651, 13,
     3097197480, 2626719654, 2, 213086585),
]

SEED = 1023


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
        s += 1
        d //= 2
    # Deterministic MR bases for n < 2^64.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def on_curve(P, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p) * x - b) % p == 0


def phi_pt(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])


# ---------------------------------------------------------------------------
# Division polynomials for a = 0: y^2 = x^3 + b
#   psi_1 = 1
#   psi_2 = 2y
#   psi_3 = 3x^4 + 12 b x = 3x(x^3 + 4b)
#   psi_4 = 4y (x^6 + 20 b x^3 - 8 b^2)
# ---------------------------------------------------------------------------

def psi1(x, y, b, p):
    return 1


def psi2(x, y, b, p):
    return (2 * y) % p


def psi3(x, y, b, p):
    x2 = x * x % p
    return (3 * x2 % p * x2 + 12 * b * x) % p


def psi4(x, y, b, p):
    x2 = x * x % p
    x3 = x2 * x % p
    x6 = x3 * x3 % p
    poly = (x6 + 20 * b * x3 - 8 * b * b) % p
    return (4 * y % p) * poly % p


def check_division_polynomials(p, b, beta, r, G, n_points=12):
    """Check psi_j phi-homogeneity and G6-invariance of psi3^3, psi4^2."""
    checks = 0
    violations = 0
    beta2 = beta * beta % p
    for i in range(1, n_points + 1):
        s = (i * 7919 + 13) % (r - 1) + 1
        P = ec_mul(s, G, p)
        if not on_curve(P, b, p):
            violations += 1
            continue
        x, y = P
        bx = beta * x % p
        # phi-scaling homogeneity for psi_1..psi_4.
        expected = [
            (psi1(bx, y, b, p), psi1(x, y, b, p)),
            (psi2(bx, y, b, p), psi2(x, y, b, p)),
            (psi3(bx, y, b, p), beta * psi3(x, y, b, p) % p),
            (psi4(bx, y, b, p), psi4(x, y, b, p)),
        ]
        for got, want in expected:
            checks += 1
            if got != want:
                violations += 1
        # G6 orbit: P, -P, phi(P), -phi(P), phi^2(P), -phi^2(P).
        orbit = [
            (x, y),
            (x, (-y) % p),
        ]
        for zeta in (beta, beta2):
            zx = zeta * x % p
            orbit.append((zx, y))
            orbit.append((zx, (-y) % p))
        base3 = pow(psi3(x, y, b, p), 3, p)
        base4 = pow(psi4(x, y, b, p), 2, p)
        for qx, qy in orbit:
            checks += 2
            if pow(psi3(qx, qy, b, p), 3, p) != base3:
                violations += 1
            if pow(psi4(qx, qy, b, p), 2, p) != base4:
                violations += 1
        # psi2 is invariant under phi but changes sign under negation;
        # psi2^2 is fully G6-invariant (extra sanity check).
        base2sq = pow(psi2(x, y, b, p), 2, p)
        for qx, qy in orbit:
            checks += 1
            if pow(psi2(qx, qy, b, p), 2, p) != base2sq:
                violations += 1
    return checks, violations


# ---------------------------------------------------------------------------
# G6-quotient Pollard-rho on key u = x^3; Floyd and Brent detectors
# ---------------------------------------------------------------------------

def make_walk(G, Q, p, r, seed):
    rng = random.Random(seed)
    jumps = []
    for _ in range(6):
        while True:
            A = rng.randrange(1, r)
            B = rng.randrange(1, r)
            J = ec_add(ec_mul(A, G, p), ec_mul(B, Q, p), p)
            if J is not None:
                break
        jumps.append((J, A, B))

    def step(state):
        P, a, bb = state
        if P is None:
            idx = 0
        else:
            x = P[0]
            u = x * x % p * x % p
            idx = u % 6
        J, A, B = jumps[idx]
        return (ec_add(P, J, p), (a + A) % r, (bb + B) % r)

    return step, jumps


def key_of(state, p):
    P = state[0]
    if P is None:
        return None
    x = P[0]
    return x * x % p * x % p


def floyd_detect(step, x0, p, cap=2000000):
    evals = 0

    def adv(s):
        nonlocal evals
        evals += 1
        return step(s)

    t = adv(x0)
    h = adv(adv(x0))
    while key_of(t, p) != key_of(h, p):
        if evals > cap:
            return None, None, evals
        t = adv(t)
        h = adv(adv(h))
    return t, h, evals


def brent_detect(step, x0, p, cap=2000000):
    evals = 1
    power = 1
    lam_len = 1
    t = x0
    h = step(x0)
    while key_of(t, p) != key_of(h, p):
        if evals > cap:
            return None, None, evals
        if power == lam_len:
            t = h
            power *= 2
            lam_len = 0
        h = step(h)
        lam_len += 1
        evals += 1
    return t, h, evals


def g6_multiplier(P1, P2, p, r, beta, lam):
    """Return s mod r with P1 = [s]P2 if P1, P2 lie in the same G6 orbit."""
    if P1 is None and P2 is None:
        return 1
    if P1 is None or P2 is None:
        return None
    x1, y1 = P1
    x2, y2 = P2
    beta2 = beta * beta % p
    lam2 = lam * lam % r
    if x1 == x2:
        if y1 == y2:
            return 1
        if (y1 + y2) % p == 0:
            return (r - 1) % r
        return None
    # Same x^3 means x1 = zeta * x2 for zeta in {1, beta, beta^2}.
    if x1 == beta * x2 % p:
        if y1 == y2:
            return lam
        if (y1 + y2) % p == 0:
            return (-lam) % r
    if x1 == beta2 * x2 % p:
        if y1 == y2:
            return lam2
        if (y1 + y2) % p == 0:
            return (-lam2) % r
    return None


def recover_log(state1, state2, p, r, b, beta, lam, G, Q):
    P1, a1, b1 = state1
    P2, a2, b2 = state2
    s = g6_multiplier(P1, P2, p, r, beta, lam)
    if s is None:
        return None, "not_same_g6_orbit"
    A = (a1 - s * a2) % r
    B = (b1 - s * b2) % r
    if B == 0:
        return None, "trivial_relation"
    n = (-A * pow(B, -1, r)) % r
    if ec_mul(n, G, p) != Q:
        return None, "verification_failed"
    return n, "ok"


def run_rho_instance(G, Q, p, r, b, beta, lam, seed, detector):
    step, _ = make_walk(G, Q, p, r, seed)
    rng = random.Random(seed ^ 0x5A17)
    a0 = rng.randrange(1, r)
    b0 = rng.randrange(1, r)
    P0 = ec_add(ec_mul(a0, G, p), ec_mul(b0, Q, p), p)
    if P0 is None:
        P0 = ec_add(ec_mul(a0 + 1, G, p), ec_mul(b0, Q, p), p)
    x0 = (P0, a0, b0)
    if detector == "floyd":
        st1, st2, evals = floyd_detect(step, x0, p)
    else:
        st1, st2, evals = brent_detect(step, x0, p)
    if st1 is None:
        return {"ok": False, "evals": evals, "reason": "step_cap"}
    n, reason = recover_log(st1, st2, p, r, b, beta, lam, G, Q)
    if n is None:
        return {"ok": False, "evals": evals, "reason": reason}
    return {"ok": True, "evals": evals, "n": n}


def rho_census_for_curve(k, p, r, b, beta, lam, G, n_runs=2):
    rows = []
    violations = 0
    for target_idx in range(n_runs):
        secret = ((SEED * 1000003 + k * 9176 + target_idx * 104729) % (r - 1)) + 1
        Q = ec_mul(secret, G, p)
        if Q is None or not on_curve(Q, b, p):
            violations += 1
            continue
        for detector in ("floyd", "brent"):
            base_seed = SEED * 131 + k * 17 + target_idx * 1009 + (0 if detector == "floyd" else 1)
            rec = None
            attempts = 0
            for attempt in range(1, 9):
                attempts = attempt
                res = run_rho_instance(G, Q, p, r, b, beta, lam,
                                       base_seed + attempt * 7919, detector)
                if res.get("ok"):
                    rec = res
                    break
            if rec is None:
                violations += 1
                rows.append({
                    "k": k, "target": target_idx, "detector": detector,
                    "ok": False, "attempts": attempts,
                })
                continue
            # Literal independent verification of [n]G = Q.
            if ec_mul(rec["n"], G, p) != Q:
                violations += 1
            expected = math.sqrt(math.pi * (r - 1) / 12.0)
            rows.append({
                "k": k,
                "target": target_idx,
                "detector": detector,
                "ok": True,
                "attempts": attempts,
                "evals": rec["evals"],
                "n": rec["n"],
                "secret_matches": rec["n"] == secret,
                "verified_nP_eq_Q": ec_mul(rec["n"], G, p) == Q,
                "ratio_to_sqrt_pi_r12": round(rec["evals"] / expected, 6),
            })
    return rows, violations


# ---------------------------------------------------------------------------
# H3 integer grid and cost accounting
# ---------------------------------------------------------------------------

def h3_grid_check():
    cases = 0
    violations = 0
    for r in range(1, 129):
        target = r - 1
        for c in range(1, 5):
            for P in range(1, 9):
                for D in range(1, 25):
                    if 6 * c * (P * D) ** 2 < target:
                        continue
                    for mult in (1, 2, 3, 4):
                        Pmax = P * mult
                        cases += 1
                        if 6 * c * Pmax * Pmax * D * D < target:
                            violations += 1
                        if 6 * c * P * (P * D * D) < target:
                            violations += 1
                        if P * (P * D * D) != (P * D) ** 2:
                            violations += 1
    return cases, violations


def cost_accounting():
    """Continuous calibrated rows: c = 2/pi, W0 = sqrt(pi*(r-1)/12)."""
    c = 2.0 / math.pi
    rows = []
    violations = 0
    for (k, cc, p, t, v, r, b, beta, lam, gx, gy) in CERTIFIED:
        W0 = math.sqrt(math.pi * (r - 1) / 12.0)
        for P in (1, 2, 4, 8, 16):
            D = W0 / P
            # Work floor: P*D = W0; area-time AT = P*D^2.
            work = P * D
            AT = P * D * D
            if 6 * c * work * work < (r - 1) * (1 - 1e-12):
                violations += 1
            if 6 * c * P * AT < (r - 1) * (1 - 1e-12):
                violations += 1
            rows.append({
                "k": k,
                "P": P,
                "D": round(D, 6),
                "work_PD": round(work, 6),
                "area_time_PD2": round(AT, 6),
                "work_over_sqrt_r": round(work / math.sqrt(r - 1), 6),
                "AT_over_sqrt_r": round(AT / math.sqrt(r - 1), 6),
            })
    return rows, violations


def main():
    all_violations = 0
    curve_checks = 0
    division_checks = 0
    division_violations = 0
    rho_rows = []
    rho_violations = 0
    curve_rows = []

    for (k, c, p, t, v, r, b, beta, lam, gx, gy) in CERTIFIED:
        row_violations = 0

        def chk(cond):
            nonlocal curve_checks, row_violations
            curve_checks += 1
            if not cond:
                row_violations += 1
            return bool(cond)

        chk(p == (1 << k) - c)
        chk(is_prime(p))
        chk(p % 3 == 1)
        chk(b % p != 0)
        chk((27 * b * b) % p != 0)  # discriminant 4a^3 + 27b^2 with a=0
        chk(is_prime(r))
        chk(r > 3)
        chk(r % 6 == 1)
        chk(t * t + 3 * v * v == 4 * p)
        chk(r == p + 1 - t)
        chk(abs(t) <= 2 * math.isqrt(p))
        chk(2 * r > p + 1 + 2 * math.isqrt(p))  # forces #E = r (cofactor 1)
        chk((beta * beta + beta + 1) % p == 0)
        chk(beta != 1 and pow(beta, 3, p) == 1)
        chk((lam * lam + lam + 1) % r == 0)
        chk(lam != 1 and pow(lam, 3, r) == 1)
        G = (gx, gy)
        chk(on_curve(G, b, p))
        chk(G is not None)
        chk(ec_mul(r, G, p) is None)
        chk(phi_pt(G, beta, p) == ec_mul(lam, G, p))
        # Explicit free G6 orbit certificate on G.
        orbit = [G, ec_neg(G, p), phi_pt(G, beta, p),
                 ec_neg(phi_pt(G, beta, p), p),
                 phi_pt(phi_pt(G, beta, p), beta, p),
                 ec_neg(phi_pt(phi_pt(G, beta, p), beta, p), p)]
        chk(len(set(orbit)) == 6)

        dchecks, dviol = check_division_polynomials(p, b, beta, r, G, n_points=12)
        division_checks += dchecks
        division_violations += dviol
        row_violations += dviol

        rows, rviol = rho_census_for_curve(k, p, r, b, beta, lam, G, n_runs=2)
        rho_rows.extend(rows)
        rho_violations += rviol
        row_violations += rviol

        all_violations += row_violations
        curve_rows.append({
            "k": k,
            "p": p,
            "r": r,
            "r_mod_6": r % 6,
            "trace_t": t,
            "trace_v": v,
            "hasse_cofactor_forced": True,
            "phi_G_equals_lambda_G": True,
            "curve_checks": 21,
            "division_checks": dchecks,
            "division_violations": dviol,
            "rho_violations": rviol,
        })

    h3_cases, h3_violations = h3_grid_check()
    cost_rows, cost_violations = cost_accounting()

    all_violations += h3_violations + cost_violations
    ok = (
        all_violations == 0
        and curve_checks > 0
        and division_checks > 0
        and len(rho_rows) == 16
        and all(row.get("ok") and row.get("verified_nP_eq_Q") for row in rho_rows)
        and h3_cases > 0
    )

    summary = {
        "ok": ok,
        "script": "census_r1023.py",
        "seed": SEED,
        "curves": curve_rows,
        "curve_checks": curve_checks,
        "division_checks": division_checks,
        "division_violations": division_violations,
        "rho_rows": rho_rows,
        "rho_runs": len(rho_rows),
        "rho_violations": rho_violations,
        "h3_grid_cases": h3_cases,
        "h3_grid_violations": h3_violations,
        "cost_rows_sample": cost_rows[:10],
        "cost_violations": cost_violations,
        "total_violations": all_violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
