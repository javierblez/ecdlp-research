#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8892 (ECDLP.R415J0.H1):
j = 0 doubling and 3-/4-torsion identities on E_b : y^2 = x^3 + b.

For 10 explicit primes p = 1 (mod 3) (p = 1021,...,1741, b = 1):
  - certifies p prime, b nonzero, nonzero discriminant, and computes all
    F_p roots of psi_3 = 3x(x^3 + 4b) and f_4 = x^6 + 20b x^3 - 8b^2 by
    exact brute evaluation;
  - for every root x with nonzero square f(x) = x^3 + b, constructs the
    F_p points (x, +-sqrt(f(x))) and verifies unreduced [3]P = O (exact
    order 3) for psi_3 roots and unreduced [4]P = O with [2]P != O
    (exact order 4) for f_4 roots;
  - on 20 seeded random non-2-torsion points P per prime, computes the
    affine doubling 2P independently and checks exact agreement of
    (phi_2/(4f), f_4/(8y^3)) with 2P (y-coordinate up to sign), where
    phi_2 = x(x^3 - 8b); also checks the two Lean polynomial identities
    mod p and counts exact-sign matches.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

PRIMES = (1021, 1069, 1201, 1297, 1321, 1429, 1549, 1657, 1693, 1741)
B_COEF = 1
SEED = 8892
DOUBLING_TRIALS = 20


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
    q, s = p - 1, 0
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
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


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
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, p):
    if P is None or k == 0:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    res = None
    cur = P
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return res


def poly_eval(coeffs, x, p):
    v = 0
    for c in reversed(coeffs):
        v = (v * x + c) % p
    return v


def find_roots(coeffs, p):
    return [x for x in range(p) if poly_eval(coeffs, x, p) == 0]


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task": "T-8892",
        "theorem": "ECDLP.R415J0.H1",
        "seed": SEED,
        "b": B_COEF,
        "primes_total": len(PRIMES),
        "doubling_trials_per_prime": DOUBLING_TRIALS,
        "doubling_trials_total": 0,
        "doubling_x_matches": 0,
        "doubling_y_up_to_sign_matches": 0,
        "doubling_y_positive_matches": 0,
        "doubling_y_negative_matches": 0,
        "curve_identity_checks_ok": 0,
        "torsion_relation_checks_ok": 0,
        "psi3_roots_total": 0,
        "psi3_point_roots_tested": 0,
        "psi3_order3_ok": 0,
        "f4_roots_total": 0,
        "f4_point_roots_tested": 0,
        "f4_order4_ok": 0,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| p | b | #psi3 roots | #psi3 pts (ord3) | #f4 roots | "
        "#f4 pts (ord4) | doubling x/y+- matches |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---|", file=sys.stderr)

    for idx, p in enumerate(PRIMES):
        b = B_COEF
        p_ok = is_prime(p) and p % 3 == 1
        nonsing = (27 * b * b) % p != 0
        if not (p_ok and nonsing):
            violations += 1

        psi3 = [0, 12 * b, 0, 0, 3]  # 3x^4 + 12b x
        f4 = [-8 * b * b, 0, 0, 20 * b, 0, 0, 1]
        psi3_roots = find_roots(psi3, p)
        f4_roots = find_roots(f4, p)
        out["psi3_roots_total"] += len(psi3_roots)
        out["f4_roots_total"] += len(f4_roots)

        # 3-torsion points from psi_3 roots.
        pts3_tested = 0
        pts3_ok = 0
        for x in psi3_roots:
            rhs = (x * x % p * x + b) % p
            y = sqrt_mod(rhs, p)
            if y is None or y == 0:
                continue
            for yy in (y, (-y) % p):
                P = (x, yy)
                pts3_tested += 1
                r3 = ec_mul_unreduced(3, P, p)
                r1 = ec_mul_unreduced(1, P, p)
                if r3 is None and r1 == P:
                    pts3_ok += 1
                else:
                    violations += 1
        out["psi3_point_roots_tested"] += pts3_tested
        out["psi3_order3_ok"] += pts3_ok

        # 4-torsion points from f_4 roots.
        pts4_tested = 0
        pts4_ok = 0
        for x in f4_roots:
            rhs = (x * x % p * x + b) % p
            y = sqrt_mod(rhs, p)
            if y is None or y == 0:
                continue
            for yy in (y, (-y) % p):
                P = (x, yy)
                pts4_tested += 1
                r4 = ec_mul_unreduced(4, P, p)
                r2 = ec_mul_unreduced(2, P, p)
                if r4 is None and r2 is not None:
                    pts4_ok += 1
                else:
                    violations += 1
        out["f4_point_roots_tested"] += pts4_tested
        out["f4_order4_ok"] += pts4_ok

        # Random-point affine doubling checks.
        rng = random.Random(SEED * 1000 + p)
        dx_ok = dy_sign_ok = dy_pos_ok = dy_neg_ok = 0
        trials = 0
        while trials < DOUBLING_TRIALS:
            x = rng.randrange(p)
            y = sqrt_mod((x * x % p * x + b) % p, p)
            if y is None or y == 0:
                continue
            fval = (x * x % p * x + b) % p
            if fval == 0:
                continue
            P = (x, y)
            twoP = ec_add(P, P, p)
            if twoP is None:
                continue
            trials += 1
            xd, yd = twoP
            # Signal to double P directly, avoiding the point-at-infinity
            # branch since f != 0 (y != 0).
            lam = (3 * x * x) * pow((2 * y) % p, -1, p) % p
            xd2 = (lam * lam - 2 * x) % p
            yd2 = (lam * (x - xd2) - y) % p
            if (xd, yd) != (xd2, yd2):
                violations += 1
            phi2 = x * (x * x % p * x - 8 * b) % p
            f4val = (pow(x, 6, p) + 20 * b * pow(x, 3, p) - 8 * b * b) % p
            # Lean identities checked pointwise modulo p.
            if (pow(phi2, 3, p) + b * pow(4 * fval % p, 3, p) - f4val * f4val) % p == 0:
                out["curve_identity_checks_ok"] += 1
            else:
                violations += 1
            psi3val = 3 * x * (x * x % p * x + 4 * b) % p
            if (phi2 - 4 * x * fval + psi3val) % p == 0:
                out["torsion_relation_checks_ok"] += 1
            else:
                violations += 1
            x_formula = phi2 * pow((4 * fval) % p, -1, p) % p
            y_formula = f4val * pow((8 * pow(y, 3, p)) % p, -1, p) % p
            if xd == x_formula:
                dx_ok += 1
            else:
                violations += 1
            if yd == y_formula:
                dy_pos_ok += 1
                dy_sign_ok += 1
            elif yd == (-y_formula) % p:
                dy_neg_ok += 1
                dy_sign_ok += 1
            else:
                violations += 1

        out["doubling_trials_total"] += trials
        out["doubling_x_matches"] += dx_ok
        out["doubling_y_up_to_sign_matches"] += dy_sign_ok
        out["doubling_y_positive_matches"] += dy_pos_ok
        out["doubling_y_negative_matches"] += dy_neg_ok
        out.update({
            f"p{idx}": p,
            f"p{idx}_prime_mod3_ok": p_ok,
            f"p{idx}_nonsingular_ok": nonsing,
            f"p{idx}_psi3_roots": len(psi3_roots),
            f"p{idx}_psi3_pts_tested": pts3_tested,
            f"p{idx}_psi3_order3_ok": pts3_ok,
            f"p{idx}_f4_roots": len(f4_roots),
            f"p{idx}_f4_pts_tested": pts4_tested,
            f"p{idx}_f4_order4_ok": pts4_ok,
            f"p{idx}_doubling_trials": trials,
            f"p{idx}_doubling_x_matches": dx_ok,
            f"p{idx}_doubling_y_sign_matches": dy_sign_ok,
        })
        print(
            f"| {p} | {b} | {len(psi3_roots)} | {pts3_ok}/{pts3_tested} | "
            f"{len(f4_roots)} | {pts4_ok}/{pts4_tested} | "
            f"{dx_ok}/{dy_sign_ok} of {trials} |",
            file=sys.stderr,
        )

    expected_trials = len(PRIMES) * DOUBLING_TRIALS
    supported = (
        violations == 0
        and out["doubling_trials_total"] == expected_trials
        and out["doubling_x_matches"] == expected_trials
        and out["doubling_y_up_to_sign_matches"] == expected_trials
        and out["psi3_point_roots_tested"] > 0
        and out["psi3_order3_ok"] == out["psi3_point_roots_tested"]
        and out["f4_point_roots_tested"] > 0
        and out["f4_order4_ok"] == out["f4_point_roots_tested"]
        and all(out[f"p{i}_psi3_pts_tested"] > 0 for i in range(len(PRIMES)))
        and all(out[f"p{i}_f4_pts_tested"] > 0 for i in range(len(PRIMES)))
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8892 verification in {elapsed:.3f}s; "
        f"psi3 pts {out['psi3_order3_ok']}/{out['psi3_point_roots_tested']}, "
        f"f4 pts {out['f4_order4_ok']}/{out['f4_point_roots_tested']}, "
        f"doubling {out['doubling_x_matches']}/{out['doubling_trials_total']} "
        f"x and y+- {out['doubling_y_up_to_sign_matches']}/"
        f"{out['doubling_trials_total']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
