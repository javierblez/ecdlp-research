#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8893 (ECDLP.R415J0.H2):
Exact x^3-collapsed closed forms of psi_5 and phi_3 on E_b : y^2 = x^3 + b.

For 10 explicit primes p = 1 (mod 3) with b = 1
(p = 1201, 2011, 2131, 2161, 2791, 3541, 3931, 4021, 4801, 5641):
  - certifies p prime, p = 1 (mod 3), b nonzero, nonzero discriminant;
  - finds all F_p roots of psi_5(x) = 32 f^2 f_4 - psi_3^3 (and checks the
    closed form 5x^12 + 380b x^9 - 240b^2 x^6 - 1600b^3 x^3 - 256b^4 at
    every root), constructs both F_p points (x, +-sqrt(x^3+b)), and checks
    exact order 5 via unreduced [5]P = O and [k]P != O for k = 1..4;
  - on 20 seeded random points P per prime (psi_3(x) != 0), computes
    unreduced [3]P and verifies x([3]P) = phi_3(x) / psi_3(x)^2 with
    phi_3(x) = x psi_3(x)^2 - 8 f f_4 = x^9 - 96b x^6 + 48b^2 x^3 + 64b^3
    and psi_3(x) = 3x(x^3 + 4b).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

PRIMES = (1201, 2011, 2131, 2161, 2791, 3541, 3931, 4021, 4801, 5641)
B_COEF = 1
SEED = 8893
RANDOM_TRIALS = 20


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


def polys_mod(p, b):
    f = [b, 0, 0, 1]
    f4 = [-8 * b * b, 0, 0, 20 * b, 0, 0, 1]
    psi3 = [0, 12 * b, 0, 0, 3]
    psi5_sparse = [-256 * b ** 4, 0, 0, -1600 * b ** 3, 0, 0,
                   -240 * b ** 2, 0, 0, 380 * b, 0, 0, 5]
    phi3_closed = [64 * b ** 3, 0, 0, 48 * b ** 2, 0, 0,
                   -96 * b, 0, 0, 1]
    return f, f4, psi3, psi5_sparse, phi3_closed


def poly_eval(coeffs, x, p):
    v = 0
    for c in reversed(coeffs):
        v = (v * x + c) % p
    return v


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8893",
        "theorem": "ECDLP.R415J0.H2",
        "seed": SEED,
        "b": B_COEF,
        "primes_total": len(PRIMES),
        "random_trials_per_prime": RANDOM_TRIALS,
        "psi5_roots_total": 0,
        "psi5_closed_agreement_ok": 0,
        "psi5_point_roots_tested": 0,
        "psi5_order5_exact_ok": 0,
        "random_trials_total": 0,
        "x3_formula_matches": 0,
        "phi3_closed_agreement_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| p | #psi5 roots | pts ord5 | random x3 formula | phi3 closed |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|", file=sys.stderr)

    for idx, p in enumerate(PRIMES):
        b = B_COEF
        p_ok = is_prime(p) and p % 3 == 1
        nonsing = (27 * b * b) % p != 0
        if not (p_ok and nonsing):
            violations += 1
        f, f4, psi3, psi5, phi3_closed = polys_mod(p, b)

        # All F_p roots of recurrence-derived psi_5.
        roots = []
        for x in range(p):
            fx = (x * x % p * x + b) % p
            psi3x = poly_eval(psi3, x, p)
            f4x = poly_eval(f4, x, p)
            sparse = (32 * fx % p * fx % p * f4x - pow(psi3x, 3, p)) % p
            closed = poly_eval(psi5, x, p)
            if sparse != closed:
                violations += 1
            if sparse == 0:
                roots.append(x)
                out["psi5_closed_agreement_ok"] += 1
        out["psi5_roots_total"] += len(roots)

        pts_tested = 0
        pts_ok = 0
        for x in roots:
            rhs = (x * x % p * x + b) % p
            y = sqrt_mod(rhs, p)
            if y is None or y == 0:
                violations += 1
                continue
            for yy in (y, (-y) % p):
                P = (x, yy)
                pts_tested += 1
                r5 = ec_mul_unreduced(5, P, p)
                exact = r5 is None
                if exact:
                    for k in (1, 2, 3, 4):
                        if ec_mul_unreduced(k, P, p) is None:
                            exact = False
                            break
                if exact:
                    pts_ok += 1
                else:
                    violations += 1
        out["psi5_point_roots_tested"] += pts_tested
        out["psi5_order5_exact_ok"] += pts_ok

        # Random points: x([3]P) = phi_3(x) / psi_3(x)^2.
        rng = random.Random(SEED * 1000 + p)
        trials = 0
        x3_ok = 0
        phi3_closed_ok = 0
        while trials < RANDOM_TRIALS:
            x = rng.randrange(p)
            fx = (x * x % p * x + b) % p
            y = sqrt_mod(fx, p)
            if y is None or y == 0 or fx == 0:
                continue
            psi3x = poly_eval(psi3, x, p)
            if psi3x == 0:
                continue
            P = (x, y)
            threeP = ec_mul_unreduced(3, P, p)
            if threeP is None:
                continue
            trials += 1
            x3, y3 = threeP
            # Check phi3 sparse vs closed form.
            f4x = poly_eval(f4, x, p)
            phi3_sparse = (x * psi3x % p * psi3x - 8 * fx % p * f4x) % p
            phi3_closed_val = poly_eval(phi3_closed, x, p)
            if phi3_sparse == phi3_closed_val:
                phi3_closed_ok += 1
                out["phi3_closed_agreement_ok"] += 1
            else:
                violations += 1
            denom = psi3x * psi3x % p
            if denom == 0:
                violations += 1
                continue
            x_formula = phi3_sparse * pow(denom, -1, p) % p
            if x3 == x_formula:
                x3_ok += 1
                out["x3_formula_matches"] += 1
            else:
                violations += 1

        out["random_trials_total"] += trials
        out.update({
            f"p{idx}": p,
            f"p{idx}_prime_mod3_ok": p_ok,
            f"p{idx}_nonsingular_ok": nonsing,
            f"p{idx}_psi5_roots": len(roots),
            f"p{idx}_psi5_pts_tested": pts_tested,
            f"p{idx}_psi5_order5_ok": pts_ok,
            f"p{idx}_random_trials": trials,
            f"p{idx}_x3_formula_matches": x3_ok,
            f"p{idx}_phi3_closed_ok": phi3_closed_ok,
        })
        print(
            f"| {p} | {len(roots)} | {pts_ok}/{pts_tested} | "
            f"{x3_ok}/{trials} | {phi3_closed_ok}/{trials} |",
            file=sys.stderr,
        )

    expected_random = len(PRIMES) * RANDOM_TRIALS
    supported = (
        violations == 0
        and out["random_trials_total"] == expected_random
        and out["x3_formula_matches"] == expected_random
        and out["phi3_closed_agreement_ok"] == expected_random
        and out["psi5_roots_total"] == 120
        and out["psi5_closed_agreement_ok"] == out["psi5_roots_total"]
        and out["psi5_point_roots_tested"] == 240
        and out["psi5_order5_exact_ok"] == out["psi5_point_roots_tested"]
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8893 verification in {elapsed:.3f}s; "
        f"psi5 roots {out['psi5_roots_total']}, pts ord5 "
        f"{out['psi5_order5_exact_ok']}/{out['psi5_point_roots_tested']}, "
        f"x3 formula {out['x3_formula_matches']}/{out['random_trials_total']}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
