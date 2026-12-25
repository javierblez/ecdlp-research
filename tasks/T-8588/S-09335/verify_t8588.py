#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8588 (ECDLP.R376.H1):
Legendre-to-Weierstrass reduction on y^2 = x(x-1)(x-lambda).

For p in {1009, 2029, 4099} and 10 values lambda in {2,3,5,7,11,13,17,19,23,29}:
  - certifies p prime and lambda != 0, 1 mod p;
  - verifies 4*A^3 + 27*B^2 = -531441*lambda^2*(lambda-1)^2 mod p and != 0;
  - verifies the short-Weierstrass exact j-invariant
    1728*(4*A^3)/(4*A^3+27*B^2) = 256*(lambda^2-lambda+1)^3/(lambda^2*(lambda-1)^2) mod p;
  - enumerates all affine points of E_lambda and E_{A,B} via exact Legendre
    sums and confirms |E_lambda(F_p)| = |E_{A,B}(F_p)| and 4 | |E_lambda|;
  - verifies the explicit map (U,V) = (9x-3(lambda+1), 27y) sends every affine
    point of E_lambda to E_{A,B}.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite check
only; no ECDLP complexity or security claim.
"""
import json
import time

PRIMES = (1009, 2029, 4099)
LAMBDAS = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)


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


def legendre_table(p):
    leg = [-1] * p
    leg[0] = 0
    for i in range(1, (p + 1) // 2):
        leg[(i * i) % p] = 1
    return leg


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def poly_val(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8588",
        "theorem": "ECDLP.R376.H1",
        "no_security_claim": True,
    }
    total_lambda_cases = 0
    total_order_equal_ok = 0
    total_div4_ok = 0
    total_j_ok = 0
    total_map_points_ok = 0
    total_map_points_checked = 0

    for p in PRIMES:
        p_ok = is_prime(p)
        if not p_ok:
            violations += 1
        leg = legendre_table(p)
        sqtab = sqrt_table(p)
        prime_order_equal_ok = 0
        prime_div4_ok = 0
        prime_j_ok = 0
        prime_map_ok = 0
        prime_map_checked = 0
        cases = 0

        for lam in LAMBDAS:
            total_lambda_cases += 1
            cases += 1
            if lam % p in (0, 1):
                violations += 1
                continue
            P = (lam * lam - lam + 1) % p
            A = (-27 * P) % p
            B = (-27 * (2 * lam * lam * lam - 3 * lam * lam - 3 * lam + 2)) % p
            disc = (4 * pow(A, 3, p) + 27 * B * B) % p
            disc_rhs = (-531441 * lam * lam * pow(lam - 1, 2, p)) % p
            disc_formula_ok = (disc == disc_rhs and disc != 0)
            if not disc_formula_ok:
                violations += 1

            # Exact j(lambda) from short Weierstrass vs Legendre formula.
            num = (1728 * 4 * pow(A, 3, p)) % p
            j_short = (num * pow(disc, -1, p)) % p
            p3 = pow(P, 3, p)
            den_leg = (lam * lam * pow(lam - 1, 2, p)) % p
            j_leg = (256 * p3 % p * pow(den_leg, -1, p)) % p
            j_ok = (j_short == j_leg)
            if j_ok:
                prime_j_ok += 1
                total_j_ok += 1
            else:
                violations += 1

            # E_lambda: y^2 = x(x-1)(x-lam) = x^3 -(1+lam)x^2 + lam x.
            coeff_leg = [0, lam % p, (-(1 + lam)) % p, 1]
            # E_{A,B}: y^2 = x^3 + A x + B.
            coeff_short = [B, A, 0, 1]

            # Order via Legendre sum: #E = p + 1 + sum_x legendre(f(x)).
            sum_leg = 0
            sum_short = 0
            for x in range(p):
                sum_leg += leg[poly_val(coeff_leg, x, p)]
                sum_short += leg[poly_val(coeff_short, x, p)]
            order_leg = p + 1 + sum_leg
            order_short = p + 1 + sum_short
            order_ok = (order_leg == order_short)
            if order_ok:
                prime_order_equal_ok += 1
                total_order_equal_ok += 1
            else:
                violations += 1
            div4_ok = (order_leg % 4 == 0)
            if div4_ok:
                prime_div4_ok += 1
                total_div4_ok += 1
            else:
                violations += 1

            # Explicit point map (U,V) = (9x-3(lam+1), 27y) on ALL affine points.
            map_ok = 0
            map_checked = 0
            for x in range(p):
                fval = poly_val(coeff_leg, x, p)
                if fval not in sqtab:
                    continue
                y0 = sqtab[fval]
                ys = (y0,) if y0 == 0 else (y0, p - y0)
                U = (9 * x - 3 * (lam + 1)) % p
                for y in ys:
                    map_checked += 1
                    V = (27 * y) % p
                    rhs_short = (pow(U, 3, p) + A * U + B) % p
                    if (V * V) % p == rhs_short:
                        map_ok += 1
                    else:
                        violations += 1
            prime_map_ok += map_ok
            prime_map_checked += map_checked
            total_map_points_ok += map_ok
            total_map_points_checked += map_checked

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok
        out[f"{prefix}_lambda_cases"] = cases
        out[f"{prefix}_order_equality_ok"] = prime_order_equal_ok
        out[f"{prefix}_divisible_by_4_ok"] = prime_div4_ok
        out[f"{prefix}_j_formula_ok"] = prime_j_ok
        out[f"{prefix}_map_points_ok"] = prime_map_ok
        out[f"{prefix}_map_points_checked"] = prime_map_checked

        if not (
            p_ok
            and cases == len(LAMBDAS)
            and prime_order_equal_ok == cases
            and prime_div4_ok == cases
            and prime_j_ok == cases
            and prime_map_ok == prime_map_checked
        ):
            violations += 1

    elapsed = time.perf_counter() - t0
    out["total_lambda_cases"] = total_lambda_cases
    out["total_order_equality_ok"] = total_order_equal_ok
    out["total_divisible_by_4_ok"] = total_div4_ok
    out["total_j_formula_ok"] = total_j_ok
    out["total_map_points_ok"] = total_map_points_ok
    out["total_map_points_checked"] = total_map_points_checked
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_lambda_cases == len(PRIMES) * len(LAMBDAS)
        and total_order_equal_ok == total_lambda_cases
        and total_div4_ok == total_lambda_cases
        and total_j_ok == total_lambda_cases
        and total_map_points_ok == total_map_points_checked
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"Completed T-8588 verification in {elapsed:.3f}s")
    print(
        f"cases={total_lambda_cases}, order_eq={total_order_equal_ok}, "
        f"div4={total_div4_ok}, j_ok={total_j_ok}, "
        f"map_points={total_map_points_ok}/{total_map_points_checked}, "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
