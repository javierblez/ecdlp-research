#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9027:
Shallue-van de Woestijne (SVW, RFC 9380 Section 6.6.1) hash-to-curve encoding
onto E_7: y^2 = x^3 + 7 across the literal first 5 primes p == 7 (mod 12) >= 1009
(1039, 1051, 1063, 1087, 1123), using sqrt(-3) = 2*beta + 1 and
y = (x^3 + 7)^((p + 1) / 4) mod p with sgn0(u) sign selection.
"""

import json
import math
import sys
import time

B_CURVE = 7
START_P = 1009
N_PRIMES = 5
BRANCH_TOL = 0.06
MIN_COVERAGE = 0.30


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def legendre(a: int, p: int) -> int:
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def sqrt_mod_3mod4(a: int, p: int) -> int:
    return pow(a % p, (p + 1) // 4, p)


def smallest_cube_root_unity(p: int) -> int:
    assert p % 3 == 1
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1:
            b2 = (b * b) % p
            assert (b * b + b + 1) % p == 0
            return min(b, b2)
    raise RuntimeError("No cube root of unity")


def main() -> None:
    t0 = time.perf_counter()
    violations = 0

    # Find literal first 5 primes p == 7 (mod 12), p >= 1009
    primes = []
    cand = START_P
    while len(primes) < N_PRIMES:
        if cand % 12 == 7 and is_prime(cand):
            primes.append(cand)
        cand += 1
    assert primes == [1039, 1051, 1063, 1087, 1123]

    out = {
        "task_id": "T-9027",
        "curve": "y^2 = x^3 + 7",
        "n_primes": N_PRIMES,
        "branch_tol": BRANCH_TOL,
        "min_coverage": MIN_COVERAGE,
    }

    total_inputs = 0
    total_on_curve = 0
    total_b1 = 0
    total_b2 = 0
    total_b3 = 0
    all_on_curve_ok = True
    all_branch_ok = True
    all_cov_sgn0_ok = True
    all_cov_chi_ok = True
    max_branch_dev_overall = 0.0
    min_cov_sgn0_overall = 1.0

    for p in primes:
        beta = smallest_cube_root_unity(p)
        sqrt_m3 = (2 * beta + 1) % p
        if (sqrt_m3 * sqrt_m3) % p != (-3) % p:
            violations += 1

        # Exact #E_7(F_p) via Legendre sum
        n_E = p + 1 + sum(legendre((x * x * x + B_CURVE) % p, p) for x in range(p))

        # Smallest positive Z with g(Z) = Z^3 + 7 a non-zero square in F_p
        Z = None
        for z_cand in range(1, p):
            gz = (pow(z_cand, 3, p) + B_CURVE) % p
            if gz != 0 and legendre(gz, p) == 1:
                Z = z_cand
                break
        assert Z is not None

        c1 = (pow(Z, 3, p) + B_CURVE) % p
        c2 = (-Z * pow(2, -1, p)) % p
        c3 = (Z * sqrt_m3 * sqrt_mod_3mod4(c1, p)) % p
        if (c3 * c3) % p != (-c1 * 3 * Z * Z) % p:
            violations += 1
        c4 = (-4 * c1 * pow(3 * Z * Z, -1, p)) % p

        cnt = [0, 0, 0]
        on_curve = 0
        prod_sq_ok = 0
        non_exc = 0
        img_sgn0 = set()
        img_chi = set()
        img_raw = set()
        img_x = set()

        for u in range(p):
            total_inputs += 1
            tv1 = (u * u * c1) % p
            tv2 = (1 + tv1) % p
            tv1 = (1 - tv1) % p
            denom = (tv1 * tv2) % p
            tv3 = 0 if denom == 0 else pow(denom, -1, p)
            tv4 = (u * tv1 * tv3 * c3) % p
            x1 = (c2 - tv4) % p
            x2 = (c2 + tv4) % p
            x3 = (Z + c4 * pow((tv2 * tv2 * tv3) % p, 2, p)) % p

            g1 = (pow(x1, 3, p) + B_CURVE) % p
            g2 = (pow(x2, 3, p) + B_CURVE) % p
            g3 = (pow(x3, 3, p) + B_CURVE) % p

            if denom != 0:
                non_exc += 1
                if legendre((g1 * g2 * g3) % p, p) >= 0:
                    prod_sq_ok += 1
                else:
                    violations += 1

            if legendre(g1, p) >= 0:
                x, gx, br = x1, g1, 0
            elif legendre(g2, p) >= 0:
                x, gx, br = x2, g2, 1
            elif legendre(g3, p) >= 0:
                x, gx, br = x3, g3, 2
            else:
                violations += 1
                continue

            cnt[br] += 1
            y_raw = sqrt_mod_3mod4(gx, p)
            # Standard RFC 9380 sgn0(u) parity sign selection
            y_sgn0 = y_raw if (y_raw & 1) == (u & 1) else (-y_raw) % p
            # Fouque-Tibouchi Legendre chi(u) sign selection
            y_chi = y_raw if legendre(u, p) >= 0 else (-y_raw) % p

            if (y_sgn0 * y_sgn0 - (x * x * x + B_CURVE)) % p == 0:
                on_curve += 1
                total_on_curve += 1
            else:
                violations += 1

            img_sgn0.add((x, y_sgn0))
            img_chi.add((x, y_chi))
            img_raw.add((x, y_raw))
            img_x.add(x)

        total_b1 += cnt[0]
        total_b2 += cnt[1]
        total_b3 += cnt[2]

        f1 = cnt[0] / p
        f2 = cnt[1] / p
        f3 = cnt[2] / p
        max_dev = max(abs(f1 - 0.50), abs(f2 - 0.25), abs(f3 - 0.25))
        if max_dev > max_branch_dev_overall:
            max_branch_dev_overall = max_dev

        cov_sgn0 = len(img_sgn0) / n_E
        cov_chi = len(img_chi) / n_E
        cov_raw = len(img_raw) / n_E
        if cov_sgn0 < min_cov_sgn0_overall:
            min_cov_sgn0_overall = cov_sgn0

        p_on_ok = (on_curve == p)
        p_br_ok = (max_dev <= BRANCH_TOL)
        p_cov_ok = (cov_sgn0 >= MIN_COVERAGE)
        p_chi_ok = (cov_chi >= MIN_COVERAGE)

        all_on_curve_ok = all_on_curve_ok and p_on_ok
        all_branch_ok = all_branch_ok and p_br_ok
        all_cov_sgn0_ok = all_cov_sgn0_ok and p_cov_ok
        all_cov_chi_ok = all_cov_chi_ok and p_chi_ok

        tag = f"p{p}"
        out[f"{tag}_Z"] = Z
        out[f"{tag}_beta"] = beta
        out[f"{tag}_order"] = n_E
        out[f"{tag}_on_curve"] = on_curve
        out[f"{tag}_prod_sq_ok"] = (prod_sq_ok == non_exc)
        out[f"{tag}_f1"] = round(f1, 6)
        out[f"{tag}_f2"] = round(f2, 6)
        out[f"{tag}_f3"] = round(f3, 6)
        out[f"{tag}_max_branch_dev"] = round(max_dev, 6)
        out[f"{tag}_img_sgn0"] = len(img_sgn0)
        out[f"{tag}_cov_sgn0"] = round(cov_sgn0, 6)
        out[f"{tag}_cov_chi"] = round(cov_chi, 6)
        out[f"{tag}_cov_raw_unsigned"] = round(cov_raw, 6)
        out[f"{tag}_distinct_x"] = len(img_x)

    out["total_inputs"] = total_inputs
    out["total_on_curve"] = total_on_curve
    out["agg_f1"] = round(total_b1 / total_inputs, 6)
    out["agg_f2"] = round(total_b2 / total_inputs, 6)
    out["agg_f3"] = round(total_b3 / total_inputs, 6)
    out["max_branch_dev_overall"] = round(max_branch_dev_overall, 6)
    out["min_cov_sgn0_overall"] = round(min_cov_sgn0_overall, 6)
    out["all_on_curve_ok"] = all_on_curve_ok
    out["all_branch_within_tol_ok"] = all_branch_ok
    out["all_cov_sgn0_ge_30pct_ok"] = all_cov_sgn0_ok
    out["all_cov_chi_ge_30pct_ok"] = all_cov_chi_ok
    out["violations"] = violations
    out["hypothesis_verdict"] = (
        "verified"
        if (violations == 0 and all_on_curve_ok and all_branch_ok and all_cov_sgn0_ok)
        else "falsified"
    )
    out["ok"] = (
        violations == 0
        and all_on_curve_ok
        and all_branch_ok
        and all_cov_sgn0_ok
        and all_cov_chi_ok
    )

    elapsed_s = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9027 elapsed: {elapsed_s:.6f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
