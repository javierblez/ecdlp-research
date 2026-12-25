#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9058:
Elligator 2 image density and exact fiber structure on Montgomery curves
E_A : y^2 = x^3 + A*x^2 + x over 10 primes p = 5 (mod 8) in [1009, 5000].

For each selected prime p (first 10 primes p=5 mod8 >=1009) with
A = smallest positive integer such that A^2-4 is a non-square mod p:
  - sweeps every r in F_p through the Elligator 2 map
        v = -A/(1 + 2*r^2),
        x = v if legendre(v^3+A*v^2+v) = 1 else -v-A;
  - verifies 100% on-curve output;
  - records complete x-fibers of the map r -> x(r), checks the exact
    collision with -r, and tests the literal "exact 2-to-1 fiber
    {r,-r}" claim (which is compared against the actual fiber set);
  - computes #E_A(F_p) by direct Legendre counting and the coverage
    fraction = (number of affine points whose x is in the image) /
    (#E_A(F_p)-1), and compares against [0.47, 0.53].

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

P_MIN = 1009
P_MAX = 5000
NUM_CURVES = 10
COV_LOW = 0.47
COV_HIGH = 0.53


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


def legendre_table(p):
    exp = (p - 1) // 2
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if pow(x, exp, p) == 1 else -1
    return leg


def find_curves():
    primes = [p for p in range(P_MIN, P_MAX + 1)
              if p % 8 == 5 and is_prime(p)]
    curves = []
    for p in primes:
        leg = legendre_table(p)
        for A in range(1, p):
            if leg[(A * A - 4) % p] == -1:
                curves.append((p, A, leg))
                break
        if len(curves) == NUM_CURVES:
            break
    return curves


def elligator2(r, p, A, leg):
    den = (1 + 2 * r * r) % p
    if den == 0:
        return None
    v = (-A) * pow(den, -1, p) % p
    w = (v * v % p * v + A * v * v + v) % p
    e = leg[w]
    if e == 1:
        return v
    else:
        return (-v - A) % p


def curve_rhs(x, p, A):
    return (x * x % p * x + A * x * x + x) % p


def main():
    t0 = time.perf_counter()
    violations = 0
    curves = find_curves()
    if len(curves) != NUM_CURVES:
        violations += 1

    out = {
        "task": "T-9058",
        "curves_total": len(curves),
        "coverage_low": COV_LOW,
        "coverage_high": COV_HIGH,
        "all_on_curve_ok": True,
        "all_minus_r_collisions_ok": True,
        "all_actual_fiber4_ok": True,
        "all_denominators_nonzero_ok": True,
        "all_curves_exact_2to1_claim_ok": True,
        "all_curves_coverage_band_ok": True,
        "total_inputs_tested": 0,
        "total_valid_on_curve": 0,
        "total_nonzero_minus_r_checks": 0,
        "total_nonzero_minus_r_ok": 0,
        "curves_exact_2to1_ok_count": 0,
        "curves_coverage_in_band_count": 0,
        "total_image_x": 0,
        "total_covered_affine_points": 0,
        "total_affine_points": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| # | p | A | #E_A | affine | image x | fiber sizes | "
        "on-curve | minus-r | exact2to1 | covered frac | in band |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---|---|---|---|---:|---|",
        file=sys.stderr,
    )

    for idx, (p, A, leg) in enumerate(curves):
        # Exact point count by Legendre summation.
        order = p + 1 + sum(leg[curve_rhs(x, p, A)] for x in range(p))
        affine_total = order - 1

        # Sweep all r and build exact fibers.
        x_to_rs = {}
        valid_inputs = 0
        denom_ok = True
        for r in range(p):
            den = (1 + 2 * r * r) % p
            if den == 0:
                denom_ok = False
                continue
            x = elligator2(r, p, A, leg)
            if x is None:
                continue
            rhs = curve_rhs(x, p, A)
            if leg[rhs] in (0, 1):
                valid_inputs += 1
            else:
                violations += 1
            x_to_rs.setdefault(x, []).append(r)
        on_curve_ok = (valid_inputs == p)
        if not on_curve_ok:
            out["all_on_curve_ok"] = False
            violations += 1
        if not denom_ok:
            out["all_denominators_nonzero_ok"] = False
            violations += 1

        # Verify every nonzero r collides with -r, and determine actual fibers.
        minus_r_ok_count = 0
        nonzero_total = p - 1
        actual_fiber4_ok = True
        exact_2to1_ok = True
        for r in range(1, p):
            xr = elligator2(r, p, A, leg)
            xneg = elligator2(p - r, p, A, leg)
            if xr == xneg:
                minus_r_ok_count += 1
            else:
                violations += 1
            s = pow((2 * r) % p, -1, p)
            expected_fiber4 = {r, p - r, s, (p - s) % p}
            if set(x_to_rs.get(xr, [])) != expected_fiber4:
                actual_fiber4_ok = False
            if len(x_to_rs.get(xr, [])) != 2 or set(x_to_rs.get(xr, [])) != {r, p - r}:
                exact_2to1_ok = False
        minus_all_ok = (minus_r_ok_count == nonzero_total)
        if not minus_all_ok:
            out["all_minus_r_collisions_ok"] = False
            violations += 1
        if not actual_fiber4_ok:
            out["all_actual_fiber4_ok"] = False
            violations += 1
        if exact_2to1_ok:
            out["curves_exact_2to1_ok_count"] += 1
        else:
            out["all_curves_exact_2to1_claim_ok"] = False
        fiber_hist = {}
        for rs in x_to_rs.values():
            fiber_hist[len(rs)] = fiber_hist.get(len(rs), 0) + 1
        fiber_sizes_str = ",".join(
            f"{k}:{v}" for k, v in sorted(fiber_hist.items()))

        # Coverage: count affine points whose x is in the Elligator image.
        covered_aff = 0
        for x in x_to_rs:
            rhs = curve_rhs(x, p, A)
            n_y = 1 if rhs == 0 else 2
            covered_aff += n_y
        coverage = covered_aff / affine_total if affine_total else 0.0
        in_band = (COV_LOW <= coverage <= COV_HIGH)
        if in_band:
            out["curves_coverage_in_band_count"] += 1
        else:
            out["all_curves_coverage_band_ok"] = False

        out["total_inputs_tested"] += p
        out["total_valid_on_curve"] += valid_inputs
        out["total_nonzero_minus_r_checks"] += nonzero_total
        out["total_nonzero_minus_r_ok"] += minus_r_ok_count
        out["total_image_x"] += len(x_to_rs)
        out["total_covered_affine_points"] += covered_aff
        out["total_affine_points"] += affine_total
        out.update({
            f"p{idx}": p,
            f"A{idx}": A,
            f"order{idx}": order,
            f"affine{idx}": affine_total,
            f"image_x{idx}": len(x_to_rs),
            f"fiber_hist{idx}": fiber_sizes_str,
            f"on_curve{idx}": on_curve_ok,
            f"minus_r_ok{idx}": minus_all_ok,
            f"actual_fiber4_ok{idx}": actual_fiber4_ok,
            f"exact_2to1_claim_ok{idx}": exact_2to1_ok,
            f"covered{idx}": covered_aff,
            f"coverage{idx}": round(coverage, 6),
            f"coverage_in_band{idx}": in_band,
            f"ok{idx}": denom_ok and on_curve_ok and minus_all_ok
            and actual_fiber4_ok,
        })
        print(
            f"| {idx} | {p} | {A} | {order} | {affine_total} | "
            f"{len(x_to_rs)} | {fiber_sizes_str} | {on_curve_ok} | "
            f"{minus_all_ok} | {exact_2to1_ok} | {coverage:.6f} | "
            f"{in_band} |", file=sys.stderr)

    aggregate_coverage = (
        out["total_covered_affine_points"] / out["total_affine_points"]
        if out["total_affine_points"] else 0.0)
    out["aggregate_coverage"] = round(aggregate_coverage, 6)
    out["aggregate_coverage_in_band_ok"] = (
        COV_LOW <= aggregate_coverage <= COV_HIGH)

    all_curves_ok = all(out[f"ok{i}"] for i in range(NUM_CURVES))
    hypothesis_ok = (
        violations == 0 and all_curves_ok
        and out["all_on_curve_ok"]
        and out["all_minus_r_collisions_ok"]
        and out["all_actual_fiber4_ok"]
        and out["all_curves_exact_2to1_claim_ok"]
        and out["all_curves_coverage_band_ok"]
        and out["all_denominators_nonzero_ok"]
    )
    computation_ok = (
        violations == 0 and len(curves) == NUM_CURVES
        and out["all_on_curve_ok"] and out["all_minus_r_collisions_ok"]
        and out["all_actual_fiber4_ok"] and out["all_denominators_nonzero_ok"]
    )
    out.update({
        "all_curves_ok": all_curves_ok,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
        "violations": violations,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9058 verification in {elapsed:.3f}s; "
        f"curves={len(curves)}, inputs={out['total_inputs_tested']}, "
        f"on_curve={out['total_valid_on_curve']}/"
        f"{out['total_inputs_tested']}, minus_r="
        f"{out['total_nonzero_minus_r_ok']}/"
        f"{out['total_nonzero_minus_r_checks']}, "
        f"exact_2to1_curves={out['curves_exact_2to1_ok_count']}/"
        f"{NUM_CURVES}, coverage_band_curves="
        f"{out['curves_coverage_in_band_count']}/{NUM_CURVES}, "
        f"aggregate_coverage={aggregate_coverage:.6f}, "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
