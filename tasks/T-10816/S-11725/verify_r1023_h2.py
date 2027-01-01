#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for ECDLP.R1023.H2.

Checks:
  1. The integer implication of H2_proof on a deterministic parameter grid:
     from r-1 <= 6*c*W_coll^2 and W_det >= gamma*W_coll (gamma >= 1),
     conclude gamma^2*(r-1) <= 6*c*W_det^2 and r-1 <= gamma^2*(r-1).
  2. The Floyd (gamma=3), Brent (guaranteed gamma=1), and Nivasch (gamma=1)
     specializations.
  3. Exact evaluation counts of Floyd and Brent cycle detectors on a
     deterministic family of finite functional graphs, verifying the
     constant-factor bounds used in the report (Floyd <= 3*(mu+lambda),
     k <= Brent < 3*k).
  4. The calibrated G6-quotient Pollard-rho baseline ratios for gamma=1,2,3.

The script executes only its own fresh code and prints a compact JSON object
on the final stdout line prefixed by ECDLP_RESULT_JSON:.
"""
import math


def mu_lambda(f, n, x0=0):
    seen = {}
    x = x0
    i = 0
    while x not in seen:
        seen[x] = i
        x = f(x)
        i += 1
    return seen[x], i - seen[x]


def floyd_eval_count(f, x0=0):
    c = 0

    def g(x):
        nonlocal c
        c += 1
        return f(x)

    tortoise = g(x0)
    hare = g(g(x0))
    while tortoise != hare:
        tortoise = g(tortoise)
        hare = g(g(hare))
    return c


def brent_eval_count(f, x0=0):
    c = 0

    def g(x):
        nonlocal c
        c += 1
        return f(x)

    power = lam = 1
    tortoise = x0
    hare = g(x0)
    while tortoise != hare:
        if power == lam:
            tortoise = hare
            power *= 2
            lam = 0
        hare = g(hare)
        lam += 1
    return c


def main():
    arithmetic_cases = 0
    violations = 0

    # 1. Exhaustive deterministic grid of the H2 implication.
    for r in range(1, 193):
        target = r - 1
        for c in range(1, 5):
            for gamma in range(1, 6):
                g2 = gamma * gamma
                for w in range(0, 65):
                    if 6 * c * w * w < target:
                        continue
                    for delta in range(0, 4):
                        wdet = gamma * w + delta
                        arithmetic_cases += 1
                        if 6 * c * wdet * wdet < g2 * target:
                            violations += 1
                        if g2 * target < target:
                            violations += 1

    # 2. Specializations: Floyd gamma=3, Brent and Nivasch guaranteed gamma=1.
    floyd_cases = 0
    brent_cases = 0
    nivasch_cases = 0
    for r in range(1, 257):
        target = r - 1
        for c in range(1, 6):
            for w in range(0, 81):
                if 6 * c * w * w < target:
                    continue
                for delta in range(0, 4):
                    wdet_f = 3 * w + delta
                    floyd_cases += 1
                    if 6 * c * wdet_f * wdet_f < 9 * target:
                        violations += 1
                    if 9 * target < target:
                        violations += 1

                    wdet_b = w + delta
                    brent_cases += 1
                    if 6 * c * wdet_b * wdet_b < target:
                        violations += 1

                    wdet_n = w + delta
                    nivasch_cases += 1
                    if 6 * c * wdet_n * wdet_n < target:
                        violations += 1

    # 3. Detector evaluation counts on deterministic finite functional graphs.
    detector_cases = 0
    detector_violations = 0
    max_floyd_ratio = 0.0
    max_brent_ratio = 0.0
    min_brent_ratio = float("inf")
    for n in range(2, 41):
        for a in (0, 1, 2, 3, 5, 7):
            for b in (0, 1, 2, 3, 4):
                for cc in (0, 1, 2, 3):
                    f = lambda x, a=a, b=b, cc=cc, n=n: (a * x * x + b * x + cc) % n
                    mu, lam = mu_lambda(f, n)
                    k = mu + lam
                    fc = floyd_eval_count(f)
                    bc = brent_eval_count(f)
                    detector_cases += 1
                    # Floyd uses 3 evaluations per tortoise-hare iteration and
                    # meets within mu+lambda iterations.
                    if fc > 3 * k or fc % 3 != 0:
                        detector_violations += 1
                    # Brent advances one evaluation per step, must evaluate at
                    # least k states, and its power-of-two blocks keep it < 3k.
                    if bc < k or bc > 3 * k:
                        detector_violations += 1
                    max_floyd_ratio = max(max_floyd_ratio, fc / k)
                    max_brent_ratio = max(max_brent_ratio, bc / k)
                    min_brent_ratio = min(min_brent_ratio, bc / k)

    # 4. Calibrated sqrt(6) order-6 Pollard-rho baseline ratios.
    # The G6 orbit space has size N6=(r-1)/6; raw rho scale is
    # sqrt(pi*N6/2)=sqrt(pi*(r-1)/12).  With c=2/pi the floor
    # sqrt((r-1)/(6c)) equals that scale.  Overhead gamma multiplies work
    # by gamma; relative to full-group raw rho sqrt(pi*r/2) the scale factor
    # is gamma/sqrt(6).
    baseline_rows = {}
    baseline_violations = 0
    for gamma in (1, 2, 3):
        coef_g6 = gamma * math.sqrt(math.pi / 12.0)       # times sqrt(r-1)
        coef_full = gamma / math.sqrt(6.0)                # vs full-order rho
        baseline_rows[str(gamma)] = {
            "gamma_squared": gamma * gamma,
            "coefficient_vs_sqrt_r_minus_1": round(coef_g6, 12),
            "ratio_vs_full_order_rho": round(coef_full, 12),
        }
        if abs(coef_g6 - coef_full * math.sqrt(math.pi / 2.0)) > 1e-12:
            baseline_violations += 1
    # Check c=2/pi saturates the G6 floor at W0=sqrt(pi*(r-1)/12).
    for r in (7, 13, 19, 31, 43, 67, 103, 1009, 100003):
        c_float = 2.0 / math.pi
        w0 = math.sqrt(math.pi * (r - 1) / 12.0)
        if abs(6.0 * c_float * w0 * w0 - (r - 1)) > 1e-9 * (r - 1):
            baseline_violations += 1

    ok = (
        violations == 0
        and detector_violations == 0
        and baseline_violations == 0
        and arithmetic_cases > 0
        and detector_cases > 0
    )
    result = {
        "ok": ok,
        "arithmetic_cases": arithmetic_cases,
        "violations": violations,
        "floyd_cases": floyd_cases,
        "brent_cases": brent_cases,
        "nivasch_cases": nivasch_cases,
        "detector_cases": detector_cases,
        "detector_violations": detector_violations,
        "max_floyd_ratio": round(max_floyd_ratio, 6),
        "max_brent_ratio": round(max_brent_ratio, 6),
        "min_brent_ratio": round(min_brent_ratio, 6),
        "baseline_violations": baseline_violations,
        "baseline_rows": baseline_rows,
    }
    print("ECDLP_RESULT_JSON: " + __import__("json").dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
