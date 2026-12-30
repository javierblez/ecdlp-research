#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for ECDLP.R1008.H1 (T-10433).

Checks the arithmetic content of the Lean 4 theorem `ECDLP.R1008.H1`:
  1. 4 p = t^2 + 3 c^2 and r = p + 1 - t  =>  4 r = (t - 2)^2 + 3 c^2.
  2. The CM norm identity forces r mod 3 in {0, 1}; with 3 not dividing r
     (and r odd) it forces r = 1 mod 6.
  3. (2 lambda + 1)^2 + 3 = 4 (lambda^2 + lambda + 1) identically.
  4. r | lambda^2 + lambda + 1  =>  r | (2 lambda + 1)^2 + 3, so -3 is a
     square modulo r with explicit witness x = 2 lambda + 1.
  5. Sanity check that oddness plus 3 not dividing r alone is insufficient
     (counterexample r = 5).
Only Python's standard library is used; all loops are deterministic.
"""

import json


def is_prime(n: int) -> bool:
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


def main() -> None:
    # 1. Shifted norm identity over a deterministic (t, c) grid where p is integral.
    norm_cases = 0
    norm_viol = 0
    for t in range(-400, 401):
        for c in range(0, 401):
            num = t * t + 3 * c * c
            if num % 4 != 0:
                continue
            p = num // 4
            if p <= 3:
                continue
            r = p + 1 - t
            norm_cases += 1
            if 4 * r != (t - 2) ** 2 + 3 * c * c:
                norm_viol += 1

    # 2. Trace census: legal traces t from 4p = t^2 + 3c^2 with p prime.
    #    Check r mod 3 in {0,1}, and 6 | (r-1) whenever r odd and 3 does not divide r.
    trace_cases = 0
    mod3_viol = 0
    mod6_cases = 0
    mod6_viol = 0
    for t in range(-250, 251):
        for c in range(0, 251):
            num = t * t + 3 * c * c
            if num % 4 != 0:
                continue
            p = num // 4
            if p <= 3 or not is_prime(p):
                continue
            r = p + 1 - t
            if r <= 3:
                continue
            trace_cases += 1
            if r % 3 not in (0, 1):
                mod3_viol += 1
            if r % 2 == 1 and r % 3 != 0:
                mod6_cases += 1
                if (r - 1) % 6 != 0:
                    mod6_viol += 1

    # 5. Bare implication "r odd and 3 does not divide r => 6 | (r-1)" is false.
    r5 = 5
    bare_counterexample = int(r5 % 2 == 1 and r5 % 3 != 0 and (r5 - 1) % 6 != 0)

    # 3. Lambda polynomial identity over an integer grid.
    lam_cases = 0
    lam_viol = 0
    for lam in range(-2000, 2001):
        lam_cases += 1
        if (2 * lam + 1) ** 2 + 3 != 4 * (lam * lam + lam + 1):
            lam_viol += 1

    # 4. Divisibility/QR forcing: enumerate all (r, lambda) with
    #    r | lambda^2 + lambda + 1 for 2 <= r <= 300.
    qr_pairs = 0
    qr_viol = 0
    for r in range(2, 301):
        for lam in range(r):
            if (lam * lam + lam + 1) % r != 0:
                continue
            qr_pairs += 1
            x = (2 * lam + 1) % r
            if ((2 * lam + 1) ** 2 + 3) % r != 0:
                qr_viol += 1
            if (x * x + 3) % r != 0:
                qr_viol += 1

    ok = (
        norm_viol == 0
        and mod3_viol == 0
        and mod6_viol == 0
        and bare_counterexample == 1
        and lam_viol == 0
        and qr_viol == 0
        and trace_cases > 0
        and mod6_cases > 0
        and qr_pairs > 0
    )

    result = {
        "ok": ok,
        "norm_identity_cases": norm_cases,
        "norm_identity_violations": norm_viol,
        "trace_census_cases": trace_cases,
        "mod3_violations": mod3_viol,
        "mod6_cases": mod6_cases,
        "mod6_violations": mod6_viol,
        "bare_implication_counterexample_r5": bare_counterexample,
        "lambda_identity_cases": lam_cases,
        "lambda_identity_violations": lam_viol,
        "qr_forcing_pairs": qr_pairs,
        "qr_forcing_violations": qr_viol,
        "lean_theorem_count": 10,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
