#!/usr/bin/env python3
"""
T-7392 verifier: Legendre family E_lambda : y^2 = x(x-1)(x-lambda), Deuring-Hasse
invariant H_p(lambda) = sum_{k=0}^m binom(m,k)^2 lambda^k, m = (p-1)/2.

Pure Python stdlib only; deterministic; no timing fields in results.json; the
last stdout line is a JSON object.

Checks:
 (1) Full polynomial Picard-Fuchs ODE in F_p[lambda]
       4*lambda*(1-lambda)*H'' + 4*(1-2*lambda)*H' - H == 0
     on all 25 odd primes p >= 5, p in [5,103].
 (2) Exact integer identity ECDLP.R323.H1 on every 0 <= k < m across 25 primes:
       4(k+1)^2 b1^2 - (2k+1)^2 b0^2 = p(p-4k-2) b0^2
     for (k+1)b1 = (m-k)b0 (canonical b0=k+1, b1=m-k), plus the exact integer
     coefficient recurrence 4(k+1)^2 c_{k+1} - (2k+1)^2 c_k = p(p-4k-2)c_k
     with c_k = binom(m,k)^2.
 (3) Frobenius trace congruence t(E_lambda) == (-1)^m H_p(lambda) (mod p)
     for ALL lambda in F_p \\ {0,1} on the first 15 odd primes p >= 5
     (5,7,...,59; note the literal range [5,53] contains 14 such primes).
"""
import hashlib
import json
import math
import os
import sys
import time

PRIMES_25 = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
             59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]
PRIMES_15 = PRIMES_25[:15]

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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

def poly_trim(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a if a else [0]

def poly_add(a, b, p):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
    return poly_trim(out, p)

def poly_scale(a, c, p):
    return poly_trim([(c * x) % p for x in a], p)

def poly_mul_linear(a, c0, c1, p):
    """Multiply polynomial a by (c0 + c1*lambda) mod p."""
    out = [0] * (len(a) + 1)
    for i, x in enumerate(a):
        out[i] = (out[i] + c0 * x) % p
        out[i + 1] = (out[i + 1] + c1 * x) % p
    return poly_trim(out, p)

def poly_eval(a, x, p):
    r = 0
    for c in reversed(a):
        r = (r * x + c) % p
    return r

def binom_coeffs(p):
    m = (p - 1) // 2
    return m, [(math.comb(m, k) ** 2) % p for k in range(m + 1)]

def pf_residual(p):
    """Return (residual_coeffs, deg_info) of 4*lam*(1-lam)*H'' + 4*(1-2lam)*H' - H mod p."""
    m, H = binom_coeffs(p)
    d1 = [(i * H[i]) % p for i in range(1, len(H))]          # H'
    d2 = [(i * d1[i]) % p for i in range(1, len(d1))] if len(d1) > 1 else [0]  # H''
    d1 = poly_trim(d1, p)
    d2 = poly_trim(d2, p)
    # 4*(lambda - lambda^2)*H'' = 4*lambda*H'' - 4*lambda^2*H''
    t1 = poly_add(poly_scale([0] + d2, 4, p), poly_scale([0, 0] + d2, -4, p), p)
    # 4*(1 - 2*lambda)*H'
    t2 = poly_mul_linear(poly_scale(d1, 4, p), 1, -2, p)
    res = poly_add(poly_add(t1, t2, p), poly_scale(H, -1, p), p)
    return res

def trace_legendre(p, lam):
    """t(E_lambda) = p + 1 - #E_lambda(F_p) via Legendre symbols; E: y^2=x(x-1)(x-lam)."""
    s = 0
    leg = (p - 1) // 2
    for x in range(p):
        rhs = (x * (x - 1) % p) * ((x - lam) % p) % p
        if rhs != 0:
            s += 1 if pow(rhs, leg, p) == 1 else -1
    return (-s) % p

def main():
    t0 = time.time()
    assert PRIMES_25 == [q for q in range(5, 104, 2) if is_prime(q)]
    assert len(PRIMES_25) == 25 and len(PRIMES_15) == 15
    rows_ode = []
    exact_h1_checks = exact_h1_ok = 0
    coeff_checks = coeff_ok = 0
    ode_ok = 0
    for p in PRIMES_25:
        m, H = binom_coeffs(p)
        res = pf_residual(p)
        zero = all(c % p == 0 for c in res)
        assert zero, (p, res)
        ode_ok += 1
        rows_ode.append({"p": p, "m": m, "degree_H": m, "H_size": len(H),
                         "ode_identity_zero_in_Fp_lambda": zero,
                         "residual_terms": len(res)})
        # (2a) exact integer H1 with canonical witness b0 = k+1, b1 = m-k
        for k in range(m):
            b0, b1 = k + 1, m - k
            lhs = 4 * (k + 1) ** 2 * b1 ** 2 - (2 * k + 1) ** 2 * b0 ** 2
            rhs = p * (p - 4 * k - 2) * b0 ** 2
            exact_h1_checks += 1
            if lhs == rhs:
                exact_h1_ok += 1
            assert lhs == rhs, (p, k)
            # (2b) exact integer coefficient recurrence for c_k = binom(m,k)^2
            ck = math.comb(m, k) ** 2
            ck1 = math.comb(m, k + 1) ** 2
            lhs2 = 4 * (k + 1) ** 2 * ck1 - (2 * k + 1) ** 2 * ck
            rhs2 = p * (p - 4 * k - 2) * ck
            coeff_checks += 1
            if lhs2 == rhs2:
                coeff_ok += 1
            assert lhs2 == rhs2, (p, k)

    rows_trace = []
    lam_checked = lam_matched = 0
    trace_primes_ok = 0
    for p in PRIMES_15:
        m, H = binom_coeffs(p)
        sign = 1 if m % 2 == 0 else -1
        total = matched = 0
        for lam in range(2, p):           # F_p \ {0, 1}
            Hval = poly_eval(H, lam, p)
            rhs_val = (sign * Hval) % p
            t = trace_legendre(p, lam)
            total += 1
            if t == rhs_val:
                matched += 1
            lam_checked += 1
            if t == rhs_val:
                lam_matched += 1
        assert matched == total, (p, matched, total)
        trace_primes_ok += 1 if matched == total else 0
        rows_trace.append({"p": p, "m": m, "lambda_total": total, "lambda_matched": matched,
                           "mismatches": total - matched, "congruence_ok": matched == total})

    elapsed = round(time.time() - t0, 3)
    all_ok = (ode_ok == 25 and exact_h1_ok == exact_h1_checks and coeff_ok == coeff_checks
              and trace_primes_ok == 15 and lam_matched == lam_checked)
    out = {
        "task": "T-7392",
        "legendre_curve": "E_lambda: y^2 = x(x-1)(x-lambda) = x^3 - (1+lambda)x^2 + lambda x",
        "H_p": "sum_{k=0}^m binom(m,k)^2 lambda^k, m=(p-1)/2",
        "ode": "4*lambda*(1-lambda)*H'' + 4*(1-2*lambda)*H' - H == 0 in F_p[lambda]",
        "ode_rows": rows_ode,
        "exact_h1_checks": exact_h1_checks, "exact_h1_ok": exact_h1_ok,
        "coeff_recurrence_checks": coeff_checks, "coeff_recurrence_ok": coeff_ok,
        "trace_rows": rows_trace,
        "trace_lambda_checked": lam_checked, "trace_lambda_matched": lam_matched,
        "trace_mismatches": lam_checked - lam_matched,
        "summary": {
            "ode_primes_ok": ode_ok, "ode_primes_total": 25,
            "exact_h1_checks": exact_h1_checks, "exact_h1_ok": exact_h1_ok,
            "coeff_recurrence_checks": coeff_checks, "coeff_recurrence_ok": coeff_ok,
            "trace_primes_ok": trace_primes_ok, "trace_primes_total": 15,
            "trace_lambda_checked": lam_checked, "trace_lambda_matched": lam_matched,
            "trace_mismatches": lam_checked - lam_matched,
            "all_ok": all_ok, "stdlib_only": True,
        },
    }
    outpath = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    raw = json.dumps(out, indent=1).encode("utf-8")
    with open(outpath, "wb") as f:
        f.write(raw)
    final = dict(out["summary"])
    final["results_json_sha256"] = hashlib.sha256(raw).hexdigest()
    print("Picard-Fuchs ODE in F_p[lambda]: %d/25 primes (p in [5,103])" % ode_ok)
    print("exact integer H1 identity on 0<=k<m: %d/%d checks across 25 primes (all exact)" % (exact_h1_ok, exact_h1_checks))
    print("exact coefficient recurrence for c_k=binom(m,k)^2: %d/%d checks (all exact)" % (coeff_ok, coeff_checks))
    print("Frobenius trace congruence t(E_lambda) == (-1)^m H_p(lambda) mod p: %d/%d lambda across the first 15 odd primes p>=5 (p in [5,59])" % (lam_matched, lam_checked))
    print("all_ok=%s elapsed=%.3fs" % (all_ok, elapsed))
    print(json.dumps(final, sort_keys=True), flush=True)
    assert all_ok and elapsed < 60.0
    return 0

if __name__ == "__main__":
    sys.exit(main())
