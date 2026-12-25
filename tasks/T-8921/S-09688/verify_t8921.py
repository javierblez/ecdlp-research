#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8921:
Deuring-Hasse polynomial H_p(lambda) square-freeness and F_{p^2} splitting
for all primes p in [53, 251].

For every prime p in [53,251] (m = (p-1)/2):
  H_p(lambda) = sum_{k=0}^{m} binom(m,k)^2 lambda^k mod p.
The script:
  - verifies gcd(H_p, H_p') = 1 in F_p[lambda] (square-freeness);
  - computes lambda^(p^2) mod H_p via modular polynomial exponentiation and
    verifies it equals lambda mod H_p (so H_p divides lambda^(p^2) - lambda);
  - extracts all F_p roots of H_p by exact evaluation at every x in F_p;
  - for every F_p root lambda_0, counts points on the Legendre curve
    E_{lambda_0}: y^2 = x(x-1)(x-lambda_0) by exact Legendre symbols and
    verifies #E_{lambda_0}(F_p) = p + 1.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import sys
import time

P_MIN = 53
P_MAX = 251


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


def poly_trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_mod(a, m, p):
    a = [x % p for x in a]
    poly_trim(a)
    dm = len(m) - 1
    if dm == 0:
        return [0]
    inv = pow(m[-1], -1, p)
    while len(a) - 1 >= dm and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - dm
        coef = a[-1] * inv % p
        if coef:
            for i in range(dm + 1):
                a[shift + i] = (a[shift + i] - coef * m[i]) % p
        a.pop()
        poly_trim(a)
        if not a:
            return [0]
    return a


def poly_mul_mod(a, b, m, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod(res, m, p)


def poly_pow_x_mod(exp, m, p):
    res = [1]
    base = [0, 1]
    e = exp
    while e:
        if e & 1:
            res = poly_mul_mod(res, base, m, p)
        base = poly_mul_mod(base, base, m, p)
        e >>= 1
    return res


def poly_gcd(a, b, p):
    a = poly_trim([x % p for x in a])
    b = poly_trim([x % p for x in b])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    inv = pow(a[-1], -1, p)
    return poly_trim([x * inv % p for x in a])


def poly_derivative(a, p):
    if len(a) <= 1:
        return [0]
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))])


def poly_eval(a, x, p):
    v = 0
    for c in reversed(a):
        v = (v * x + c) % p
    return v


def deuring_hasse_poly(p):
    m = (p - 1) // 2
    coeffs = []
    for k in range(m + 1):
        c = math.comb(m, k) % p
        coeffs.append(c * c % p)
    return poly_trim(coeffs)


def legendre_count_curve(p, lam):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = x * (x - 1) % p * (x - lam) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = [p for p in range(P_MIN, P_MAX + 1) if is_prime(p)]
    if len(primes) == 0:
        violations += 1

    out = {
        "task": "T-8921",
        "primes_total": len(primes),
        "task_stated_primes": 38,
        "actual_count_matches_stated": len(primes) == 38,
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "squarefree_ok": 0,
        "divides_x_p2_minus_x_ok": 0,
        "fp_roots_total": 0,
        "point_count_checks_ok": 0,
        "all_root_orders_p_plus_1_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| p | deg H | gcd(H,H')=1 | x^(p^2)=x mod H | #F_p roots | "
        "point counts p+1 |",
        file=sys.stderr,
    )
    print("|---:|---:|---|---|---:|---|", file=sys.stderr)

    for idx, p in enumerate(primes):
        H = deuring_hasse_poly(p)
        Hp = poly_derivative(H, p)
        g = poly_gcd(H, Hp, p)
        gcd_ok = (len(g) - 1 == 0)
        if gcd_ok:
            out["squarefree_ok"] += 1
        else:
            violations += 1

        # x^(p^2) mod H, then subtract x.
        xp2 = poly_pow_x_mod(p * p, H, p)
        while len(xp2) < 2:
            xp2.append(0)
        rem = [c % p for c in xp2]
        rem[1] = (rem[1] - 1) % p
        poly_trim(rem)
        div_ok = (rem == [0])
        if div_ok:
            out["divides_x_p2_minus_x_ok"] += 1
        else:
            violations += 1

        roots = [x for x in range(p) if poly_eval(H, x, p) == 0]
        out["fp_roots_total"] += len(roots)
        root_order_ok = 0
        for lam in roots:
            count = legendre_count_curve(p, lam)
            if count == p + 1:
                root_order_ok += 1
                out["point_count_checks_ok"] += 1
            else:
                out["all_root_orders_p_plus_1_ok"] = False
                violations += 1
        out.update({
            f"p{idx}": p,
            f"p{idx}_deg": len(H) - 1,
            f"p{idx}_gcd_ok": gcd_ok,
            f"p{idx}_div_ok": div_ok,
            f"p{idx}_roots": len(roots),
            f"p{idx}_root_orders_ok": root_order_ok == len(roots),
        })
        print(
            f"| {p} | {len(H) - 1} | {gcd_ok} | {div_ok} | {len(roots)} | "
            f"{root_order_ok}/{len(roots)} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and out["primes_total"] >= 38
        and out["squarefree_ok"] == out["primes_total"]
        and out["divides_x_p2_minus_x_ok"] == out["primes_total"]
        and out["point_count_checks_ok"] == out["fp_roots_total"]
        and out["all_root_orders_p_plus_1_ok"]
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8921 verification in {elapsed:.3f}s; "
        f"primes={out['primes_total']}, squarefree={out['squarefree_ok']}, "
        f"divides_x_p2_minus_x={out['divides_x_p2_minus_x_ok']}, "
        f"roots={out['fp_roots_total']}, point_counts={out['point_count_checks_ok']}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
