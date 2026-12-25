#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9006:
Cubic-coset trace moments sum_i t_{g^i} = 0, sum_i t_{g^i}^2 = 6p,
sum_i t_{g^i}^4 = 18p^2 on y^2 = x^3 + g^i.

For each of the first 50 primes p = 1 (mod 3), p >= 1009:
  - finds the smallest primitive root g modulo p;
  - computes exact group orders #E_{g^i}(F_p) for i=0,1,2 by direct
    Legendre-symbol summation sum_{x=0}^{p-1} legendre(x^3 + g^i, p);
  - forms t_i = p + 1 - #E_{g^i}(F_p);
  - checks t0+t1+t2 == 0, t0^2+t1^2+t2^2 == 6p, and
    t0^4+t1^4+t2^4 == 18p^2.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import math
import sys
import time

P_MIN = 1009
NUM_PRIMES = 50


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def prime_factors(n):
    factors = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            factors.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        factors.append(m)
    return factors


def smallest_primitive_root(p):
    fac = prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    return None


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def trace_j0(p, b):
    """Frobenius trace t = p+1-#E = -sum_x legendre(x^3+b,p)."""
    exp = (p - 1) // 2
    s = 0
    for x in range(p):
        v = (pow(x, 3, p) + b) % p
        if v != 0:
            s += 1 if pow(v, exp, p) == 1 else -1
    return -s


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    p = P_MIN
    while len(primes) < NUM_PRIMES:
        if p % 3 == 1 and is_prime(p):
            primes.append(p)
        p += 2
    if len(primes) != NUM_PRIMES or primes[0] != 1009:
        violations += 1

    out = {
        "task": "T-9006",
        "primes_total": len(primes),
        "first_prime": primes[0] if primes else 0,
        "last_prime": primes[-1] if primes else 0,
        "all_min_primitive_root_ok": True,
        "all_sum_t_eq_0_ok": True,
        "all_sum_t2_eq_6p_ok": True,
        "all_sum_t4_eq_18p2_ok": True,
        "all_curves_nonsingular_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| # | p | g | t0 | t1 | t2 | sum t=0 | sum t^2=6p | sum t^4=18p^2 | ok |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---|---|---|---|",
        file=sys.stderr,
    )
    ok_count = 0
    for idx, prime in enumerate(primes):
        g = smallest_primitive_root(prime)
        prim_ok = g is not None
        if g is None:
            violations += 1
            out["all_min_primitive_root_ok"] = False
            continue
        # Verify g is primitive and is the smallest primitive root.
        fac = prime_factors(prime - 1)
        prim_ok = (pow(g, prime - 1, prime) == 1 and
                   all(pow(g, (prime - 1) // q, prime) != 1 for q in fac))
        for cand in range(2, g):
            if all(pow(cand, (prime - 1) // q, prime) != 1 for q in fac):
                prim_ok = False
                break
        if not prim_ok:
            violations += 1
            out["all_min_primitive_root_ok"] = False
        bs = [1, g % prime, g * g % prime]
        ts = [trace_j0(prime, b) for b in bs]
        nonsing = all((4 * 0 + 27 * (b * b % prime)) % prime != 0 for b in bs)
        # For y^2=x^3+b, discriminant is nonzero iff b != 0 mod p.
        nonsing = all(b % prime != 0 for b in bs)
        sum0 = ts[0] + ts[1] + ts[2]
        sum2 = sum(t * t for t in ts)
        sum4 = sum(t ** 4 for t in ts)
        s0_ok = (sum0 == 0)
        s2_ok = (sum2 == 6 * prime)
        s4_ok = (sum4 == 18 * prime * prime)
        if not s0_ok:
            out["all_sum_t_eq_0_ok"] = False
        if not s2_ok:
            out["all_sum_t2_eq_6p_ok"] = False
        if not s4_ok:
            out["all_sum_t4_eq_18p2_ok"] = False
        if not nonsing:
            out["all_curves_nonsingular_ok"] = False
            violations += 1
        prime_ok = (prim_ok and nonsing and s0_ok and s2_ok and s4_ok)
        if prime_ok:
            ok_count += 1
        out.update({
            f"p{idx}": prime,
            f"g{idx}": g,
            f"t0_{idx}": ts[0],
            f"t1_{idx}": ts[1],
            f"t2_{idx}": ts[2],
            f"sum_t_eq0_ok{idx}": s0_ok,
            f"sum_t2_eq6p_ok{idx}": s2_ok,
            f"sum_t4_eq18p2_ok{idx}": s4_ok,
            f"ok{idx}": prime_ok,
        })
        print(
            f"| {idx} | {prime} | {g} | {ts[0]} | {ts[1]} | {ts[2]} | "
            f"{s0_ok} | {s2_ok} | {s4_ok} | {prime_ok} |",
            file=sys.stderr,
        )

    hypothesis_ok = (
        len(primes) == NUM_PRIMES
        and ok_count == NUM_PRIMES
        and out["all_min_primitive_root_ok"]
        and out["all_sum_t_eq_0_ok"]
        and out["all_sum_t2_eq_6p_ok"]
        and out["all_sum_t4_eq_18p2_ok"]
        and out["all_curves_nonsingular_ok"]
    )
    computation_ok = (
        violations == 0
        and len(primes) == NUM_PRIMES
        and out["all_min_primitive_root_ok"]
        and out["all_curves_nonsingular_ok"]
    )
    out.update({
        "all_primes_ok": ok_count,
        "violations": violations,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9006 verification in {elapsed:.3f}s; "
        f"primes={len(primes)}, ok_primes={ok_count}, "
        f"verdict={out['hypothesis_verdict']}, computation_ok={computation_ok}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
