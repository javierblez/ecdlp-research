#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9042:
Quartic-twist trace moments sum t_i = 0, sum t_i^2 = 8p, and universal
2+2 2-adic order splitting on j = 1728 curves y^2 = x^3 + g^i*x.

For the first 50 primes p = 1 (mod 4) with p >= 1009:
  - finds and certifies the smallest primitive root g modulo p;
  - computes exact group orders #E_{g^i}(F_p), i=0,1,2,3, for
    E_b : y^2 = x^3 + b*x by direct Legendre-symbol summation;
  - forms traces t_i = p + 1 - #E_{g^i}(F_p);
  - verifies sum_i t_i = 0, sum_i t_i^2 = 8p, and the Gaussian
    representation p = (t_0/2)^2 + (t_1/2)^2;
  - tallies v_2(#E_{g^i}(F_p)) over all 200 curves and checks the exact
    2+2 split (2 twists with 4 | #E and 2 twists with 2 || #E).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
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
    g = None
    for cand in range(2, p):
        if all(pow(cand, (p - 1) // q, p) != 1 for q in fac):
            g = cand
            break
    if g is None:
        return None
    # Certify g is primitive and every smaller candidate is not.
    if not (pow(g, p - 1, p) == 1 and
            all(pow(g, (p - 1) // q, p) != 1 for q in fac)):
        return None
    for cand in range(2, g):
        if all(pow(cand, (p - 1) // q, p) != 1 for q in fac):
            return None
    return g


def legendre_table(p):
    exp = (p - 1) // 2
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if pow(x, exp, p) == 1 else -1
    return leg


def trace_quartic(p, b, leg):
    # #E = p + 1 + sum_x legendre(x^3 + b*x, p), t = -sum_x legendre(...).
    s = 0
    for x in range(p):
        v = (pow(x, 3, p) + b * x) % p
        s += leg[v]
    return -s, p + 1 + s


def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    p = P_MIN
    while len(primes) < NUM_PRIMES:
        if p % 4 == 1 and is_prime(p):
            primes.append(p)
        p += 2
    if len(primes) != NUM_PRIMES or primes[0] != 1009:
        violations += 1

    out = {
        "task": "T-9042",
        "primes_total": len(primes),
        "first_prime": primes[0] if primes else 0,
        "last_prime": primes[-1] if primes else 0,
        "curves_total": 0,
        "all_min_primitive_root_ok": True,
        "all_twists_distinct_ok": True,
        "all_sum_t_eq_0_ok": True,
        "all_sum_t2_eq_8p_ok": True,
        "all_gaussian_rep_ok": True,
        "all_2plus2_split_ok": True,
        "total_sum_t_zero_ok": 0,
        "total_sum_t2_8p_ok": 0,
        "total_gaussian_rep_ok": 0,
        "total_split_2plus2_ok": 0,
        "v2_1_count": 0,
        "v2_2_count": 0,
        "v2_3_count": 0,
        "v2_4_count": 0,
        "v2_ge5_count": 0,
        "v2_ge2_count": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| # | p | g | t0 | t1 | t2 | t3 | sum0 | sum2=8p | p=a^2+b^2 | "
        "v2 pattern | 2+2 |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|---|",
        file=sys.stderr,
    )

    shape_count = 0
    split_count = 0
    sum0_count = 0
    sum2_count = 0
    for idx, prime in enumerate(primes):
        g = smallest_primitive_root(prime)
        prim_ok = g is not None
        if not prim_ok:
            violations += 1
            out["all_min_primitive_root_ok"] = False
            continue
        bs = [1, g % prime, g * g % prime, pow(g, 3, prime)]
        twists_distinct = (len(set(bs)) == 4)
        if not twists_distinct:
            violations += 1
            out["all_twists_distinct_ok"] = False
        leg = legendre_table(prime)
        ts = []
        orders = []
        for b in bs:
            t_val, order = trace_quartic(prime, b, leg)
            ts.append(t_val)
            orders.append(order)
            out["curves_total"] += 1
        sum0 = sum(ts[0:4])
        sum2 = sum(t * t for t in ts[0:4])
        sum0_ok = (sum0 == 0)
        sum2_ok = (sum2 == 8 * prime)
        # Gaussian representation from the first two traces (b=1 and b=g).
        gauss_ok = (ts[0] % 2 == 0 and ts[1] % 2 == 0 and
                    (ts[0] // 2) ** 2 + (ts[1] // 2) ** 2 == prime)
        if sum0_ok:
            sum0_count += 1
        else:
            out["all_sum_t_eq_0_ok"] = False
            violations += 1
        if sum2_ok:
            sum2_count += 1
        else:
            out["all_sum_t2_eq_8p_ok"] = False
            violations += 1
        if gauss_ok:
            shape_count += 1
        else:
            out["all_gaussian_rep_ok"] = False
            violations += 1

        vs = [v2(N) for N in orders]
        n_ge2 = sum(1 for c in vs if c >= 2)
        n_eq1 = sum(1 for c in vs if c == 1)
        split_ok = (n_ge2 == 2 and n_eq1 == 2)
        if split_ok:
            split_count += 1
        else:
            out["all_2plus2_split_ok"] = False
            violations += 1
        out["v2_ge2_count"] += n_ge2
        for c in vs:
            if c == 1:
                out["v2_1_count"] += 1
            elif c == 2:
                out["v2_2_count"] += 1
            elif c == 3:
                out["v2_3_count"] += 1
            elif c == 4:
                out["v2_4_count"] += 1
            elif c >= 5:
                out["v2_ge5_count"] += 1

        ok_p = (prim_ok and twists_distinct and sum0_ok and sum2_ok
                and gauss_ok and split_ok)
        out.update({
            f"p{idx}": prime,
            f"g{idx}": g,
            f"t0_{idx}": ts[0],
            f"t1_{idx}": ts[1],
            f"t2_{idx}": ts[2],
            f"t3_{idx}": ts[3],
            f"sum0_ok{idx}": sum0_ok,
            f"sum2_ok{idx}": sum2_ok,
            f"gauss_ok{idx}": gauss_ok,
            f"split_ok{idx}": split_ok,
            f"v2_pattern{idx}": "-".join(str(c) for c in vs),
            f"ok{idx}": ok_p,
        })
        print(
            f"| {idx} | {prime} | {g} | {ts[0]} | {ts[1]} | {ts[2]} | "
            f"{ts[3]} | {sum0_ok} | {sum2_ok} | {gauss_ok} | "
            f"{'/'.join(str(c) for c in vs)} | {split_ok} |",
            file=sys.stderr,
        )

    out.update({
        "total_sum_t_zero_ok": sum0_count,
        "total_sum_t2_8p_ok": sum2_count,
        "total_gaussian_rep_ok": shape_count,
        "total_split_2plus2_ok": split_count,
    })
    all_curves_ok = all(out[f"ok{i}"] for i in range(NUM_PRIMES))
    all_flags = (
        out["all_min_primitive_root_ok"] and out["all_twists_distinct_ok"]
        and out["all_sum_t_eq_0_ok"] and out["all_sum_t2_eq_8p_ok"]
        and out["all_gaussian_rep_ok"] and out["all_2plus2_split_ok"]
    )
    hypothesis_ok = (
        violations == 0 and all_curves_ok and all_flags
        and sum0_count == NUM_PRIMES and sum2_count == NUM_PRIMES
        and shape_count == NUM_PRIMES and split_count == NUM_PRIMES
    )
    computation_ok = (
        violations == 0 and len(primes) == NUM_PRIMES
        and out["curves_total"] == 4 * NUM_PRIMES and all_flags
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
        f"Completed T-9042 verification in {elapsed:.3f}s; "
        f"primes={len(primes)}, curves={out['curves_total']}, "
        f"sum0={sum0_count}/50, sum2={sum2_count}/50, "
        f"gauss={shape_count}/50, split={split_count}/50, "
        f"v2_counts(1,2,3,4,>=5)="
        f"{out['v2_1_count']}/{out['v2_2_count']}/{out['v2_3_count']}/"
        f"{out['v2_4_count']}/{out['v2_ge5_count']}, "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
