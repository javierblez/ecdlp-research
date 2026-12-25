#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8936:
Exact x-coordinate quadratic-twist partition and p = 7 (mod 12) point
decompression on E_7 : y^2 = x^3 + 7 and E_{-7} : y^2 = x^3 - 7.

Enumerates all x in F_p for the first 50 primes p = 7 (mod 12) with
p >= 1009:
  - exact point counts #E_7(F_p), #E_{-7}(F_p) by full Legendre sum;
  - verifies #E_7 + #E_{-7} = 2(p+1) and t_{-7} = -t_7;
  - verifies exact quadratic-twist x-coordinate partition up to 2-torsion:
    S_7 = {x : x^3+7 is a square or 0}, S_{-7} = {x : x^3-7 square or 0};
    S_7 union (-S_{-7}) = F_p and S_7 cap (-S_{-7}) = {x : x^3+7 = 0};
  - verifies single-exponentiation square root y = (x^3+7)^((p+1)/4)
    decompresses every E_7(F_p) point with zero failures;
  - cross-checks t_7 against Cornacchia's representation 4p = A^2 + 3B^2
    via 4p - t_7^2 = 3*y_7^2 and inclusion of t_7 in the six CM traces.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import sys
import time

P_MIN = 1009
NUM_PRIMES = 50
B_COEF = 7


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


def cornacchia_4p(p):
    r0 = sqrt_mod(-3 % p, p)
    if r0 is None:
        return None
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem < 0 or rem % 3 != 0:
        return None
    y = math.isqrt(rem // 3)
    if b * b + 3 * y * y != 4 * p:
        return None
    return b, y


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    p = P_MIN
    while len(primes) < NUM_PRIMES:
        if p % 12 == 7 and is_prime(p):
            primes.append(p)
        p += 2
    if len(primes) != NUM_PRIMES or primes[0] < P_MIN:
        violations += 1

    out = {
        "task": "T-8936",
        "b": B_COEF,
        "primes_total": len(primes),
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "order_sum_2p2_ok": 0,
        "trace_negation_ok": 0,
        "twist_x_partition_ok": 0,
        "decompression_points_total": 0,
        "decompression_success_points": 0,
        "decompression_failures": 0,
        "cornacchia_ok": 0,
        "cm_norm_trace_ok": 0,
        "trace_in_cm_six_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| id | p | #E7 | #E-7 | t7 | Cornacchia A,B | partition | "
        "decompress | fail |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---|---|---|---:|", file=sys.stderr)

    for idx, p in enumerate(primes):
        p_ok = is_prime(p) and p % 12 == 7 and p >= P_MIN
        exp = (p - 1) // 2
        sqrt_exp = (p + 1) // 4
        zeros7 = 0
        zerosm = 0
        squares7 = 0
        squaresm = 0
        decomp_points = 0
        decomp_ok = 0
        decomp_fail = 0
        S7 = set()
        Sm = set()
        Z7 = set()
        for x in range(p):
            x3 = x * x % p * x % p
            r7 = (x3 + B_COEF) % p
            rm = (x3 - B_COEF) % p
            if r7 == 0:
                zeros7 += 1
                S7.add(x)
                Z7.add(x)
            elif pow(r7, exp, p) == 1:
                squares7 += 1
                S7.add(x)
            if rm == 0:
                zerosm += 1
                Sm.add(x)
            elif pow(rm, exp, p) == 1:
                squaresm += 1
                Sm.add(x)
            # Single-exponentiation decompression on E_7 x-coordinates.
            if r7 == 0:
                y = pow(r7, sqrt_exp, p)
                decomp_points += 1
                if y == 0 and (y * y) % p == r7:
                    decomp_ok += 1
                else:
                    decomp_fail += 1
            elif pow(r7, exp, p) == 1:
                y = pow(r7, sqrt_exp, p)
                decomp_points += 2
                if y != 0 and (y * y) % p == r7 and ((-y) % p) != y:
                    decomp_ok += 2
                else:
                    decomp_fail += 2
        order7 = 1 + zeros7 + 2 * squares7
        orderm = 1 + zerosm + 2 * squaresm
        sum_ok = (order7 + orderm == 2 * (p + 1))
        t7 = p + 1 - order7
        tm = p + 1 - orderm
        trace_neg = (tm == -t7)
        if sum_ok:
            out["order_sum_2p2_ok"] += 1
        else:
            violations += 1
        if trace_neg:
            out["trace_negation_ok"] += 1
        else:
            violations += 1

        # Exact quadratic-twist x-coordinate partition (up to 2-torsion).
        T = {(-x) % p for x in Sm}
        union_ok = (len(S7 | T) == p)
        inter_ok = ((S7 & T) == Z7)
        partition_ok = union_ok and inter_ok
        if partition_ok:
            out["twist_x_partition_ok"] += 1
        else:
            violations += 1

        out["decompression_points_total"] += decomp_points
        out["decompression_success_points"] += decomp_ok
        out["decompression_failures"] += decomp_fail
        decomp_100 = (decomp_fail == 0 and decomp_ok == decomp_points
                      and decomp_points == order7 - 1)
        if not decomp_100:
            violations += 1

        corn = cornacchia_4p(p)
        corn_ok = (corn is not None and
                   corn[0] * corn[0] + 3 * corn[1] * corn[1] == 4 * p)
        if corn_ok:
            out["cornacchia_ok"] += 1
        else:
            violations += 1
        rem = 4 * p - t7 * t7
        cm_ok = False
        six_ok = False
        if rem >= 0 and rem % 3 == 0:
            y7 = math.isqrt(rem // 3)
            cm_ok = (t7 * t7 + 3 * y7 * y7 == 4 * p)
        if corn_ok:
            A, Bc = corn
            traces = [A, -A, (A + 3 * Bc) // 2, (-A - 3 * Bc) // 2,
                      (A - 3 * Bc) // 2, (-A + 3 * Bc) // 2]
            six_ok = (t7 in traces)
        if cm_ok:
            out["cm_norm_trace_ok"] += 1
        else:
            violations += 1
        if six_ok:
            out["trace_in_cm_six_ok"] += 1
        else:
            violations += 1
        if not p_ok:
            violations += 1
        print(
            f"| {idx} | {p} | {order7} | {orderm} | {t7} | "
            f"{corn[0] if corn_ok else '-'},{corn[1] if corn_ok else '-'} | "
            f"{partition_ok} | {decomp_ok}/{decomp_points} | {decomp_fail} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and out["primes_total"] == NUM_PRIMES
        and out["order_sum_2p2_ok"] == NUM_PRIMES
        and out["trace_negation_ok"] == NUM_PRIMES
        and out["twist_x_partition_ok"] == NUM_PRIMES
        and out["decompression_failures"] == 0
        and out["decompression_success_points"] ==
            out["decompression_points_total"]
        and out["cornacchia_ok"] == NUM_PRIMES
        and out["cm_norm_trace_ok"] == NUM_PRIMES
        and out["trace_in_cm_six_ok"] == NUM_PRIMES
    )
    out.update({
        "decompression_100pct_ok": (
            out["decompression_failures"] == 0
            and out["decompression_success_points"] ==
                out["decompression_points_total"]
        ),
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8936 verification in {elapsed:.3f}s; "
        f"primes={out['primes_total']}, order_sum={out['order_sum_2p2_ok']}, "
        f"partition={out['twist_x_partition_ok']}, "
        f"decomp={out['decompression_success_points']}/"
        f"{out['decompression_points_total']}, "
        f"cornacchia={out['cornacchia_ok']}, cm={out['cm_norm_trace_ok']}, "
        f"six={out['trace_in_cm_six_ok']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
