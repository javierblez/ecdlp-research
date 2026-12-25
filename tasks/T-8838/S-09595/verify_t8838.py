#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8838:
CM vs non-CM Sato-Tate second moment on y^2 = x^3 + 7 (j=0 CM) and
y^2 = x^3 + x + 7 (generic non-CM), across the first 200 primes
p == 1 (mod 3), p >= 1009.

For each prime p:
  - E_CM: solve 4p = T^2 + 3Y^2 via Cornacchia, form the six sextic-twist
    trace/order candidates, and match the actual curve y^2=x^3+7 by
    unreduced point-order checks [N]P = O; also direct Legendre count
    cross-checks every trace.
  - E_gen: exact order via direct Legendre-symbol sum over F_p.
Compute empirical M1, M2, M4 of x_p = t_p / (2 sqrt p) for both curves,
compare against CM theoretical (0, 1/2, 3/8) and non-CM Sato-Tate
(0, 1/4, 1/8), evaluate hypothesis thresholds and gap.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import sys
import time

START_P = 1009
NUM_PRIMES = 200
SEED = 8838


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


def tonelli_shanks(n, p):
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
    r0 = tonelli_shanks(-3, p)
    if r0 % 2 == 0:
        r0 = p - r0
    if (r0 * r0 + 3) % (4 * p) != 0:
        raise RuntimeError("sqrt parity failed")
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    y2 = rem // 3
    y = math.isqrt(y2)
    if b * b + 3 * y * y != 4 * p:
        raise RuntimeError("Cornacchia failed")
    return b, y


def ec_add(P1, P2, a, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, a, p):
    res = None
    addend = P
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        n >>= 1
    return res


def find_points(a, b, p, count):
    pts = []
    x = 0
    while len(pts) < count and x < p:
        rhs = (x * x % p * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            if y != 0:
                pts.append((x, y))
                if len(pts) < count:
                    pts.append((x, (-y) % p))
            else:
                pts.append((x, 0))
        x += 1
    return pts


def CM_TRACE_CORNACCHIA(p, a, b):
    t, y = cornacchia_4p(p)
    cand_traces = [
        t, -t, (t + 3 * y) // 2, (-t - 3 * y) // 2,
        (t - 3 * y) // 2, (-t + 3 * y) // 2,
    ]
    uniq = []
    for tr in cand_traces:
        if tr not in uniq:
            uniq.append(tr)
    pts = find_points(a, b, p, 4)
    alive = [tr for tr in uniq
             if all(ec_mul_unreduced(p + 1 - tr, P, a, p) is None
                    for P in pts)]
    if len(alive) != 1:
        raise RuntimeError(f"ambiguous CM trace p={p}: {alive}")
    return alive[0]


def legendre_order(a, b, p):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def main():
    t0 = time.perf_counter()
    primes = []
    n = START_P
    while len(primes) < NUM_PRIMES:
        if n % 3 == 1 and is_prime(n):
            primes.append(n)
        n += 1

    traces_cm = []
    traces_gen = []
    cross_ok = 0
    violations = 0
    print("| p | t_CM | t_gen |", file=sys.stderr)
    print("|---:|---:|---:|", file=sys.stderr)
    for idx, p in enumerate(primes):
        # E_CM y^2 = x^3 + 7
        t_cm = CM_TRACE_CORNACCHIA(p, 0, 7)
        ord_cm = legendre_order(0, 7, p)
        if ord_cm == p + 1 - t_cm:
            cross_ok += 1
        else:
            violations += 1
        # E_gen y^2 = x^3 + x + 7
        ord_gen = legendre_order(1, 7, p)
        t_gen = p + 1 - ord_gen
        traces_cm.append(t_cm)
        traces_gen.append(t_gen)
        if idx < 20:
            print(f"| {p} | {t_cm} | {t_gen} |", file=sys.stderr)

    def moments(tr):
        xs = [tr[i] / (2.0 * math.sqrt(primes[i])) for i in range(NUM_PRIMES)]
        m1 = sum(xs) / NUM_PRIMES
        m2 = sum(x * x for x in xs) / NUM_PRIMES
        m4 = sum(x ** 4 for x in xs) / NUM_PRIMES
        return m1, m2, m4

    cm_m1, cm_m2, cm_m4 = moments(traces_cm)
    gen_m1, gen_m2, gen_m4 = moments(traces_gen)
    gap = cm_m2 - gen_m2

    cm_ok = 0.42 <= cm_m2 <= 0.58
    gen_ok = 0.18 <= gen_m2 <= 0.32
    gap_ok = gap > 0.15
    supported = cm_ok and gen_ok and gap_ok and violations == 0

    print(
        "| curve | M1 | M2 | M4 | theo M1 | theo M2 | theo M4 |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---:|---:|",
        file=sys.stderr,
    )
    print(
        f"| CM (y^2=x^3+7) | {cm_m1:.6f} | {cm_m2:.6f} | {cm_m4:.6f} | 0 | 0.5 | 0.375 |",
        file=sys.stderr,
    )
    print(
        f"| non-CM (y^2=x^3+x+7) | {gen_m1:.6f} | {gen_m2:.6f} | {gen_m4:.6f} | 0 | 0.25 | 0.125 |",
        file=sys.stderr,
    )
    print(
        f"gap M2_CM - M2_gen = {gap:.6f}; theoretical CM (0,1/2,3/8), "
        f"non-CM Sato-Tate (0,1/4,1/8)",
        file=sys.stderr,
    )
    out = {
        "task": "T-8838",
        "seed": SEED,
        "primes_count": NUM_PRIMES,
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "crosscheck_legendre_cm_ok": cross_ok,
        "cm_M1": round(cm_m1, 6),
        "cm_M2": round(cm_m2, 6),
        "cm_M4": round(cm_m4, 6),
        "gen_M1": round(gen_m1, 6),
        "gen_M2": round(gen_m2, 6),
        "gen_M4": round(gen_m4, 6),
        "gap_M2_cm_minus_gen": round(gap, 6),
        "cm_M2_in_042_058_ok": cm_ok,
        "gen_M2_in_018_032_ok": gen_ok,
        "gap_gt_015_ok": gap_ok,
        "theoretical_cm_M1": 0.0,
        "theoretical_cm_M2": 0.5,
        "theoretical_cm_M4": 0.375,
        "theoretical_gen_M1": 0.0,
        "theoretical_gen_M2": 0.25,
        "theoretical_gen_M4": 0.125,
        "no_ecdlp_security_claim": True,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "violations": violations,
        "ok": violations == 0 and cross_ok == NUM_PRIMES,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8838 verification in {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON_BYTES:", len(compact))
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
