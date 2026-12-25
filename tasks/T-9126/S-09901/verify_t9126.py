#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9126 (ECDLP.R390.H3):
supersingular t=0 square collapse and CM discriminant square scaling.

- 20 ordinary prime-field curves (4 curves at each of 5 small primes):
  computes exact trace t = p+1-#E(F_p), Lucas traces t_n for n=1..6,
  discriminants Delta_n = t_n^2 - 4 p^n, verifies Delta_n/Delta_1 is a
  perfect square integer for n=1..6 (exact square-free-part invariance),
  and verifies c2,c3,c4 explicit square-scaling identities.
- 10 supersingular curves (t=0) over primes p = 2 mod 3 with y^2=x^3+b:
  verifies exact #E(F_p)=p+1 via Legendre summation and confirms
  N2=(p+1)^2, N4=(p^2-1)^2, N6=(p^3+1)^2 equal p^n+1-t_n.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import sys
import time

SEED_NOTE = "deterministic"
ORD_PRIMES = (1009, 1013, 1019, 1021, 1031)
ORD_CURVES_PER_PRIME = 4
SUP_PRIMES = (1013, 1019, 1031, 1049, 1061)
SUP_CURVES_PER_PRIME = 2


def is_prime_trial(n):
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


def curve_order(a, b, p):
    total = p + 1
    for x in range(p):
        total += legendre((pow(x, 3, p) + a * x + b) % p, p)
    return total


def lucas_traces(p, t, nmax=6):
    ts = {0: 2, 1: t}
    for n in range(2, nmax + 1):
        ts[n] = t * ts[n - 1] - p * ts[n - 2]
    return ts


def is_square(n):
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task_id": "T-9126",
        "all_primes_ok": True,
        "all_ordinary_nonsingular_ok": True,
        "all_squarefree_invariance_ok": True,
        "all_c2_c3_c4_scaling_ok": True,
        "all_supersingular_trace_zero_ok": True,
        "all_supersingular_orders_ok": True,
        "ordinary_curves_total": 0,
        "supersingular_curves_total": 0,
        "total_scaling_checks": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| kind | p | a | b | t | Delta1 | n1..6 squares | c2/c3/c4 |",
          file=sys.stderr)
    print("|---|---:|---:|---:|---:|---:|---|---|", file=sys.stderr)

    # 20 ordinary curves: 4 per prime, find deterministic nonsingular
    # curves with nonzero trace.
    ordinary_rows = []
    ord_idx = 0
    for p in ORD_PRIMES:
        prime_ok = is_prime_trial(p)
        if not prime_ok:
            out["all_primes_ok"] = False
            violations += 1
        found = 0
        a = 1
        b = 1
        guard = 0
        while found < ORD_CURVES_PER_PRIME and guard < 5000:
            guard += 1
            disc = (4 * pow(a, 3, p) + 27 * b * b) % p
            if disc == 0:
                b += 1
                continue
            N = curve_order(a, b, p)
            t = p + 1 - N
            if t == 0:
                b += 1
                continue
            ts = lucas_traces(p, t, 6)
            Delta1 = ts[1] * ts[1] - 4 * p
            ratios_square = True
            for n in range(1, 7):
                Dn = ts[n] * ts[n] - 4 * (p ** n)
                if Dn % Delta1 != 0:
                    ratios_square = False
                    break
                q = Dn // Delta1
                if not is_square(q):
                    ratios_square = False
                    break
                out["total_scaling_checks"] += 1
            c2_ok = (ts[2] * ts[2] - 4 * p * p ==
                     t * t * Delta1)
            c3_ok = (ts[3] * ts[3] - 4 * p ** 3 ==
                     (t * t - p) ** 2 * Delta1)
            c4_ok = (ts[4] * ts[4] - 4 * p ** 4 ==
                     (t * (t * t - 2 * p)) ** 2 * Delta1)
            c_ok = c2_ok and c3_ok and c4_ok
            if not ratios_square:
                out["all_squarefree_invariance_ok"] = False
                violations += 1
            if not c_ok:
                out["all_c2_c3_c4_scaling_ok"] = False
                violations += 1
            out.update({
                f"o_p{ord_idx}": p,
                f"o_a{ord_idx}": a,
                f"o_b{ord_idx}": b,
                f"o_t{ord_idx}": t,
                f"o_Delta1_{ord_idx}": Delta1,
                f"o_square_invariance_ok{ord_idx}": ratios_square,
                f"o_c_scaling_ok{ord_idx}": c_ok,
            })
            ordinary_rows.append((p, a, b, t, Delta1, ratios_square, c_ok))
            ord_idx += 1
            found += 1
            b += 1
        if found != ORD_CURVES_PER_PRIME:
            violations += 1
            out["all_ordinary_nonsingular_ok"] = False
    out["ordinary_curves_total"] = ord_idx

    # 10 supersingular curves t=0 over p = 2 mod 3.
    sup_rows = []
    sup_idx = 0
    for p in SUP_PRIMES:
        p_ok = is_prime_trial(p) and p % 3 == 2
        if not p_ok:
            out["all_primes_ok"] = False
            violations += 1
        for k in range(SUP_CURVES_PER_PRIME):
            b = k + 1
            # y^2 = x^3 + b is nonsingular (27 b^2 != 0 mod p).
            N = curve_order(0, b, p)
            t = p + 1 - N
            trace_zero_ok = (t == 0)
            ts = lucas_traces(p, 0, 6)
            N2 = p * p + 1 - ts[2]
            N4 = p ** 4 + 1 - ts[4]
            N6 = p ** 6 + 1 - ts[6]
            orders_ok = (N2 == (p + 1) ** 2
                         and N4 == (p * p - 1) ** 2
                         and N6 == (p ** 3 + 1) ** 2
                         and N == p + 1)
            if not trace_zero_ok:
                out["all_supersingular_trace_zero_ok"] = False
                violations += 1
            if not orders_ok:
                out["all_supersingular_orders_ok"] = False
                violations += 1
            out.update({
                f"s_p{sup_idx}": p,
                f"s_b{sup_idx}": b,
                f"s_t{sup_idx}": t,
                f"s_N1_{sup_idx}": N,
                f"s_N2_{sup_idx}": N2,
                f"s_N4_{sup_idx}": N4,
                f"s_N6_{sup_idx}": str(N6),
                f"s_trace_zero_ok{sup_idx}": trace_zero_ok,
                f"s_orders_ok{sup_idx}": orders_ok,
            })
            sup_rows.append((p, b, t, N2, N4, N6, trace_zero_ok, orders_ok))
            sup_idx += 1
    out["supersingular_curves_total"] = sup_idx

    all_ok = (
        violations == 0
        and out["all_primes_ok"]
        and out["all_ordinary_nonsingular_ok"]
        and out["all_squarefree_invariance_ok"]
        and out["all_c2_c3_c4_scaling_ok"]
        and out["all_supersingular_trace_zero_ok"]
        and out["all_supersingular_orders_ok"]
        and ord_idx == 20
        and sup_idx == 10
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    for p, a, b, t, Delta1, sq_ok, c_ok in ordinary_rows[:8]:
        print(f"| ord | {p} | {a} | {b} | {t} | {Delta1} | {sq_ok} | {c_ok} |",
              file=sys.stderr)
    for p, b, t, N2, N4, N6, tz, oks in sup_rows[:5]:
        print(f"| sup | {p} | 0 | {b} | {t} | ({p+1})^2 | N2/N4/N6={oks} | tz={tz} |",
              file=sys.stderr)
    print(
        f"Completed T-9126 in {elapsed:.3f}s; ordinary={ord_idx}, "
        f"supersingular={sup_idx}, scaling_checks={out['total_scaling_checks']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
