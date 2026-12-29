#!/usr/bin/env python3
"""T-10176: deterministic verifier for general cyclotomic trace substitution.

Pure Python standard library.  Builds exact integer cyclotomic polynomials
Phi_k for k = 1..32 by recursive exact division of x^k - 1 by Phi_d over
proper divisors d | k, then checks:
  * Phi_k(s + r) == Phi_k(s) (mod r) for all k <= 32 on a deterministic grid
    of integers s and nonzero r (including negative values);
  * r | Phi_k(p) iff r | Phi_k(t - 1) whenever r = p + 1 - t;
  * explicit anomalous r = p > 1 exclusion: p does not divide Phi_k(p);
  * Phi_k(0) is -1 for k = 1 and 1 for k > 1;
  * degree Phi_k equals Euler's totient phi(k), with Phi_1 = x - 1 and
    Phi_2 = x + 1.
Emits one flat scalar-key ECDLP_RESULT_JSON line.
"""
import json
import math


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_div_exact_monic(num, den):
    """Exact division of integer polynomials (low-to-high coeffs) by a
    monic polynomial den."""
    num = trim(num)
    den = trim(den)
    assert den[-1] == 1, den
    dlen = len(den)
    q = [0] * max(1, len(num) - dlen + 1)
    while True:
        num = trim(num)
        if len(num) < dlen or (len(num) == 1 and num[0] == 0):
            break
        shift = len(num) - dlen
        c = num[-1]
        q[shift] += c
        for i in range(dlen):
            num[shift + i] -= c * den[i]
    assert num == [0], num
    return trim(q)


def build_cyclotomics(kmax):
    phis = {}
    for k in range(1, kmax + 1):
        num = [-1] + [0] * (k - 1) + [1]  # x^k - 1
        for d in range(1, k):
            if k % d == 0:
                num = poly_div_exact_monic(num, phis[d])
        phis[k] = trim(num)
    return phis


def eval_poly(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def euler_phi(n):
    result = n
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 1
    if x > 1:
        result -= result // x
    return result


def main():
    KMAX = 32
    phis = build_cyclotomics(KMAX)
    violations = 0

    # Basic structural sanity: degrees equal phi(k), and Phi_1/Phi_2 shapes.
    degree_ok = True
    for k in range(1, KMAX + 1):
        if len(phis[k]) - 1 != euler_phi(k):
            degree_ok = False
    if phis[1] != [-1, 1] or phis[2] != [1, 1]:
        degree_ok = False

    # Constant-term sanity: Phi_k(0) = -1 (k=1), 1 (k>1).
    zero_ok = True
    for k in range(1, KMAX + 1):
        want = -1 if k == 1 else 1
        if eval_poly(phis[k], 0) != want:
            zero_ok = False

    # General shift congruence Phi_k(s + r) == Phi_k(s) (mod r).
    r_grid = [-29, -17, -13, -7, -4, -3, -2, -1,
              1, 2, 3, 4, 5, 7, 11, 13, 17, 29, 101]
    s_grid = list(range(-12, 13))
    shift_total = 0
    shift_ok = True
    for k in range(1, KMAX + 1):
        poly = phis[k]
        for r in r_grid:
            for s in s_grid:
                shift_total += 1
                lhs = eval_poly(poly, s + r)
                rhs = eval_poly(poly, s)
                if (lhs - rhs) % abs(r) != 0:
                    shift_ok = False
                    violations += 1

    # Trace substitution: r = p + 1 - t implies equivalence of divisibility.
    trace_total = 0
    trace_hits = 0
    trace_ok = True
    for k in range(1, 25):
        poly = phis[k]
        for p in range(2, 26):
            phip = eval_poly(poly, p)
            for t in range(-8, p + 9):
                r = p + 1 - t
                if r == 0:
                    continue
                trace_total += 1
                phit = eval_poly(poly, t - 1)
                if (phip - phit) % abs(r) != 0:
                    trace_ok = False
                    violations += 1
                d1 = (phip % abs(r) == 0)
                d2 = (phit % abs(r) == 0)
                if d1 != d2:
                    trace_ok = False
                    violations += 1
                if d1 and d2:
                    trace_hits += 1

    # Nontrivial explicit sample: p=7, r=4, t=4, k=2 gives 4 | Phi_2(7)=8
    # and 4 | Phi_2(3)=4.
    sample_ok = (eval_poly(phis[2], 7) == 8 and
                 eval_poly(phis[2], 3) == 4 and
                 8 % 4 == 0 and 4 % 4 == 0)

    # Anomalous r = p > 1 exclusion: p never divides Phi_k(p).
    anomalous_total = 0
    anomalous_ok = True
    for k in range(1, KMAX + 1):
        poly = phis[k]
        for p in range(2, 51):
            anomalous_total += 1
            if eval_poly(poly, p) % p == 0:
                anomalous_ok = False
                violations += 1

    ok = (degree_ok and zero_ok and shift_ok and trace_ok and
          sample_ok and anomalous_ok and violations == 0)
    out = {
        "task": "T-10176",
        "k_max": KMAX,
        "shift_cases": shift_total,
        "shift_ok": shift_ok,
        "trace_cases": trace_total,
        "trace_divisible_hits": trace_hits,
        "trace_ok": trace_ok,
        "sample_trace_hit_ok": sample_ok,
        "anomalous_cases": anomalous_total,
        "anomalous_ok": anomalous_ok,
        "phi_zero_values_ok": zero_ok,
        "phi_degree_totient_ok": degree_ok,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("General cyclotomic trace substitution verifier.")
    print(f"k_max={KMAX} shift={shift_total} trace={trace_total} "
          f"(hits={trace_hits}) anomalous={anomalous_total} "
          f"violations={violations}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
