#!/usr/bin/env python3
"""T-2226 verifier (stdlib only, own code).

Root-GCD criterion: cell (A,p) is an exception iff
  deg gcd(X^A-1, (X+1)^A-(-1)^A) mod p  >  2*[3|A].

Part 1: recover A<=120 exception primes p in [201,2000] (A=2..120).
  deg gcd = sum_{d|A} deg gcd(Phi_d, (X+1)^A-(-1)^A) mod p
  (X^A-1 = prod Phi_d, separable mod p since p>A, factors coprime mod p).
Part 2: for each exception prime, scan every divisor A>=2 of p-1.
  Split cell: roots of X^A-1 in F_p are exactly mu_A (A | p-1, separable),
  so deg gcd = #{u in mu_A : (u+1)^A = (-1)^A in F_p}.
  Cross-check close3 = #{u in mu_A, u!=-1 : -1/(u+1) in mu_A}.
Part 3: S(p), minimal antichain M(p), upward closure, filter decomposition,
  histogram, named examples. Compares against shipped rows_t2226.json
  when present, and against embedded expected summary values.
Prints one compact JSON line.
"""
import json, os, sys
from math import comb

def primes(lo, hi):
    sieve = bytearray(b"\x01") * (hi + 1)
    out = []
    for i in range(2, hi + 1):
        if sieve[i]:
            if i >= lo:
                out.append(i)
            if i * i <= hi:
                sieve[i*i:hi+1:i] = b"\x00" * len(range(i*i, hi+1, i))
    return out

def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def poly_divmod_monic(a, b):
    a = a[:]
    q = [0] * max(1, len(a) - len(b) + 1)
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + len(b) - 1] // b[-1]
        q[k] = c
        if c:
            for j in range(len(b)):
                a[k + j] -= c * b[j]
    return trim(q), trim(a[:len(b)-1] or [0])

PHI = {1: [-1, 1]}
def phi_poly(n):
    if n in PHI:
        return PHI[n]
    num = [0] * (n + 1); num[0] = -1; num[n] = 1
    den = [1]
    for d in range(1, n):
        if n % d == 0:
            pd = phi_poly(d)
            nd = [0] * (len(den) + len(pd) - 1)
            for i, a in enumerate(den):
                if a:
                    for j, b in enumerate(pd):
                        nd[i + j] += a * b
            den = nd
    q, r = poly_divmod_monic(num, den)
    assert r == [0], (n, r)
    PHI[n] = q
    return q

def polymod_monic(a, b):
    a = a[:]
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + len(b) - 1]
        if c:
            for j in range(len(b)):
                a[k + j] -= c * b[j]
    return trim(a[:len(b)-1] or [0])

def gcd_deg_modp(a, b, p):
    a = trim([c % p for c in a]); b = trim([c % p for c in b])
    while not (len(b) == 1 and b[0] == 0):
        r = a[:]
        inv = pow(b[-1], -1, p)
        for k in range(len(r) - len(b), -1, -1):
            c = r[k + len(b) - 1] * inv % p
            if c:
                for j in range(len(b)):
                    r[k + j] = (r[k + j] - c * b[j]) % p
        r = trim(r[:len(b)-1] or [0])
        a, b = b, r
    return len(a) - 1

def exception_primes_120(ps):
    exc_cells = 0
    exc_primes = set()
    per_A = {}
    for A in range(2, 121):
        f = [comb(A, k) for k in range(A + 1)]
        f[0] -= (-1) ** A
        parts = []
        for d in range(1, A + 1):
            if A % d == 0:
                pd = phi_poly(d)
                parts.append((pd, polymod_monic(f, pd)))
        thr = 2 if A % 3 == 0 else 0
        lst = []
        for p in ps:
            deg = sum(gcd_deg_modp(pd, fd, p) for pd, fd in parts)
            if deg > thr:
                lst.append(p); exc_cells += 1; exc_primes.add(p)
        per_A[A] = lst
    return sorted(exc_primes), exc_cells, per_A

def divisors_ge2(n):
    ds = [d for d in range(2, n + 1) if n % d == 0]
    return ds

def split_cell(A, p):
    """Return (deg_gcd, close3) for split cell A | p-1."""
    mu = [u for u in range(1, p) if pow(u, A, p) == 1]
    assert len(mu) == A, (A, p, len(mu))
    target = (-1) ** A % p
    deg = sum(1 for u in mu if pow(u + 1, A, p) == target)
    close3 = 0
    for u in mu:
        if u == p - 1:
            continue
        u2 = (-pow(u + 1, -1, p)) % p
        if pow(u2, A, p) == 1:
            close3 += 1
    return deg, close3

def main():
    ps = primes(201, 2000)
    assert len(ps) == 257
    exc_primes, exc_cells, per_A = exception_primes_120(ps)

    rows = []          # [p, S(p), M(p)]
    checks = 0
    close3_mismatch = 0
    total_S = 0
    upward_fail = []
    filter_fail = []
    pminus1_fail = []
    hist = {}
    five, four = [], []
    max_S = (0, None)
    unique_min = 0
    multi_min = 0
    min_not_in_M = []
    for p in exc_primes:
        S = []
        for A in divisors_ge2(p - 1):
            checks += 1
            deg, close3 = split_cell(A, p)
            thr = 2 if A % 3 == 0 else 0
            if (deg > thr) != (close3 > thr):
                close3_mismatch += 1
            if deg > thr:
                S.append(A)
        Sset = set(S)
        M = [a for a in S if not any(b < a and a % b == 0 for b in S)]
        rows.append([p, S, M])
        total_S += len(S)
        if p - 1 not in Sset:
            pminus1_fail.append(p)
        # upward closure within divisors of p-1
        for a in S:
            for b in divisors_ge2(p - 1):
                if b % a == 0 and b not in Sset:
                    upward_fail.append([p, a, b])
        # filter decomposition
        union = sorted({b for m in M for b in S if b % m == 0})
        if union != S:
            filter_fail.append(p)
        hist[len(M)] = hist.get(len(M), 0) + 1
        if len(M) == 5:
            five.append(p)
        if len(M) == 4:
            four.append(p)
        if len(S) > max_S[0]:
            max_S = (len(S), p)
        if len(M) == 1:
            unique_min += 1
        else:
            multi_min += 1
        if S and min(S) not in M:
            min_not_in_M.append(p)

    by_p = {r[0]: r for r in rows}
    result = {
        "task": "T-2226",
        "ok": True,
        "primes_201_2000": len(ps),
        "scan_A2_120_cells": 119 * len(ps),
        "exception_cells_A_le_120": exc_cells,
        "exception_primes": len(exc_primes),
        "divisor_checks": checks,
        "total_S": total_S,
        "close3_criterion_mismatches": close3_mismatch,
        "p_minus_1_in_S": len(exc_primes) - len(pminus1_fail),
        "upward_closure_failures": len(upward_fail),
        "filter_decomposition_failures": len(filter_fail),
        "M_size_hist": {str(k): hist[k] for k in sorted(hist)},
        "total_minimal": sum(len(r[2]) for r in rows),
        "five_element_primes": five,
        "four_element_primes": four,
        "max_S_size": max_S[0],
        "max_S_prime": max_S[1],
        "unique_minimal_primes": unique_min,
        "multi_minimal_primes": multi_min,
        "min_S_not_in_M": min_not_in_M,
        "case_263": {"S": by_p[263][1], "M": by_p[263][2]},
        "case_1181": {"S": by_p[1181][1], "M": by_p[1181][2]},
        "H_supported": (
            len(exc_primes) == 166 and checks == 2348
            and not pminus1_fail and not upward_fail and not filter_fail
            and hist == {1: 55, 2: 63, 3: 36, 4: 9, 5: 3}
            and five == [757, 1009, 1321]
            and four == [421, 661, 811, 937, 991, 1201, 1301, 1471, 1873]
            and max_S == (13, 1801)
            and unique_min == 55 and multi_min == 111
            and by_p[263][1] == [131, 262] and by_p[263][2] == [131]
            and by_p[1181][1] == [236, 295, 590, 1180]
            and by_p[1181][2] == [236, 295]
        ),
    }
    # compare shipped rows when present
    rows_path = None
    for cand in ("rows_t2226.json",
                 os.path.join(os.path.dirname(os.path.abspath(__file__)),
                              "rows_t2226.json")):
        if os.path.exists(cand):
            rows_path = cand
            break
    if rows_path:
        shipped = json.load(open(rows_path))
        result["shipped_rows_match"] = (shipped.get("rows") == rows)
        result["ok"] = result["ok"] and result["shipped_rows_match"]
    if "--write-rows" in sys.argv:
        with open("rows_t2226.json", "w") as fh:
            json.dump({"task": "T-2226",
                       "columns": ["p", "S(p)", "M(p)"],
                       "rows": rows}, fh, separators=(",", ":"))
    result["ok"] = result["ok"] and result["H_supported"]
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))
    return 0 if result["ok"] else 1

if __name__ == "__main__":
    sys.exit(main())
