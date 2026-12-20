#!/usr/bin/env python3
"""Fresh deterministic stdlib producer for T-2328.

For all 257 primes p in [201,2000], scans the 3,011 cells A>=2 dividing p-1.
Builds S_A = {x in F_p^* : x^A=1, (x+1)^A=(-1)^A} directly, so R_A=|S_A|,
t=2*[3|A], exception iff e=R_A-t>0.  Forced exceptions F(p) have cond=1
(2^A=(-1)^A mod p; includes A=p-1 always); free exceptions R(p) have
cond=0 and N>=1.  Writes rows_t2328.json with the per-prime ladder atlas,
full sorted F(p)/R(p) lists, and the pure-forced prime list.
No peer code executed.
"""
import collections, json, os, statistics

HERE = os.path.dirname(os.path.abspath(__file__))
P_LO, P_HI = 201, 2000


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


PRIMES = [p for p in range(P_LO, P_HI + 1) if is_prime(p)]


def divisors_ge2(n):
    out = set()
    d = 1
    while d * d <= n:
        if n % d == 0:
            if d >= 2: out.add(d)
            if n // d >= 2: out.add(n // d)
        d += 1
    return sorted(out)


def scan_prime(p):
    F = []; R = []; failures = 0
    for A in divisors_ge2(p - 1):
        sign = 1 if A % 2 == 0 else p - 1
        R_A = 0
        for x in range(1, p):
            if pow(x, A, p) == 1 and pow(x + 1, A, p) == sign:
                R_A += 1
        t = 2 if A % 3 == 0 else 0
        e = R_A - t
        if e > 0:
            cond = 1 if pow(2, A, p) == sign else 0
            if cond == 1:
                F.append(A)
            else:
                # e = 6*N with N>=1; free exception
                if e % 6 != 0 or e <= 0:
                    raise ValueError("free partition invariant failed")
                R.append(A)
        else:
            failures += 1
    return F, R, failures


def main():
    rows = []
    pure_forced = []
    n_cells = 0
    for p in PRIMES:
        F, R, failures = scan_prime(p)
        n_cells += len(F) + len(R) + failures
        S = sorted(F + R)
        if not S:
            raise ValueError("no exceptions for prime")
        af = min(F)
        if R:
            a_free = min(R)
            gap = af - a_free
        else:
            a_free = None
            gap = None
            pure_forced.append(p)
        amin = S[0]
        if set(F) & set(R):
            raise ValueError("F/R overlap")
        rows.append({
            "p": p, "F": sorted(F), "R": sorted(R),
            "S_count": len(S), "F_count": len(F), "R_count": len(R),
            "A_min": amin, "A_min_forced": bool(amin in F),
            "A_f": af, "A_free": a_free, "gap": gap,
            "pure_forced": len(R) == 0,
        })
    assert len(PRIMES) == 257 and n_cells == 3011
    out_obj = {
        "task": "T-2328", "n_primes": len(PRIMES), "n_cells": n_cells,
        "pure_forced_primes": pure_forced,
        "primes": rows,
    }
    out = os.path.join(HERE, "rows_t2328.json")
    with open(out, "w", encoding="ascii", newline="\n") as fh:
        json.dump(out_obj, fh, separators=(",", ":"), sort_keys=True)
    print("wrote", out, os.path.getsize(out), "bytes; cells", n_cells,
          "F", sum(r["F_count"] for r in rows), "R", sum(r["R_count"] for r in rows),
          "weak", sum(1 for r in rows if r["R_count"] == 0))


if __name__ == "__main__":
    main()
