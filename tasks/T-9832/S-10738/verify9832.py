#!/usr/bin/env python3
"""Finite-field spot-checks for T-9832 (j=1728 iota automorphism).

Exhaustive over F_p for p in {5,13,17,29} (all p = 1 mod 4, so i exists):
curve soundness for all a,x,y on E_a; iota^2 = negation, iota^4 = id for
all (x,y); chord equivariance x3'=-x3, y3'=i*y3 for all x1!=x2 pairs.
Pure stdlib, deterministic.
"""
import json

def chord(p, x1, y1, x2, y2):
    lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return x3, y3

def main():
    checks = 0
    viol = 0
    per_prime = {}
    for p in (5, 13, 17, 29):
        i = next(v for v in range(p) if v * v % p == p - 1)
        c0 = checks
        # curve soundness, exhaustive a,x,y
        for a in range(p):
            for x in range(p):
                rhs = (x ** 3 + a * x) % p
                for y in range(p):
                    if y * y % p == rhs:
                        checks += 1
                        if (i * y) ** 2 % p != ((-x) ** 3 + a * (-x)) % p:
                            viol += 1
        # iota^2 / iota^4, exhaustive (x,y)
        for x in range(p):
            for y in range(p):
                x2, y2 = (-(-x)) % p, (i * (i * y)) % p
                checks += 1
                if (x2, y2) != (x, (-y) % p):
                    viol += 1
                x4, y4 = (-(-x2)) % p, (i * (i * y2)) % p
                checks += 1
                if (x4, y4) != (x, y):
                    viol += 1
        # chord equivariance, exhaustive x1!=x2, all y1,y2
        for x1 in range(p):
            for x2 in range(p):
                if x1 == x2:
                    continue
                for y1 in range(p):
                    for y2 in range(p):
                        x3, y3 = chord(p, x1, y1, x2, y2)
                        x3p, y3p = chord(p, (-x1) % p, i * y1 % p,
                                         (-x2) % p, i * y2 % p)
                        checks += 1
                        if x3p != (-x3) % p or y3p != i * y3 % p:
                            viol += 1
        per_prime[p] = {"i": i, "checks": checks - c0}
    ok = viol == 0
    print(f"checks={checks} violations={viol} per_prime={per_prime}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        {"ok": ok, "checks": checks, "violations": viol,
         "primes": [5, 13, 17, 29], "per_prime": per_prime}))

if __name__ == "__main__":
    main()
