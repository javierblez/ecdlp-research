#!/usr/bin/env python3
"""Finite-field spot-checks for T-9733 (a=0 Semaev S3 chord root).

Exhaustive over F_p, p in {5,7,11,13,17,19,23,29,31}: for every b and
every pair of points (x1,y1),(x2,y2) on y^2=x^3+b with x1!=x2, check
semaevS3(b,x1,x2,chordAddX)=0 with the Lean definitions. Pure stdlib.
"""
import json

def semaev_s3(p, b, x1, x2, x3):
    return ((x1 - x2) ** 2 * x3 ** 2
            - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3
            + (x1 * x2) ** 2 - 4 * b * (x1 + x2)) % p

def main():
    checks = viol = 0
    per_prime = {}
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        c0 = checks
        for b in range(p):
            pts = [(x, y) for x in range(p) for y in range(p)
                   if y * y % p == (x ** 3 + b) % p]
            for x1, y1 in pts:
                for x2, y2 in pts:
                    if x1 == x2:
                        continue
                    lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
                    x3 = (lam * lam - x1 - x2) % p
                    checks += 1
                    if semaev_s3(p, b, x1, x2, x3) != 0:
                        viol += 1
        per_prime[p] = checks - c0
    ok = viol == 0 and checks > 0
    print(f"checks={checks} violations={viol} per_prime={per_prime}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        {"ok": ok, "checks": checks, "violations": viol,
         "primes": [5, 7, 11, 13, 17, 19, 23, 29, 31],
         "per_prime": per_prime}))

if __name__ == "__main__":
    main()
