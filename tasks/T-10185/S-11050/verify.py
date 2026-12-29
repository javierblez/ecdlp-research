#!/usr/bin/env python3
"""Fresh verifier for the 3-sparsity / degree-growth theorem for E_b: y^2=x^3+b.

Let psi_n be the nth division polynomial and write psi_n = y^{eps(n)} p_n, where
eps(n)=1 if n is even and 0 if n is odd, and p_n is a polynomial in x with
rational coefficients (p_n = psi_n for odd n, p_n = psi_n/(2y) for even n).
Using the standard recurrences:
  psi_{2m+1} = psi_{m+2} psi_m^3 - psi_{m-1} psi_{m+1}^3
  psi_{2m}   = (psi_m/(2y)) * (psi_{m+2} psi_{m-1}^2 - psi_{m-2} psi_{m+1}^2)
one obtains the closed recurrences in the p_n:
  p_{2m+1} = p_{m+2} p_m^3 - p_{m-1} p_{m+1}^3
  p_{2m}   = p_m * (p_{m+2} p_{m-1}^2 - p_{m-2} p_{m+1}^2) / 2
This script checks, for every n>=1 and b in BS:
  (a) p_n has all exponents congruent to e(n) mod 3, e(n)=1 iff 3|n else 0;
  (b) deg_x(psi_n^2) = n^2-1;
  (b2) psi_n^2 = x^{2 e(n)} Q_n(x^3) with deg Q_n = floor((n^2-1)/3).
Run: python3 verify.py [LIMIT] [B...]
Final stdout line: ECDLP_RESULT_JSON: {...}
"""
import json
import sys

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 40
BS = [int(v) for v in sys.argv[2:]] or [1]


def pmul(A, B):
    out = {}
    for i, ci in A.items():
        for j, cj in B.items():
            k = i + j
            out[k] = out.get(k, 0) + ci * cj
    return {k: v for k, v in out.items() if v != 0}


def padd(A, B):
    out = dict(A)
    for k, v in B.items():
        out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}


def pneg(A):
    return {k: -v for k, v in A.items()}


def ppow(A, n):
    R = {0: 1}
    for _ in range(n):
        R = pmul(R, A)
    return R


def compute(b, limit):
    # p_n normalized as above: p1=1, p2=psi_2/(2y)=1, p3=psi_3, p4=psi_4/(2y)
    P = {1: {0: 1}, 2: {0: 1}, 3: {4: 3, 1: 12 * b},
         4: {6: 2, 3: 20 * b, 0: -8 * b * b}}

    def get(n):
        if n in P:
            return P[n]
        if n % 2 == 1:
            m = (n - 1) // 2
            t1 = pmul(pmul(get(m + 2), ppow(get(m), 3)), get(m)) if False else None
            t1 = pmul(get(m + 2), ppow(get(m), 3))
            t2 = pmul(get(m - 1), ppow(get(m + 1), 3))
            v = padd(t1, pneg(t2))
        else:
            m = n // 2
            C = padd(pmul(get(m + 2), ppow(get(m - 1), 2)),
                     pneg(pmul(get(m - 2), ppow(get(m + 1), 2))))
            v = {k: val // 2 for k, val in pmul(get(m), C).items()}
        P[n] = v
        return v

    for n in range(1, limit + 1):
        get(n)
    return P


def main():
    ok = True
    checked = 0
    max_n = 0
    for b in BS:
        P = compute(b, LIMIT)
        for n in range(1, LIMIT + 1):
            p = P[n]
            e = 1 if n % 3 == 0 else 0
            res = {k % 3 for k in p}
            if len(res) != 1 or next(iter(res)) != e:
                ok = False
                print(f"FAIL sparsity b={b} n={n} residues={res} expected={e}")
            # psi_n^2 degree: for odd n deg p_n = (n^2-1)/2; for even n deg p_n = (n^2-4)/2
            dp = max(p) if p else 0
            eps = 1 if n % 2 == 0 else 0
            deg_sq = 3 * eps + 2 * dp
            if deg_sq != n * n - 1:
                ok = False
                print(f"FAIL degree b={b} n={n} deg_sq={deg_sq} expected={n*n-1}")
            # psi_n^2 = (x^3+b)^eps * p_n^2, all exponents should be 2e mod 3
            p2 = pmul(p, p)
            sq = p2
            for _ in range(eps):
                sq = padd(pmul(sq, {3: 1}), pmul(sq, {0: b}))
            res2 = {k % 3 for k in sq}
            if len(res2) != 1 or next(iter(res2)) != (2 * e) % 3:
                ok = False
                print(f"FAIL psi^2 residue b={b} n={n} res={res2} expected={(2*e)%3}")
            dq = (max(sq) - (2 * e)) // 3
            expected_dq = (n * n - 1) // 3
            if dq != expected_dq:
                ok = False
                print(f"FAIL compressed degree b={b} n={n} dq={dq} expected={expected_dq}")
            checked += 1
            max_n = n
    print(f"checked n=1..{max_n}, b in {BS}, ok={ok}")
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": ok, "n_max": max_n, "b": BS,
        "e_rule": "e(n)=1 iff 3|n else 0",
        "degree_formula": "deg_x(psi_n^2)=n^2-1",
        "compressed_degree": "deg Q_n=floor((n^2-1)/3)",
    }))


if __name__ == "__main__":
    main()