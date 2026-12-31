#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for ECDLP.R1114.H1.

Checks:
1. Exhaustive small-parameter arithmetic check of the Lean deduction
   M <= 4*d and r-1 <= 2*c*M ==> r-1 <= 8*c*d and r-1 <= 8*c*W (W >= d).
2. On certified prime-order curves E/F_p: y^2=x^3+a*x+b for p in
   {101,257,509,1009}, certifies #E(F_p) is prime r, finds a generator P,
   enumerates the M=(r-1)/2 distinct x-coordinates of <P>\\{O}, interpolates
   the canonical scalar function n_x=min(n,r-n) in F_p[x] by Lagrange
   interpolation, verifies 100% evaluation accuracy, and checks the H1
   arithmetic inequalities with c=1.
Final stdout line: ECDLP_RESULT_JSON: {"ok": true, ...}.
"""
import json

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

def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, a, p)
        B = ec_add(B, B, a, p)
        k >>= 1
    return R

def point_count(a, b, p):
    # #E = p + 1 + sum_x legendre(x^3+a*x+b)
    total = p + 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        leg = pow(rhs, exp, p)
        if leg == 1:
            total += 1
        elif leg == p - 1:
            total -= 1
    return total

def find_curve(p):
    a = 1
    for b in range(1, p):
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        N = point_count(a, b, p)
        if is_prime(N):
            # find a point
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                if rhs == 0:
                    P = (x, 0)
                    break
                leg = pow(rhs, (p - 1) // 2, p)
                if leg == 1:
                    # sqrt via Tonelli-Shanks is unnecessary: search y directly
                    found = None
                    for y in range(p):
                        if (y * y) % p == rhs:
                            found = y
                            break
                    P = (x, found)
                    break
            if ec_mul(N, P, a, p) is not None:
                continue  # should not happen if order divides N; guard
            return a, b, N, P
    raise RuntimeError("no prime-order curve found")

def lagrange_poly(pts, p):
    """Return coefficient list c[0..M-1] of degree <= M-1 interpolant.

    O(M^2): build P(x)=prod_j (x-x_j), then for each i divide P by
    (x-x_i) by synthetic division and add y_i * Q_i(x) / P'(x_i).
    """
    M = len(pts)
    P = [1]
    for xj, _ in pts:
        nxt = [0] * (len(P) + 1)
        for k, c in enumerate(P):
            nxt[k] = (nxt[k] - c * xj) % p
            nxt[k + 1] = (nxt[k + 1] + c) % p
        P = nxt
    coeffs = [0] * M
    for i, (xi, yi) in enumerate(pts):
        # Synthetic division P(x)/(x-xi), ascending coefficients.
        q = [0] * M
        q[M - 1] = P[M]
        for k in range(M - 1, 0, -1):
            q[k - 1] = (P[k] + xi * q[k]) % p
        # derivative P'(xi) = prod_{j != i} (xi - xj)
        den = 1
        for j, (xj, _) in enumerate(pts):
            if j != i:
                den = den * ((xi - xj) % p) % p
        scale = yi * pow(den, p - 2, p) % p
        for k in range(M):
            coeffs[k] = (coeffs[k] + scale * q[k]) % p
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs

def eval_poly(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc

def arithmetic_check():
    tested = 0
    for c in range(0, 7):
        for d in range(0, 7):
            for M in range(0, 4 * d + 1):
                for r in range(0, 20):
                    if r - 1 <= 2 * c * M:
                        if not (r - 1 <= 8 * c * d):
                            return False, tested
                        for W in range(d, d + 4):
                            if not (r - 1 <= 8 * c * W):
                                return False, tested
                        tested += 1
    return True, tested

def main():
    ok_arith, tested = arithmetic_check()
    rows = []
    all_ok = ok_arith
    for p in (101, 257, 509, 1009):
        a, b, r, P = find_curve(p)
        # enumerate <P>, collect one representative per x-coordinate
        xmap = {}
        Q = None
        for n in range(r):
            if Q is not None:
                x, _ = Q
                ncan = min(n, r - n)
                if x in xmap:
                    assert xmap[x] == ncan
                else:
                    xmap[x] = ncan
            Q = ec_add(Q, P, a, p)
        assert Q is None
        M = len(xmap)
        assert M == (r - 1) // 2
        pts = sorted(xmap.items())
        coeffs = lagrange_poly(pts, p)
        d = len(coeffs) - 1
        correct = sum(1 for x, y in pts if eval_poly(coeffs, x, p) == y % p)
        c = 1
        h1_prem = (M <= 4 * d) and (r - 1 <= 2 * c * M)
        h1_conc = (r - 1 <= 8 * c * d)
        dense_ok = all(r - 1 <= 8 * c * W for W in range(d, d + 3))
        row = {
            "p": p, "a": a, "b": b, "r": r, "M": M, "interp_degree": d,
            "eval_correct": correct, "eval_total": M,
            "premises": h1_prem, "conclusion": h1_conc,
            "dense_ok": dense_ok,
        }
        rows.append(row)
        if not (correct == M and h1_prem and h1_conc and dense_ok):
            all_ok = False
    out = {"ok": all_ok, "arithmetic_triples_tested": tested, "curves": rows}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))

if __name__ == "__main__":
    main()
