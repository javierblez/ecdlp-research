#!/usr/bin/env python3
"""T-2049: finite-field exception census for fold orders A=8 and A=12, p in [5,200].

Deterministic stdlib-only script.  Writes rows_t2049.json (shipped rows) and
prints a compact ECDLP_RESULT_JSON line (< 6 KB) on the last line of stdout.
No third-party packages, no randomness, no walk simulation, no o(sqrt(r)) claim.
"""
import json
import os
import sys

OMS = (8, 12)
P_MIN, P_MAX = 5, 200
PHI = {8: [1, 0, 0, 0, 1], 12: [1, 0, -1, 0, 1]}  # Phi_8 = X^4+1, Phi_12 = X^4-X^2+1
UNIVERSAL = {8: [], 12: [(4, 4), (8, 8)]}  # exponent pairs (a,b) with resultant 0


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


PRIMES = [n for n in range(P_MIN, P_MAX + 1) if is_prime(n)]


class Field:
    """F_p (nr=None, elements (a,0)) or F_{p^2}=F_p[z]/(z^2-nr) (elements (a,b))."""

    def __init__(self, p, nr):
        self.p = p
        self.nr = nr
        self.zero = (0, 0)
        self.one = (1 % p, 0)
        self.minus_one = ((p - 1) % p, 0)

    def add(self, x, y):
        p = self.p
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

    def neg(self, x):
        p = self.p
        return ((-x[0]) % p, (-x[1]) % p)

    def mul(self, x, y):
        p = self.p
        a, b = x
        c, d = y
        if self.nr is None:
            return ((a * c) % p, 0)
        return ((a * c + self.nr * b * d) % p, (a * d + b * c) % p)

    def pow(self, x, e):
        r = self.one
        b = x
        while e > 0:
            if e & 1:
                r = self.mul(r, b)
            b = self.mul(b, b)
            e >>= 1
        return r

    def inv(self, x):
        p = self.p
        a, b = x
        if self.nr is None:
            if a % p == 0:
                raise ZeroDivisionError("zero has no inverse")
            return (pow(a, p - 2, p), 0)
        den = (a * a - self.nr * b * b) % p
        if den == 0:
            raise ZeroDivisionError("zero has no inverse")
        invden = pow(den, p - 2, p)
        return ((a * invden) % p, (-b * invden) % p)


def prime_factors(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs


def exact_order(F, g, A):
    """Return True iff g has exact multiplicative order A."""
    if F.pow(g, A) != F.one:
        return False
    for q in prime_factors(A):
        if F.pow(g, A // q) == F.one:
            return False
    return True


def make_field(A, p):
    if (p - 1) % A == 0:
        return Field(p, None), "Fp"
    if A == 8:
        if p % 4 == 3:
            nr = p - 1          # -1 is a nonresidue
        elif p % 8 == 5:
            nr = 2              # (2/p) = -1 for p = 5 mod 8
        else:
            raise AssertionError("unexpected residue for A=8")
    elif A == 12:
        if p % 3 == 2:
            nr = p - 3          # -3 is a nonresidue
        elif p % 4 == 3:
            nr = p - 1          # -1 is a nonresidue
        else:
            # fallback by explicit Legendre check
            nr = None
            for cand in range(2, p):
                if pow(cand, (p - 1) // 2, p) == p - 1:
                    nr = cand
                    break
            if nr is None:
                raise AssertionError("no nonresidue found")
    else:
        raise AssertionError("unsupported A")
    # certified nonresidue: Euler criterion equals -1
    assert pow(nr % p, (p - 1) // 2, p) == p - 1, (A, p, nr)
    return Field(p, nr), "Fp2"


def element_of_order(F, d):
    """Deterministic search for an explicit element of exact order d in F*."""
    if F.nr is None:
        p = F.p
        e = (p - 1) // d
        for x in range(2, p):
            cand = F.pow((x, 0), e)
            if exact_order(F, cand, d):
                return cand
        raise AssertionError("no element of order %d in F_%d" % (d, p))
    N = F.p * F.p - 1
    e = N // d
    for a in range(0, F.p):
        for b in range(0, F.p):
            if a == 0 and b == 0:
                continue
            cand = F.pow((a, b), e)
            if exact_order(F, cand, d):
                return cand
    raise AssertionError("no element of order %d in F_{%d^2}" % (d, F.p))


def build_root(F, A):
    """Return (g, i, w).  A=8: g of exact order 8.  A=12: g = i*w with ord(i)=4, ord(w)=3."""
    if A == 8:
        g = element_of_order(F, 8)
        assert exact_order(F, g, 8)
        return g, None, None
    if A == 12:
        i = element_of_order(F, 4)
        w = element_of_order(F, 3)
        assert exact_order(F, i, 4) and exact_order(F, w, 3)
        g = F.mul(i, w)
        assert exact_order(F, g, 12)
        assert exact_order(F, F.pow(i, 2), 2) or F.pow(i, 2) == F.minus_one
        return g, i, w
    raise AssertionError("unsupported A")


def build_mu(F, A, g):
    mu = []
    cur = F.one
    for _ in range(A):
        mu.append(cur)
        cur = F.mul(cur, g)
    # closure under multiplication and inverses, cardinality A, -1 iff 2|A
    assert len(set(mu)) == A
    assert cur == F.one
    mset = set(mu)
    assert F.one in mset
    closed_mul = True
    closed_inv = True
    for x in mu:
        if F.inv(x) not in mset:
            closed_inv = False
        for y in mu:
            if F.mul(x, y) not in mset:
                closed_mul = False
    assert closed_mul and closed_inv
    assert (F.minus_one in mset) == (A % 2 == 0)
    # every element's A-th power is 1 and the root has exact order A
    assert all(F.pow(x, A) == F.one for x in mu)
    assert exact_order(F, g, A)
    return mu, closed_mul, closed_inv


def count_pairs(F, A, mu):
    c2 = []
    c3 = []
    for a in range(A):
        u = mu[a]
        for b in range(A):
            v = mu[b]
            # close2: v*u = 1 and 1+v = 0
            if F.mul(v, u) == F.one and F.add(F.one, v) == F.zero:
                c2.append((a, b))
            # close3: u2*(u1+1) + 1 = 0
            if F.add(F.mul(v, F.add(u, F.one)), F.one) == F.zero:
                c3.append((a, b))
    return c2, c3


# ---------- exact integer resultants (stdlib, Bareiss determinant) ----------

def poly_mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def poly_mod(a, m):
    """Remainder of integer polynomial a divided by monic m (ascending coefficients)."""
    a = list(a)
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        coef = a[-1]
        shift = len(a) - 1 - dm
        if coef:
            for k in range(dm + 1):
                a[shift + k] -= coef * m[k]
        a.pop()
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def resultant_phi(A, a, b):
    """Res(Phi_A, X^b*(X^a+1)+1) = det of multiplication-by-f on Z[X]/(Phi_A)."""
    Phi = PHI[A]
    d = len(Phi) - 1
    f = [0] * (a + b + 1)
    f[0] = 1
    f[b] += 1
    f[a + b] += 1
    # columns: f * X^j mod Phi, j=0..d-1
    cols = []
    for j in range(d):
        fj = [0] * j + f
        rem = poly_mod(fj, Phi)
        rem += [0] * (d - len(rem))
        cols.append(rem[:d])
    M = [[cols[j][i] for j in range(d)] for i in range(d)]
    # Bareiss fraction-free determinant
    n = d
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = None
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    sw = r
                    break
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        pivot = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * pivot - M[i][k] * M[k][j]) // prev
        prev = pivot
    det = sign * M[n - 1][n - 1]
    return det


def prime_divisors(n):
    n = abs(n)
    out = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.add(n)
    return sorted(out)


def F_to_list(x):
    return [int(x[0]), int(x[1])]


def run_census():
    rows = []
    deviations = []
    c2_dev = []
    norm_tables = {}
    for A in OMS:
        norm_tables[A] = {}
        for a in range(A):
            for b in range(A):
                norm_tables[A][(a, b)] = resultant_phi(A, a, b)
    for p in PRIMES:
        for A in OMS:
            F, ftype = make_field(A, p)
            g, i, w = build_root(F, A)
            mu, closed_mul, closed_inv = build_mu(F, A, g)
            c2, c3 = count_pairs(F, A, mu)
            pred2 = 1 if A % 2 == 0 else 0
            pred3 = 2 if A % 3 == 0 else 0
            rows.append([p, A, ftype, 0 if F.nr is None else F.nr,
                         F_to_list(g),
                         None if i is None else F_to_list(i),
                         None if w is None else F_to_list(w),
                         len(c2), len(c3)])
            if len(c2) != pred2:
                c2_dev.append({"p": p, "A": A, "pred2": pred2, "c2": len(c2),
                               "pairs2": [list(x) for x in c2]})
            if len(c3) != pred3:
                p3 = []
                for (a, b) in c3:
                    p3.append([a, b, norm_tables[A][(a, b)]])
                deviations.append({"p": p, "A": A, "pred2": pred2, "pred3": pred3,
                                   "c2": len(c2), "c3": len(c3), "pairs3": p3})
    return rows, deviations, c2_dev, norm_tables


def main():
    outdir = os.path.dirname(os.path.abspath(__file__))
    if len(sys.argv) > 1:
        outdir = sys.argv[1]
    rows, deviations, c2_dev, norm_tables = run_census()

    with open(os.path.join(outdir, "rows_t2049.json"), "w", encoding="utf-8") as f:
        json.dump({"schema": "ecdlp.t2049.rows/1", "p_min": P_MIN, "p_max": P_MAX,
                   "A_values": list(OMS), "primes": len(PRIMES),
                   "cols": ["p", "A", "field", "nr", "g", "i", "w", "c2", "c3"],
                   "rows": rows}, f, separators=(",", ":"), sort_keys=True)

    # norm prime divisors across all ordered exponent pairs
    all_norm_primes = {}
    for A in OMS:
        s = set()
        for r in norm_tables[A].values():
            if r != 0:
                s.update(prime_divisors(r))
        all_norm_primes[A] = sorted(s)

    cells = len(rows)
    f_p = sum(1 for r in rows if r[2] == "Fp")
    f_p2 = sum(1 for r in rows if r[2] == "Fp2")
    c2_match = cells - len(c2_dev)
    c3_match = cells - len(deviations)
    counter = []
    for d in deviations:
        if d["p"] >= 11:
            counter.append({"p": d["p"], "A": d["A"], "pred3": d["pred3"],
                            "c3": d["c3"], "pairs3": d["pairs3"]})
    verdict = "refutes" if counter else "supports"
    p_ge_11_all = all(
        (r[8] == (0 if r[1] == 8 else 2)) for r in rows if r[0] >= 11)
    p_ge_19_all = all(
        (r[8] == (0 if r[1] == 8 else 2)) for r in rows if r[0] >= 19)

    # compact deviation summary for the final JSON: p,A,pred3,c3, pairs [[a,b,norm],...]
    dev_compact = []
    for d in sorted(deviations, key=lambda z: (z["p"], z["A"])):
        dev_compact.append([d["p"], d["A"], d["pred3"], d["c3"],
                            [[a, b, r] for (a, b, r) in d["pairs3"]]])

    result = {
        "ok": True,
        "p_min": P_MIN,
        "p_max": P_MAX,
        "primes_tested": len(PRIMES),
        "A_values": list(OMS),
        "cells": cells,
        "Fp_cells": f_p,
        "Fp2_cells": f_p2,
        "root_and_closure_ok": cells,
        "c2_matches_char0": c2_match,
        "c3_matches_char0": c3_match,
        "deviation_cells": len(deviations),
        "deviation_primes": sorted(set(d["p"] for d in deviations)),
        "H_verdict": verdict,
        "H_counterexamples": [[c["p"], c["A"], c["pred3"], c["c3"]] for c in counter],
        "p_ge_11_all_match": p_ge_11_all,
        "p_ge_19_all_match": p_ge_19_all,
        "norm_primes_all": {str(A): all_norm_primes[A] for A in OMS},
        "norm_primes_in_5_200": {str(A): [q for q in all_norm_primes[A] if P_MIN <= q <= P_MAX] for A in OMS},
        "resultant_zero_pairs": {str(A): [list(x) for x in UNIVERSAL[A]] for A in OMS},
        "c3_deviations": dev_compact,
        "c2_deviations": [[d["p"], d["A"], d["pred2"], d["c2"]] for d in c2_dev],
        "no_sub_sqrt_claim": True,
    }
    print("T-2049 census complete: %d cells, %d Fp, %d Fp2, %d c3 deviations, %d c2 deviations, H %s"
          % (cells, f_p, f_p2, len(deviations), len(c2_dev), verdict))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
