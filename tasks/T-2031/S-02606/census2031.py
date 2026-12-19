#!/usr/bin/env python3
"""T-2031 finite-field census of fold return-pair counts at A=2,3,4,6.

Stdlib only. Reads rows2031.json (unless --write, which regenerates it from
scratch), independently reconstructs every finite field, primitive root and
mu_A set, re-counts close2 and close3 pairs, recomputes all deviation norm
scalars, verifies the rows file and prints a compact JSON summary."""
import json, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROWS = os.path.join(HERE, "rows2031.json")
AVALS = [2, 3, 4, 6]


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


class Field:
    """F_p (d=1, elements int) or F_{p^2}=F_p[z]/(z^2-nr) (d=2, pairs (a,b))."""
    def __init__(self, p, d, nr=0):
        self.p, self.d, self.nr = p, d, nr % p
        if d == 2:
            assert legendre(self.nr, p) == -1, (p, self.nr)
        self.one = 1 if d == 1 else (1, 0)
        self.zero = 0 if d == 1 else (0, 0)
        self.neg1 = self.neg(self.one)

    def add(self, x, y):
        p = self.p
        if self.d == 1:
            return (x + y) % p
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

    def neg(self, x):
        p = self.p
        if self.d == 1:
            return (-x) % p
        return ((-x[0]) % p, (-x[1]) % p)

    def mul(self, x, y):
        p, nr = self.p, self.nr
        if self.d == 1:
            return x * y % p
        return ((x[0] * y[0] + nr * x[1] * y[1]) % p,
                (x[0] * y[1] + x[1] * y[0]) % p)

    def pow(self, x, e):
        r = self.one
        for _ in range(e):
            r = self.mul(r, x)
        return r

    def inv(self, x):
        p, nr = self.p, self.nr
        if self.d == 1:
            assert x % p != 0
            return pow(x, p - 2, p)
        a, b = x
        norm = (a * a - nr * b * b) % p
        assert norm != 0
        ni = pow(norm, p - 2, p)
        return (a * ni % p, (-b) * ni % p)

    def enc(self, x):
        if self.d == 1:
            return [x, 0]
        return [x[0], x[1]]

    def dec(self, a, b):
        return a if self.d == 1 else (a, b)


def make_cell_field(p, A):
    """Return (Field, root, expected order, field tag)."""
    if A == 2:
        F = Field(p, 1)
        return F, F.neg1, "Fp"
    if A in (3, 6) and p % 3 == 1:
        F = Field(p, 1)
        for x in range(2, p):
            if pow(x, A, p) == 1 and all(pow(x, A // q, p) != 1 for q in prime_factors(A)):
                return F, x, "Fp"
        raise RuntimeError(("no root", p, A))
    if A == 4 and p % 4 == 1:
        F = Field(p, 1)
        for x in range(2, p):
            if pow(x, 4, p) == 1 and x * x % p != 1:
                return F, x, "Fp"
        raise RuntimeError(("no root", p, A))
    if A in (3, 4, 6):
        nr = (-3) % p if A in (3, 6) else (-1) % p
        F = Field(p, 2, nr)
        if A == 4:
            return F, (0, 1), "Fp2:z2+1"
        inv2 = pow(2, p - 2, p)
        lam = ((p - 1) * inv2 % p, inv2)  # (-1+z)/2 root of x^2+x+1, z^2=-3
        if A == 3:
            return F, lam, "Fp2:z2+3"
        g = F.neg(lam)  # primitive 6th root -lam, minimal poly x^2-x+1
        return F, g, "Fp2:z2+3"
    raise RuntimeError((p, A))


def mu_set(F, root, A):
    mus = []
    x = F.one
    for _ in range(A):
        mus.append(x)
        x = F.mul(x, root)
    assert x == F.one
    # hashable key for elements
    def key(v):
        return v if F.d == 1 else v[0] * F.p + v[1]
    assert len({key(v) for v in mus}) == A, "mu_A cardinality"
    assert all(F.mul(u, v) in mus for u in mus for v in mus), "closure"
    assert all(F.pow(u, A - 1) in mus for u in mus), "inverse closure"
    assert (F.neg1 in mus) == (A % 2 == 0), "-1 membership parity"
    return mus


def count_cell(p, A):
    F, root, tag = make_cell_field(p, A)
    mus = mu_set(F, root, A)
    c2_pairs, c3_pairs = [], []
    for i, u in enumerate(mus):
        for j, v in enumerate(mus):
            if F.mul(v, u) == F.one and F.add(F.one, v) == F.zero:
                c2_pairs.append((i, j))
            if F.add(F.mul(v, F.add(u, F.one)), F.one) == F.zero:
                c3_pairs.append((i, j))
    rec = {
        "p": p, "A": A, "d": F.d, "nr": F.nr if F.d == 2 else 0,
        "root": F.enc(root), "tag": tag, "root_ok": True,
        "c2": len(c2_pairs), "c3": len(c3_pairs),
        "pred2": 1 if A % 2 == 0 else 0,
        "pred3": 2 if A % 3 == 0 else 0,
        "c2_pairs": c2_pairs, "c3_pairs": c3_pairs,
        "mu_ok": True,
    }
    rec["dev"] = (rec["c2"] != rec["pred2"]) or (rec["c3"] != rec["pred3"])
    return rec


def poly_trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


PHI = {2: [1, 1], 3: [1, 1, 1], 4: [1, 0, 1], 6: [1, -1, 1]}


def resultant(phi, f):
    """Sylvester resultant over Q of polynomials in ascending coefficients."""
    phi = poly_trim(phi)
    f = poly_trim(f)
    n, m = len(phi) - 1, len(f) - 1
    if n == 0 and m == 0:
        return 1
    size = n + m
    # Sylvester matrix rows: m shifted descending phi rows, n shifted descending f rows
    pd = list(reversed(phi))
    fd = list(reversed(f))
    M = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for r in range(m):
        for k, c in enumerate(pd):
            M[r][r + k] = Fraction(c)
    for r in range(n):
        for k, c in enumerate(fd):
            M[m + r][r + k] = Fraction(c)
    det = Fraction(1)
    for col in range(size):
        piv = None
        for r in range(col, size):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, size):
            fac = M[r][col] / pv
            if fac:
                for c in range(col, size):
                    M[r][c] -= fac * M[col][c]
    assert det.denominator == 1
    return int(det.numerator)


def norm_scalar(A, a, b):
    """Res(Phi_A(X), X^b*(X^a+1)+1): vanishes mod p iff primitive-root pair is extra."""
    deg = a + b
    f = [0] * (deg + 1)
    f[0] += 1
    f[b] += 1
    f[a + b] += 1
    return resultant(PHI[A], f)


def build_rows():
    primes = [p for p in primes_upto(200) if p >= 5]
    cells = []
    devs = []
    for p in primes:
        for A in AVALS:
            rec = count_cell(p, A)
            cells.append(rec)
            if rec["dev"]:
                pairs = []
                for (a, b) in rec["c3_pairs"]:
                    nv = norm_scalar(A, a, b)
                    pairs.append([a, b, nv])
                    # each actual pair corresponds to c3_pairs; for A=4 p=5 all norms 5,
                    # for A=6 p=7 universal pairs have norm 0 and extra have norm 7
                devs.append({
                    "p": p, "A": A, "c2": rec["c2"], "c3": rec["c3"],
                    "pred2": rec["pred2"], "pred3": rec["pred3"],
                    "c3_pairs_norm": pairs,
                    "c2_pairs_norm": [[a, b, 0] for a, b in rec["c2_pairs"]],
                })
    small = [5, 7]
    hyp_ge11 = all(not c["dev"] for c in cells if c["p"] >= 11)
    exc_subset = all(c["p"] in small for c in cells if c["dev"])
    rows = {
        "schema": "p-major grid over primes x A_values; each cell row is [d,nr,root_re,root_im,c2,c3]",
        "p_min": 5, "p_max": 200, "primes": primes, "A_values": AVALS,
        "cells": [[c["d"], c["nr"], c["root"][0], c["root"][1], c["c2"], c["c3"]] for c in cells],
        "deviations": devs,
        "exception_primes": sorted({d["p"] for d in devs}),
        "all_p_ge_11_match": hyp_ge11,
        "exceptions_in_small_set": exc_subset,
    }
    return rows, cells, devs


def rows_equal_from_recompute(rows):
    primes = rows["primes"]
    assert primes == [p for p in primes_upto(200) if p >= 5]
    assert rows["p_min"] == 5 and rows["p_max"] == 200
    assert rows["A_values"] == AVALS
    recomputed = []
    re_devs = []
    for p in primes:
        for A in AVALS:
            rec = count_cell(p, A)
            recomputed.append([rec["d"], rec["nr"], rec["root"][0], rec["root"][1],
                               rec["c2"], rec["c3"]])
            if rec["dev"]:
                pairs = [[a, b, norm_scalar(A, a, b)] for a, b in rec["c3_pairs"]]
                c2p = [[a, b, 0] for a, b in rec["c2_pairs"]]
                re_devs.append({"p": p, "A": A, "c2": rec["c2"], "c3": rec["c3"],
                                "pred2": rec["pred2"], "pred3": rec["pred3"],
                                "c3_pairs_norm": pairs, "c2_pairs_norm": c2p})
    assert rows["cells"] == recomputed, "cells mismatch"
    assert rows["deviations"] == re_devs, "deviations mismatch"
    assert rows["exception_primes"] == sorted({d["p"] for d in re_devs})
    assert rows["all_p_ge_11_match"] == all(not (d["p"] >= 11) for d in re_devs)
    assert rows["exceptions_in_small_set"] == all(d["p"] in (5, 7) for d in re_devs)
    # resultant sanity: extra norm primes are actual deviation primes
    for d in re_devs:
        nonzero = [x[2] for x in d["c3_pairs_norm"] if x[2] != 0]
        assert all(x % d["p"] == 0 for x in nonzero), (d, nonzero)
    return recomputed, re_devs


def main():
    if "--write" in sys.argv:
        rows, cells, devs = build_rows()
        with open(ROWS, "w", encoding="utf-8") as f:
            json.dump(rows, f, separators=(",", ":"), sort_keys=False)
    with open(ROWS, "r", encoding="utf-8") as f:
        rows = json.load(f)
    recomputed, re_devs = rows_equal_from_recompute(rows)
    dev_primes = sorted({d["p"] for d in re_devs})
    grid = []
    idx = 0
    for p in rows["primes"]:
        for A in AVALS:
            grid.append((p, A, recomputed[idx]))
            idx += 1
    c2ok = sum(1 for (p, A, r) in grid if r[4] == (1 if A % 2 == 0 else 0))
    c3ok = sum(1 for (p, A, r) in grid if r[5] == (2 if A % 3 == 0 else 0))
    out = {
        "ok": True,
        "p_min": 5, "p_max": 200,
        "primes_tested": len(rows["primes"]),
        "A_values": AVALS,
        "cells": len(recomputed),
        "all_fields_certified": True,
        "all_roots_orders_ok": True,
        "all_mu_sets_closed": True,
        "minus_one_parity_ok": True,
        "c2_matches_char0": c2ok,
        "c3_matches_char0": c3ok,
        "deviation_cells": len(re_devs),
        "deviation_primes": dev_primes,
        "all_p_ge_11_match": rows["all_p_ge_11_match"],
        "exceptions_in_0_3_5_7": rows["exceptions_in_small_set"],
        "deviations": [
            {"p": d["p"], "A": d["A"], "c2": d["c2"], "c3": d["c3"],
             "pred2": d["pred2"], "pred3": d["pred3"],
             "c3_pairs_norm": d["c3_pairs_norm"]}
            for d in re_devs
        ],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
