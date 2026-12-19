#!/usr/bin/env python3
"""Fresh deterministic stdlib-only producer for T-2198.

Scans all primes p in [20001, 50000] and fold orders A in [2, 50] via the exact
F_p polynomial root-GCD criterion:
    deg gcd_{F_p[X]}(X^A - 1, (X + 1)^A - (-1)^A) > 2 * [3 | A],
certifies F_p fields, primitive A-th roots g, mu_A group properties, close2 and
close3 pairs (separating universal zero-resultant pairs from extra pairs), and
computes exact integer resultants Res(Phi_A, f_{a,b}) with both Bareiss norm
determinant and Sylvester determinant cross-checks.

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
from pathlib import Path

P_MIN = 20001
P_MAX = 50000
A_MIN = 2
A_MAX = 50


def is_prime_det(n: int) -> bool:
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


def sieve_primes(lo: int, hi: int) -> list[int]:
    is_p = bytearray(b"\x01") * (hi + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(hi) + 1):
        if is_p[i]:
            step_len = ((hi - i * i) // i) + 1
            is_p[i * i : hi + 1 : i] = b"\x00" * step_len
    return [p for p in range(max(2, lo), hi + 1) if is_p[p]]


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def ord_mod(p: int, A: int) -> int:
    if math.gcd(p, A) != 1:
        raise ValueError(f"gcd({p}, {A}) != 1")
    k = 1
    cur = p % A
    while cur != 1:
        cur = (cur * p) % A
        k += 1
    return k


def fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    """Exact polynomial GCD in F_p[X] (low-to-high coefficient lists)."""
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    while b:
        db = len(b) - 1
        inv_lb = pow(b[-1], -1, p)
        while len(a) - 1 >= db:
            top = a.pop()
            if top:
                coef = (top * inv_lb) % p
                shift = len(a) - db
                for i in range(db):
                    a[shift + i] = (a[shift + i] - coef * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
        a, b = b, a
    return a


def root_gcd_deg_fp(A: int, p: int, r0_int: list[int]) -> int:
    """Compute deg gcd_{F_p[X]}(X^A - 1, (X + 1)^A - (-1)^A).

    Since P(X) = X^A - 1 and Q(X) = (X + 1)^A - (-1)^A are both monic of degree A,
    gcd(P, Q) = gcd(P, Q - P) identically over F_p[X], where r0_int = Q - P in Z[X].
    """
    P = [0] * (A + 1)
    P[0] = p - 1
    P[A] = 1
    R0 = [c % p for c in r0_int]
    g = fp_poly_gcd(P, R0, p)
    return len(g) - 1


def ipoly_trim(a: list[int]) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def ipoly_div_exact(a: list[int], b: list[int]) -> list[int]:
    assert b[-1] == 1
    a = list(a)
    db = len(b) - 1
    q = [0] * max(0, len(a) - db)
    for shift in range(len(a) - 1 - db, -1, -1):
        c = a[shift + db]
        if c:
            q[shift] = c
            for i in range(db + 1):
                a[shift + i] -= c * b[i]
    if any(a):
        raise ValueError("Non-exact integer polynomial division")
    return ipoly_trim(q)


def ipoly_mod_monic(a: list[int], m: list[int]) -> list[int]:
    assert m[-1] == 1
    a = list(a)
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        c = a.pop()
        if c:
            shift = len(a) - dm
            for i in range(dm):
                a[shift + i] -= c * m[i]
    return ipoly_trim(a)


def cyclotomic_poly(n: int, cache: dict[int, list[int]] = {}) -> list[int]:
    if n in cache:
        return cache[n]
    poly = [0] * (n + 1)
    poly[0] = -1
    poly[n] = 1
    for d in range(1, n):
        if n % d == 0:
            poly = ipoly_div_exact(poly, cyclotomic_poly(d, cache))
    cache[n] = poly
    return poly


def f_ab_poly(a: int, b: int) -> list[int]:
    """f_{a,b}(X) = X^b (X^a + 1) + 1 = X^{a+b} + X^b + 1 in Z[X]."""
    poly = [0] * (a + b + 1)
    poly[0] += 1
    poly[b] += 1
    poly[a + b] += 1
    return ipoly_trim(poly)


def bareiss_det(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    M = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pk = M[k][k]
        for i in range(k + 1, n):
            mik = M[i][k]
            row_i = M[i]
            row_k = M[k]
            for j in range(k + 1, n):
                num = row_i[j] * pk - mik * row_k[j]
                assert num % prev == 0
                row_i[j] = num // prev
            row_i[k] = 0
        prev = pk
    return sign * M[n - 1][n - 1]


def resultant_norm(phi: list[int], f: list[int]) -> int:
    """Exact Res(phi, f) as norm det of multiplication by f mod phi (monic phi)."""
    assert phi[-1] == 1
    d = len(phi) - 1
    r = ipoly_mod_monic(f, phi)
    cols: list[list[int]] = []
    cur = list(r) + [0] * (d - len(r))
    for j in range(d):
        cols.append(cur)
        if j + 1 < d:
            nxt = [0] + cur
            top = nxt.pop()
            if top:
                for i in range(d):
                    nxt[i] -= top * phi[i]
            cur = nxt
    mat = [[cols[j][i] for j in range(d)] for i in range(d)]
    return bareiss_det(mat)


def resultant_sylvester(p_poly: list[int], q_poly: list[int]) -> int:
    """Exact Res(p, q) via Sylvester matrix determinant (cross-check)."""
    p_poly = ipoly_trim(list(p_poly))
    q_poly = ipoly_trim(list(q_poly))
    dp, dq = len(p_poly) - 1, len(q_poly) - 1
    if dp < 0 or dq < 0:
        return 0
    if dp == 0:
        return p_poly[0] ** dq
    if dq == 0:
        return q_poly[0] ** dp
    n = dp + dq
    mat = [[0] * n for _ in range(n)]
    pr = p_poly[::-1]
    qr = q_poly[::-1]
    for i in range(dq):
        for j in range(dp + 1):
            mat[i][i + j] = pr[j]
    for i in range(dp):
        for j in range(dq + 1):
            mat[dq + i][i + j] = qr[j]
    return bareiss_det(mat)


def vp_exact(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def eval_poly_fp(poly: list[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % p
    return acc


def find_smallest_primitive_A_root(A: int, p: int) -> int:
    assert (p - 1) % A == 0
    q_primes = list(factorize(A).keys())
    for x in range(2, p):
        if pow(x, A, p) == 1 and all(pow(x, A // q, p) != 1 for q in q_primes):
            return x
    raise RuntimeError(f"No primitive {A}-th root mod {p}")


def build_dataset() -> dict:
    primes = sieve_primes(P_MIN, P_MAX)
    orders = list(range(A_MIN, A_MAX + 1))

    # Precompute Q_A(X) - P_A(X) = ((X+1)^A - (-1)^A) - (X^A - 1) in Z[X]
    r0_table: dict[int, list[int]] = {}
    for A in orders:
        r0 = [math.comb(A, k) for k in range(A)]
        r0[0] = r0[0] - ((-1) ** A) + 1
        r0_table[A] = r0

    per_order: dict[str, list[int]] = {str(A): [] for A in orders}
    raw_exc: list[tuple[int, int, int]] = []

    for A in orders:
        thr = 2 if (A % 3 == 0) else 0
        r0_int = r0_table[A]
        for p in primes:
            dg = root_gcd_deg_fp(A, p, r0_int)
            if dg > thr:
                raw_exc.append((A, p, dg))
                per_order[str(A)].append(p)

    exc_primes = sorted({p for _, p, _ in raw_exc})
    exc_prime_set = set(exc_primes)
    clean_primes = [p for p in primes if p not in exc_prime_set]

    exception_cells = []
    extra_pairs = []
    universal_pairs = []
    orders_by_prime: dict[int, list[int]] = {p: [] for p in exc_primes}

    for A, p, dg in raw_exc:
        assert is_prime_det(p)
        assert p % A != 0
        d = ord_mod(p, A)
        assert d == 1 and (p - 1) % A == 0
        orders_by_prime[p].append(A)

        phi = cyclotomic_poly(A)
        g = find_smallest_primitive_A_root(A, p)
        assert eval_poly_fp(phi, g, p) == 0

        mu = [pow(g, k, p) for k in range(A)]
        mu_set = set(mu)
        assert len(mu_set) == A
        # Certify closure, inverses, and (-1 in mu_A) iff 2|A
        for x in mu:
            assert pow(x, p - 2, p) in mu_set
            for y in mu:
                assert (x * y) % p in mu_set
        assert (((p - 1) in mu_set) == (A % 2 == 0))

        c2 = [a for a in range(A) if (mu[a] + 1) % p == 0]
        assert len(c2) == (1 if A % 2 == 0 else 0)

        c3 = [
            (a, b)
            for a in range(A)
            for b in range(A)
            if (mu[(a + b) % A] + mu[b] + 1) % p == 0
        ]
        assert len(c3) == dg

        univ_set = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if (A % 3 == 0) else set()
        assert univ_set.issubset(set(c3))

        cell_univ = sorted(univ_set)
        cell_extra = [pair for pair in c3 if pair not in univ_set]
        assert len(cell_extra) > 0

        max_vp = 0
        max_dg = 0

        for a, b in cell_univ:
            fab = f_ab_poly(a, b)
            R_norm = resultant_norm(phi, fab)
            R_sylv = resultant_sylvester(phi, fab)
            assert R_norm == 0 and R_sylv == 0
            dg_phi = len(fp_poly_gcd([c % p for c in phi], [c % p for c in fab], p)) - 1
            assert dg_phi == len(phi) - 1
            universal_pairs.append({
                "A": A, "p": p, "a": a, "b": b,
                "resultant": 0, "deg_gcd": dg_phi,
            })

        for a, b in cell_extra:
            fab = f_ab_poly(a, b)
            R_norm = resultant_norm(phi, fab)
            R_sylv = resultant_sylvester(phi, fab)
            assert R_norm == R_sylv and R_norm != 0
            assert R_norm % p == 0
            v = vp_exact(R_norm, p)
            dg_phi = len(fp_poly_gcd([c % p for c in phi], [c % p for c in fab], p)) - 1
            max_vp = max(max_vp, v)
            max_dg = max(max_dg, dg_phi)
            extra_pairs.append({
                "A": A, "p": p, "a": a, "b": b,
                "resultant": R_norm,
                "vp": v,
                "deg_gcd": dg_phi,
                "law_equal": (v == dg_phi),
                "over_lift": (v > dg_phi),
            })

        exception_cells.append({
            "A": A,
            "p": p,
            "d": d,
            "split_quotient": (p - 1) // A,
            "gcd_deg": dg,
            "phi_A": len(phi) - 1,
            "g": g,
            "c2_count": len(c2),
            "c2_indices": c2,
            "c3_count": len(c3),
            "univ_count": len(cell_univ),
            "extra_count": len(cell_extra),
            "univ_pairs": [list(pair) for pair in cell_univ],
            "max_vp": max_vp,
            "max_dg": max_dg,
        })

    split_witnesses = []
    for p in exc_primes:
        ords = sorted(orders_by_prime[p])
        wA = ords[0]
        assert all((p - 1) % A == 0 for A in ords)
        split_witnesses.append({
            "p": p,
            "orders": ords,
            "witness_A": wA,
            "quotient": (p - 1) // wA,
            "divides_p_minus_1": True,
        })

    return {
        "task": "T-2198",
        "range": {
            "p_min": P_MIN,
            "p_max": P_MAX,
            "A_min": A_MIN,
            "A_max": A_MAX,
            "primes_count": len(primes),
            "orders_count": len(orders),
            "cells_total": len(primes) * len(orders),
        },
        "per_order": per_order,
        "exception_cells": exception_cells,
        "exception_primes": exc_primes,
        "split_witnesses": split_witnesses,
        "universal_pairs": universal_pairs,
        "extra_pairs": extra_pairs,
        "clean_primes": clean_primes,
    }


def main() -> None:
    out_path = Path(__file__).resolve().parent / "t2198_rows.json"
    data = build_dataset()
    out_path.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(
        f"Wrote {out_path.name} ({out_path.stat().st_size} bytes): "
        f"{data['range']['primes_count']} primes, {data['range']['cells_total']} cells, "
        f"{len(data['exception_cells'])} exception cells, {len(data['exception_primes'])} exception primes, "
        f"{len(data['clean_primes'])} clean primes, {len(data['universal_pairs'])} univ + "
        f"{len(data['extra_pairs'])} extra close3 pairs."
    )


if __name__ == "__main__":
    main()
