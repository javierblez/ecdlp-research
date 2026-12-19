#!/usr/bin/env python3
"""Fresh deterministic stdlib-only producer for T-2208.

Extends the degrees 7-10 non-split over-lift census to all A in [3, 300] and
primes p in [5, 300] with p not dividing A and d = ord_A(p) in {7, 8, 9, 10}.
Certifies Rabin degree-d irreducible moduli, explicit primitive A-th roots g,
mu_A powers/inverses/closure and (-1 in mu_A) iff 2|A, enumerates close2/close3
pairs, separates universal zero-resultant pairs, verifies Frobenius closure,
Hensel-lifts roots to g2 mod p^2 for all 110 exception cells, verifies direct
F_p polynomial gcd degrees and local lift flags for all 963 extra pairs,
computes exact integer resultants (Bareiss norm det + CRT cross-check) for
the 6 over-lift pairs at (300, 11) and base cell (60, 11), and builds the
complete U_300 orbit catalog for (300, 11).

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
from pathlib import Path

A_MIN, A_MAX = 3, 300
P_MIN, P_MAX = 5, 300
DEGREES = (7, 8, 9, 10)
STATED_300_11_OVER = [
    (50, 155), (95, 50), (145, 250), (155, 95), (205, 145), (250, 205),
]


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
    assert math.gcd(p, A) == 1
    k = 1
    cur = p % A
    while cur != 1:
        cur = (cur * p) % A
        k += 1
    return k


# ---------- F_p[X] polynomial arithmetic (low-to-high) ----------

def p_trim(a: list[int]) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def p_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return p_trim(out)


def p_mod(a: list[int], m: list[int], p: int) -> list[int]:
    a = list(a)
    dm = len(m) - 1
    inv_lm = 1 if m[-1] == 1 else pow(m[-1], -1, p)
    while len(a) - 1 >= dm:
        top = a.pop()
        if top:
            c = top if inv_lm == 1 else (top * inv_lm) % p
            sh = len(a) - dm
            for i in range(dm):
                a[sh + i] = (a[sh + i] - c * m[i]) % p
    return p_trim(a)


def p_mul_mod(a: list[int], b: list[int], m: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return p_mod([c % p for c in res], m, p)


def p_pow_mod(base: list[int], exp: int, m: list[int], p: int) -> list[int]:
    res = [1]
    b = p_mod(base, m, p)
    while exp > 0:
        if exp & 1:
            res = p_mul_mod(res, b, m, p)
        exp >>= 1
        if exp:
            b = p_mul_mod(b, b, m, p)
    return res


def fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = p_trim([c % p for c in a])
    b = p_trim([c % p for c in b])
    while b:
        a, b = b, p_mod(a, b, p)
    return a


def is_irred_rabin(h: list[int], p: int) -> bool:
    d = len(h) - 1
    if d < 1 or h[-1] != 1:
        return False
    cur = [0, 1]
    pows = [cur]
    for _ in range(d):
        cur = p_pow_mod(cur, p, h, p)
        pows.append(cur)
    if pows[d] != [0, 1]:
        return False
    for q in factorize(d):
        diff = p_sub(pows[d // q], [0, 1], p)
        if len(fp_poly_gcd(diff, h, p)) > 1:
            return False
    return True


def find_irred_rabin(p: int, d: int) -> list[int]:
    for c0 in range(1, p):
        h = [0] * (d + 1)
        h[d] = 1
        h[0] = c0
        if is_irred_rabin(h, p):
            return h
    for c1 in range(1, p):
        for c0 in range(1, p):
            h = [0] * (d + 1)
            h[d] = 1
            h[1] = c1
            h[0] = c0
            if is_irred_rabin(h, p):
                return h
    for c2 in range(1, p):
        for c1 in range(p):
            for c0 in range(1, p):
                h = [0] * (d + 1)
                h[d] = 1
                h[2] = c2
                h[1] = c1
                h[0] = c0
                if is_irred_rabin(h, p):
                    return h
    raise RuntimeError(f"No irreducible found for p={p}, d={d}")


# ---------- Fixed-length arithmetic in (Z/mZ)[X]/(h(X)) ----------

def r_mul_mod(a: tuple[int, ...], b: tuple[int, ...], h: list[int], mod: int, d: int) -> tuple[int, ...]:
    res = [0] * (2 * d - 1)
    for i in range(d):
        ai = a[i]
        if ai:
            for j in range(d):
                res[i + j] += ai * b[j]
    for k in range(2 * d - 2, d - 1, -1):
        c = res[k] % mod
        if c:
            sh = k - d
            for i in range(d):
                res[sh + i] -= c * h[i]
    return tuple(res[i] % mod for i in range(d))


def r_pow_mod(base: tuple[int, ...], exp: int, h: list[int], mod: int, d: int) -> tuple[int, ...]:
    res = (1,) + (0,) * (d - 1)
    b = tuple(c % mod for c in base)
    while exp > 0:
        if exp & 1:
            res = r_mul_mod(res, b, h, mod, d)
        exp >>= 1
        if exp:
            b = r_mul_mod(b, b, h, mod, d)
    return res


def find_prim_A_root(A: int, p: int, d: int, h: list[int]) -> tuple[int, ...]:
    exp = (p ** d - 1) // A
    q_primes = list(factorize(A).keys())
    one = (1,) + (0,) * (d - 1)
    zero = (0,) * d
    for n in range(p, p ** d):
        u = [0] * d
        tmp = n
        i = 0
        while tmp and i < d:
            u[i] = tmp % p
            tmp //= p
            i += 1
        g = r_pow_mod(tuple(u), exp, h, p, d)
        if g == one or g == zero:
            continue
        if all(r_pow_mod(g, A // q, h, p, d) != one for q in q_primes):
            return g
    raise RuntimeError(f"No primitive {A}-th root in F_{p}^{d}")


def hensel_lift_root(g: tuple[int, ...], A: int, p: int, h: list[int], d: int) -> tuple[int, ...]:
    p2 = p * p
    invA = pow(A, -1, p2)
    gA = r_pow_mod(g, A, h, p2, d)
    diff = tuple((gA[i] - (1 if i == 0 else 0)) % p2 for i in range(d))
    assert all(c % p == 0 for c in diff)
    fac = tuple(((1 if i == 0 else 0) - invA * diff[i]) % p2 for i in range(d))
    g2 = r_mul_mod(g, fac, h, p2, d)
    assert tuple(c % p for c in g2) == g
    assert r_pow_mod(g2, A, h, p2, d) == (1,) + (0,) * (d - 1)
    return g2


# ---------- Exact Z[X] cyclotomic polynomials and resultants ----------

def ipoly_trim(a: list[int]) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def ipoly_div_exact(a: list[int], b: list[int]) -> list[int]:
    assert b[-1] == 1
    a = list(a)
    db = len(b) - 1
    q = [0] * max(0, len(a) - db)
    for sh in range(len(a) - 1 - db, -1, -1):
        c = a[sh + db]
        if c:
            q[sh] = c
            for i in range(db + 1):
                a[sh + i] -= c * b[i]
    assert not any(a)
    return ipoly_trim(q)


def ipoly_mod_monic(a: list[int], m: list[int]) -> list[int]:
    assert m[-1] == 1
    a = list(a)
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        c = a.pop()
        if c:
            sh = len(a) - dm
            for i in range(dm):
                a[sh + i] -= c * m[i]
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


def f_ab_red(a: int, b: int, A: int) -> list[int]:
    """f_{a,b}(X) mod (X^A - 1) = X^{(a+b) mod A} + X^b + 1."""
    s = (a + b) % A
    poly = [0] * (max(s, b) + 1)
    poly[0] += 1
    poly[b] += 1
    poly[s] += 1
    return ipoly_trim(poly)


def mult_matrix(phi: list[int], f: list[int]) -> list[list[int]]:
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
    return [[cols[j][i] for j in range(d)] for i in range(d)]


def bareiss_det(mat: list[list[int]]) -> int:
    n = len(mat)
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
        rk = M[k]
        for i in range(k + 1, n):
            mik = M[i][k]
            ri = M[i]
            for j in range(k + 1, n):
                num = ri[j] * pk - mik * rk[j]
                assert num % prev == 0
                ri[j] = num // prev
            ri[k] = 0
        prev = pk
    return sign * M[n - 1][n - 1]


def det_mod(mat: list[list[int]], mod: int) -> int:
    n = len(mat)
    M = [[x % mod for x in row] for row in mat]
    det = 1
    for k in range(n):
        piv = None
        for i in range(k, n):
            if M[i][k] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            det = (mod - det) % mod
        pk = M[k][k]
        det = (det * pk) % mod
        inv = pow(pk, -1, mod)
        rk = M[k]
        for i in range(k + 1, n):
            if M[i][k]:
                fac = (M[i][k] * inv) % mod
                ri = M[i]
                for j in range(k + 1, n):
                    ri[j] = (ri[j] - fac * rk[j]) % mod
    return det


def det_crt(mat: list[list[int]], bound: int) -> int:
    primes61 = [
        2305843009213693951,
        2305843009213693921,
        2305843009213693907,
        2305843009213693693,
    ]
    prod = 1
    val = 0
    for q in primes61:
        r = det_mod(mat, q)
        k = ((r - val) * pow(prod, -1, q)) % q
        val += prod * k
        prod *= q
        if prod > 2 * bound:
            break
    assert prod > 2 * bound
    if val > prod // 2:
        val -= prod
    return val


def vp_exact(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def analyze_cell(A: int, p: int, d: int, h: list[int], g: tuple[int, ...]):
    one = (1,) + (0,) * (d - 1)
    neg1 = (p - 1,) + (0,) * (d - 1)
    # Build mu_A and verify exact order A, powers, inverses, (-1 in mu_A) iff 2|A
    mu = [None] * A
    cur = one
    for k in range(A):
        mu[k] = cur
        cur = r_mul_mod(cur, g, h, p, d)
    assert cur == one
    idx = {val: k for k, val in enumerate(mu)}
    assert len(idx) == A
    for k in range(A):
        assert r_mul_mod(mu[k], mu[(-k) % A], h, p, d) == one
    has_neg1 = neg1 in idx
    assert has_neg1 == (A % 2 == 0)
    c2 = 1 if has_neg1 else 0

    c3 = []
    for b in range(A):
        mb = mu[b]
        tgt = tuple(((-1 if i == 0 else 0) - mb[i]) % p for i in range(d))
        s = idx.get(tgt)
        if s is not None:
            c3.append(((s - b) % A, b))
    c3.sort()
    univ = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if (A % 3 == 0) else set()
    assert univ.issubset(set(c3))
    extra = [pair for pair in c3 if pair not in univ]
    extra_set = set(extra)
    frob_closed = all(((p * a) % A, (p * b) % A) in extra_set for a, b in extra)
    assert frob_closed
    return c2, c3, sorted(univ), extra


def build_dataset() -> dict:
    primes = [p for p in range(P_MIN, P_MAX + 1) if is_prime_det(p)]
    cell_list: list[tuple[int, int, int]] = []
    pd_needed: set[tuple[int, int]] = set()
    for d in DEGREES:
        for A in range(A_MIN, A_MAX + 1):
            for p in primes:
                if A % p == 0:
                    continue
                if ord_mod(p, A) == d:
                    cell_list.append((d, A, p))
                    pd_needed.add((p, d))

    moduli: dict[str, list[int]] = {}
    for p, d in sorted(pd_needed):
        h = find_irred_rabin(p, d)
        moduli[f"{p},{d}"] = h

    cells_out = []
    exc_out = []
    overlift_300_11 = None

    for d, A, p in cell_list:
        h = moduli[f"{p},{d}"]
        g = find_prim_A_root(A, p, d, h)
        # For (300, 11), align g to the conjugate primitive root realizing the stated 6 pairs verbatim
        if A == 300 and p == 11:
            g_canon = g
            # Find u in U_300 so g^u realizes STATED_300_11_OVER
            g_aligned = None
            for u in range(1, 300):
                if math.gcd(u, 300) != 1:
                    continue
                cand = r_pow_mod(g_canon, u, h, p, d)
                _, _, _, ex_cand = analyze_cell(A, p, d, h, cand)
                g2_cand = hensel_lift_root(cand, A, p, h, d)
                p2 = p * p
                mu2_c = [None] * A
                cur2 = (1,) + (0,) * (d - 1)
                for k in range(A):
                    mu2_c[k] = cur2
                    cur2 = r_mul_mod(cur2, g2_cand, h, p2, d)
                ov_cand = [
                    (a, b) for a, b in ex_cand
                    if all((mu2_c[(a + b) % A][i] + mu2_c[b][i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d))
                ]
                if ov_cand == STATED_300_11_OVER:
                    g_aligned = cand
                    conj_exp = u
                    break
            assert g_aligned is not None
            g = g_aligned

        c2, c3, univ, extra = analyze_cell(A, p, d, h, g)
        cells_out.append([d, A, p, list(g), c2, len(c3), len(univ), len(extra)])

        if extra:
            phi = cyclotomic_poly(A)
            g2 = hensel_lift_root(g, A, p, h, d)
            p2 = p * p
            mu2 = [None] * A
            cur2 = (1,) + (0,) * (d - 1)
            for k in range(A):
                mu2[k] = cur2
                cur2 = r_mul_mod(cur2, g2, h, p2, d)
            assert cur2 == (1,) + (0,) * (d - 1)

            U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
            extra_set = set(extra)
            extra_rows = []
            for a, b in extra:
                dg_root = sum(1 for u in U_A if ((a * u) % A, (b * u) % A) in extra_set)
                fab = f_ab_red(a, b, A)
                dg_poly = len(fp_poly_gcd(phi, fab, p)) - 1
                assert dg_root == dg_poly
                m1 = mu2[(a + b) % A]
                m2 = mu2[b]
                flag = 1 if all((m1[i] + m2[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d)) else 0
                extra_rows.append([a, b, dg_poly, flag])

            # Verify no U_A orbit mixes flagged and unflagged pairs
            flag_map = {(a, b): fl for a, b, _, fl in extra_rows}
            for a, b, _, fl in extra_rows:
                for u in U_A:
                    pt = ((a * u) % A, (b * u) % A)
                    if pt in flag_map:
                        assert flag_map[pt] == fl

            exc_out.append({
                "d": d,
                "A": A,
                "p": p,
                "g2": list(g2),
                "extra": extra_rows,
            })

            if A == 300 and p == 11:
                bound300 = 3 ** (len(phi) - 1)
                over_records = []
                for a, b, dg_poly, fl in extra_rows:
                    if fl == 1:
                        fab = f_ab_red(a, b, 300)
                        mat = mult_matrix(phi, fab)
                        r_bar = bareiss_det(mat)
                        r_crt = det_crt(mat, bound300)
                        assert r_bar == r_crt == 11 ** 20
                        v = vp_exact(r_bar, 11)
                        assert v == 20 and dg_poly == 10
                        over_records.append({
                            "a": a, "b": b, "dg": dg_poly, "v11": v,
                            "R": str(r_bar), "R_is_11_pow_20": True,
                        })
                # Complete U_300 orbit catalog
                seen = set()
                orbits = []
                over_set = {(r["a"], r["b"]) for r in over_records}
                for a, b in extra:
                    if (a, b) in seen:
                        continue
                    orb = sorted({((a * u) % 300, (b * u) % 300) for u in U_A})
                    for pt in orb:
                        seen.add(pt)
                    inter = [list(pt) for pt in orb if pt in extra_set]
                    ov_inter = [list(pt) for pt in orb if pt in over_set]
                    assert len(ov_inter) in (0, len(inter))
                    orbits.append({
                        "rep": list(orb[0]),
                        "size": len(orb),
                        "inter": len(inter),
                        "is_over": len(ov_inter) > 0,
                        "inter_pairs": inter,
                    })
                overlift_300_11 = {
                    "A": 300,
                    "p": 11,
                    "d": 10,
                    "phi": len(phi) - 1,
                    "h": h,
                    "g": list(g),
                    "g2": list(g2),
                    "canon_conjugate_exp": conj_exp,
                    "over_pairs": over_records,
                    "orbits": orbits,
                }

    # Base cell (60, 11) inheritance witness
    h60 = find_irred_rabin(11, 2)
    g60 = find_prim_A_root(60, 11, 2, h60)
    c2_60, c3_60, univ60, extra60 = analyze_cell(60, 11, 2, h60, g60)
    g2_60 = hensel_lift_root(g60, 60, 11, h60, 2)
    mu2_60 = [None] * 60
    cur2 = (1, 0)
    for k in range(60):
        mu2_60[k] = cur2
        cur2 = r_mul_mod(cur2, g2_60, h60, 121, 2)
    phi60 = cyclotomic_poly(60)
    base_over = []
    for a, b in extra60:
        m1, m2 = mu2_60[(a + b) % 60], mu2_60[b]
        if (m1[0] + m2[0] + 1) % 121 == 0 and (m1[1] + m2[1]) % 121 == 0:
            fab = f_ab_red(a, b, 60)
            R60 = bareiss_det(mult_matrix(phi60, fab))
            dg60 = len(fp_poly_gcd(phi60, fab, 11)) - 1
            assert R60 == 11 ** 4 and dg60 == 2
            base_over.append({"a": a, "b": b, "dg": dg60, "v11": 4, "R": str(R60)})

    base_60_11 = {
        "A": 60, "p": 11, "d": 2, "phi": len(phi60) - 1,
        "h": h60, "g": list(g60), "g2": list(g2_60),
        "c2": c2_60, "c3": len(c3_60), "univ": len(univ60), "extra": len(extra60),
        "over_pairs": base_over,
        "m": 5, "K": 5,
    }

    return {
        "task": "T-2208",
        "grid": {"A_min": A_MIN, "A_max": A_MAX, "p_min": P_MIN, "p_max": P_MAX, "degrees": list(DEGREES)},
        "moduli": moduli,
        "cells": cells_out,
        "exception_cells": exc_out,
        "overlift_300_11": overlift_300_11,
        "base_60_11": base_60_11,
    }


def main() -> None:
    out_path = Path(__file__).resolve().parent / "t2208_rows.json"
    data = build_dataset()
    out_path.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(
        f"Wrote {out_path.name} ({out_path.stat().st_size} bytes): "
        f"{len(data['moduli'])} moduli, {len(data['cells'])} cells, "
        f"{len(data['exception_cells'])} exception cells, "
        f"overlift(300,11)={len(data['overlift_300_11']['over_pairs'])} pairs."
    )


if __name__ == "__main__":
    main()
