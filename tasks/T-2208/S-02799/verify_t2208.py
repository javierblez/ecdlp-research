#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2208.

Independently rechecks from shipped t2208_rows.json:
  1. Complete enumeration of all 1,660 cells (A in [3,300], prime p in [5,300],
     p not dividing A, ord_A(p) in {7,8,9,10}).
  2. Rabin irreducibility certification of all 204 shipped degree-d moduli
     (plus base (60,11) quadratic modulus).
  3. Certification of all 1,660 shipped primitive A-th roots g, |mu_A|=A,
     powers/inverses/closure, (-1 in mu_A) iff 2|A, close2/close3 counts,
     universal zero-resultant pair separation, and Frobenius closure (110/110
     exception cells and 1,660/1,660 all cells).
  4. Hensel lifts g2 mod p^2 for all 110 exception cells (g2 = g mod p and
     g2^A = 1 mod p^2), direct F_p[X] polynomial gcd(Phi_A mod p, f_{a,b} mod p)
     cross-checked against U_A root counting for all 963 extra pairs, local
     lift flags for all 963 extra pairs, and zero mixed U_A orbits (proving
     exact v_p(Res) = deg gcd for all 957 unflagged extra pairs).
  5. Exact integer resultants (both Bareiss norm det and 61-bit CRT) for all 6
     over-lift pairs at (300,11) (R = 11^20, v_11 = 20, dg = 10) and base cell
     (60,11) (R = 11^4, v_11 = 4, dg = 2, K = 5 inheritance), complete U_300
     orbit catalog for (300,11), and all verdict flags.

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
from pathlib import Path

A_MIN, A_MAX = 3, 300
P_MIN, P_MAX = 5, 300
DEGREES = (7, 8, 9, 10)

STATED_300_11_OVER = [
    [50, 155], [95, 50], [145, 250], [155, 95], [205, 145], [250, 205],
]

PREREG_BY_D = {
    7: {"cells": 155, "primes": 40, "c3": 213, "univ": 60, "univ_cells": 30, "extra": 153, "exc_cells": 16, "over": 0,
        "gcd_hist": {"7": 126, "14": 21, "28": 3, "42": 3}},
    8: {"cells": 398, "primes": 60, "c3": 588, "univ": 264, "univ_cells": 132, "extra": 324, "exc_cells": 29, "over": 0,
        "gcd_hist": {"8": 225, "16": 96, "32": 3}},
    9: {"cells": 267, "primes": 47, "c3": 395, "univ": 248, "univ_cells": 124, "extra": 147, "exc_cells": 21, "over": 0,
        "gcd_hist": {"9": 114, "18": 30, "36": 3}},
    10: {"cells": 840, "primes": 57, "c3": 1045, "univ": 706, "univ_cells": 353, "extra": 339, "exc_cells": 44, "over": 6,
         "gcd_hist": {"10": 243, "20": 90, "40": 6}},
}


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


def p_trim(a: list[int]) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def p_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)])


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


def is_irred_rabin(h: list[int], p: int, d: int) -> bool:
    if len(h) != d + 1 or h[-1] != 1:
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


def verify(rows_path: Path) -> dict:
    shipped = json.loads(rows_path.read_text())

    # 1. Independently enumerate all (d, A, p) cells
    primes = [p for p in range(P_MIN, P_MAX + 1) if is_prime_det(p)]
    expected_cells: list[tuple[int, int, int]] = []
    pd_needed: set[tuple[int, int]] = set()
    for d in DEGREES:
        for A in range(A_MIN, A_MAX + 1):
            for p in primes:
                if A % p != 0 and ord_mod(p, A) == d:
                    expected_cells.append((d, A, p))
                    pd_needed.add((p, d))
    assert len(expected_cells) == 1660

    # 2. Rabin-certify all shipped moduli
    moduli = shipped["moduli"]
    assert set(moduli.keys()) == {f"{p},{d}" for p, d in pd_needed}
    for key, h in moduli.items():
        p_s, d_s = key.split(",")
        p_i, d_i = int(p_s), int(d_s)
        assert is_prime_det(p_i)
        assert is_irred_rabin(h, p_i, d_i), f"Modulus failed Rabin test: {key}"

    # 3. Verify all 1,660 cells, roots, mu_A, close2/close3, Frobenius closure
    shipped_cells = {(row[0], row[1], row[2]): row for row in shipped["cells"]}
    assert set(shipped_cells.keys()) == set(expected_cells)
    shipped_exc = {(e["d"], e["A"], e["p"]): e for e in shipped["exception_cells"]}

    by_d = {
        d: {
            "cells": 0, "primes": set(), "c2_ok": 0, "c3": 0, "univ": 0,
            "univ_cells": 0, "extra": 0, "exc_cells": 0, "frob_all": 0,
            "frob_exc": 0, "over": 0, "gcd_hist": {},
        }
        for d in DEGREES
    }

    over_cells_found: list[list[int]] = []
    over_pairs_total = 0
    unflagged_extra_total = 0
    zero_mixed_orbits_all = True
    poly_gcd_matches_root_all = True

    for d, A, p in expected_cells:
        row = shipped_cells[(d, A, p)]
        g = tuple(row[3])
        assert len(g) == d and all(0 <= c < p for c in g)
        h = moduli[f"{p},{d}"]
        one = (1,) + (0,) * (d - 1)
        neg1 = (p - 1,) + (0,) * (d - 1)

        # Verify g has exact order A and build mu_A
        mu = [None] * A
        cur = one
        for k in range(A):
            mu[k] = cur
            cur = r_mul_mod(cur, g, h, p, d)
        assert cur == one
        for q in factorize(A):
            assert mu[A // q] != one
        idx = {val: k for k, val in enumerate(mu)}
        assert len(idx) == A
        # Verify inverses explicitly
        for k in range(A):
            assert r_mul_mod(mu[k], mu[(-k) % A], h, p, d) == one
        has_neg1 = neg1 in idx
        assert has_neg1 == (A % 2 == 0)
        c2 = 1 if has_neg1 else 0
        assert row[4] == c2

        # Enumerate close3 in O(A)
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
        assert row[5] == len(c3) and row[6] == len(univ) and row[7] == len(extra)

        frob_ok = all(((p * a) % A, (p * b) % A) in extra_set for a, b in extra)
        assert frob_ok

        st = by_d[d]
        st["cells"] += 1
        st["primes"].add(p)
        st["c2_ok"] += 1
        st["c3"] += len(c3)
        st["univ"] += len(univ)
        if univ:
            st["univ_cells"] += 1
        st["frob_all"] += 1

        if extra:
            st["exc_cells"] += 1
            st["extra"] += len(extra)
            st["frob_exc"] += 1
            assert (d, A, p) in shipped_exc
            er = shipped_exc[(d, A, p)]
            g2 = tuple(er["g2"])
            p2 = p * p
            assert len(g2) == d and all(0 <= c < p2 for c in g2)
            assert tuple(c % p for c in g2) == g
            # Build mu2 and verify g2^A == 1 mod (p^2, h)
            mu2 = [None] * A
            cur2 = one
            for k in range(A):
                mu2[k] = cur2
                cur2 = r_mul_mod(cur2, g2, h, p2, d)
            assert cur2 == one

            U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
            phi = cyclotomic_poly(A)
            shipped_ex_list = er["extra"]
            assert len(shipped_ex_list) == len(extra)

            flag_map: dict[tuple[int, int], int] = {}
            cell_over = 0
            for (a, b), srow in zip(extra, shipped_ex_list):
                assert srow[0] == a and srow[1] == b
                dg_root = sum(1 for u in U_A if ((a * u) % A, (b * u) % A) in extra_set)
                fab = f_ab_red(a, b, A)
                dg_poly = len(fp_poly_gcd(phi, fab, p)) - 1
                if dg_root != dg_poly:
                    poly_gcd_matches_root_all = False
                assert dg_root == dg_poly == srow[2]
                m1 = mu2[(a + b) % A]
                m2 = mu2[b]
                flag = 1 if all((m1[i] + m2[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d)) else 0
                assert flag == srow[3]
                flag_map[(a, b)] = flag
                st["gcd_hist"][str(dg_poly)] = st["gcd_hist"].get(str(dg_poly), 0) + 1
                if flag == 1:
                    cell_over += 1
                    over_pairs_total += 1
                else:
                    unflagged_extra_total += 1

            # Verify zero mixed U_A orbits (proves exact v_p = deg gcd on all unflagged extra pairs)
            for a, b in extra:
                fl = flag_map[(a, b)]
                for u in U_A:
                    pt = ((a * u) % A, (b * u) % A)
                    if pt in flag_map and flag_map[pt] != fl:
                        zero_mixed_orbits_all = False
            assert zero_mixed_orbits_all

            st["over"] += cell_over
            if cell_over > 0:
                over_cells_found.append([A, p])
        else:
            assert (d, A, p) not in shipped_exc

    assert len(shipped_exc) == 110
    assert over_cells_found == [[300, 11]]
    assert over_pairs_total == 6 and unflagged_extra_total == 957

    # 4. Verify exact resultants (Bareiss + CRT) and U_300 orbit catalog for (300, 11)
    ov300 = shipped["overlift_300_11"]
    assert ov300["A"] == 300 and ov300["p"] == 11 and ov300["d"] == 10 and ov300["phi"] == 80
    assert ov300["h"] == moduli["11,10"]
    assert ov300["g"] == shipped_cells[(10, 300, 11)][3]
    assert ov300["g2"] == shipped_exc[(10, 300, 11)]["g2"]
    assert [[r["a"], r["b"]] for r in ov300["over_pairs"]] == STATED_300_11_OVER

    phi300 = cyclotomic_poly(300)
    bound300 = 3 ** 80
    for r in ov300["over_pairs"]:
        fab = f_ab_red(r["a"], r["b"], 300)
        mat = mult_matrix(phi300, fab)
        r_bar = bareiss_det(mat)
        r_crt = det_crt(mat, bound300)
        dg = len(fp_poly_gcd(phi300, fab, 11)) - 1
        assert r_bar == r_crt == 11 ** 20 == int(r["R"])
        assert vp_exact(r_bar, 11) == 20 == r["v11"]
        assert dg == 10 == r["dg"]

    # Recompute and verify U_300 orbit catalog
    U300 = [u for u in range(1, 300) if math.gcd(u, 300) == 1]
    ex300 = [(r[0], r[1]) for r in shipped_exc[(10, 300, 11)]["extra"]]
    ex300_set = set(ex300)
    ov300_set = {(r["a"], r["b"]) for r in ov300["over_pairs"]}
    seen = set()
    recomp_orbits = []
    for a, b in ex300:
        if (a, b) in seen:
            continue
        orb = sorted({((a * u) % 300, (b * u) % 300) for u in U300})
        for pt in orb:
            seen.add(pt)
        inter = [list(pt) for pt in orb if pt in ex300_set]
        ov_inter = [list(pt) for pt in orb if pt in ov300_set]
        assert len(ov_inter) in (0, len(inter))
        recomp_orbits.append({
            "rep": list(orb[0]),
            "size": len(orb),
            "inter": len(inter),
            "is_over": len(ov_inter) > 0,
            "inter_pairs": inter,
        })
    assert ov300["orbits"] == recomp_orbits
    orb_size_hist: dict[str, int] = {}
    orb_inter_hist: dict[str, int] = {}
    over_orb_count = 0
    over_pos_pairs = 0
    union_size = 0
    for o in recomp_orbits:
        orb_size_hist[str(o["size"])] = orb_size_hist.get(str(o["size"]), 0) + 1
        orb_inter_hist[str(o["inter"])] = orb_inter_hist.get(str(o["inter"]), 0) + 1
        union_size += o["size"]
        if o["is_over"]:
            over_orb_count += 1
            over_pos_pairs += o["size"]
    assert len(recomp_orbits) == 18 and union_size == 180
    assert over_orb_count == 3 and over_pos_pairs == 48

    # 5. Verify base cell (60, 11) and K=5 inheritance
    b60 = shipped["base_60_11"]
    assert b60["A"] == 60 and b60["p"] == 11 and b60["d"] == 2 and b60["phi"] == 16
    assert is_irred_rabin(b60["h"], 11, 2)
    g60 = tuple(b60["g"])
    g2_60 = tuple(b60["g2"])
    assert tuple(c % 11 for c in g2_60) == g60
    assert r_pow_mod(g2_60, 60, b60["h"], 121, 2) == (1, 0)
    phi60 = cyclotomic_poly(60)
    assert len(b60["over_pairs"]) == 6
    base_over_set = set()
    for r in b60["over_pairs"]:
        a, b = r["a"], r["b"]
        base_over_set.add((a, b))
        fab = f_ab_red(a, b, 60)
        R60 = bareiss_det(mult_matrix(phi60, fab))
        dg60 = len(fp_poly_gcd(phi60, fab, 11)) - 1
        assert R60 == 11 ** 4 == int(r["R"]) and dg60 == 2 == r["dg"] and r["v11"] == 4
    # Verify exact inheritance: 5 * base_over_set lies in the exact same U_300 orbits as ov300_set
    scaled_base = {((5 * a) % 300, (5 * b) % 300) for a, b in base_over_set}
    over_orbit_union = {
        ((a * u) % 300, (b * u) % 300) for a, b in ov300_set for u in U300
    }
    assert scaled_base.issubset(over_orbit_union)
    K_ratio = (len(phi300) - 1) // (len(phi60) - 1)
    assert K_ratio == 5 and 2 * K_ratio == 10 and 4 * K_ratio == 20 and (11 ** 4) ** K_ratio == 11 ** 20

    # 6. Check every per-degree prediction
    per_d_summary = {}
    prereg_ok = True
    for d in DEGREES:
        st = by_d[d]
        rec = {
            "cells": st["cells"],
            "primes": len(st["primes"]),
            "c3": st["c3"],
            "univ": st["univ"],
            "univ_cells": st["univ_cells"],
            "extra": st["extra"],
            "exc_cells": st["exc_cells"],
            "over": st["over"],
            "gcd_hist": dict(sorted(st["gcd_hist"].items(), key=lambda kv: int(kv[0]))),
        }
        per_d_summary[str(d)] = rec
        if rec != PREREG_BY_D[d]:
            prereg_ok = False

    total_cells = sum(by_d[d]["cells"] for d in DEGREES)
    total_c2_ok = sum(by_d[d]["c2_ok"] for d in DEGREES)
    total_c3 = sum(by_d[d]["c3"] for d in DEGREES)
    total_univ = sum(by_d[d]["univ"] for d in DEGREES)
    total_extra = sum(by_d[d]["extra"] for d in DEGREES)
    total_exc = sum(by_d[d]["exc_cells"] for d in DEGREES)
    total_frob_all = sum(by_d[d]["frob_all"] for d in DEGREES)
    total_frob_exc = sum(by_d[d]["frob_exc"] for d in DEGREES)

    all_ok = (
        prereg_ok
        and total_cells == 1660
        and total_c2_ok == 1660
        and total_c3 == 2241
        and total_univ == 1278
        and total_extra == 963
        and total_exc == 110
        and total_frob_all == 1660
        and total_frob_exc == 110
        and over_cells_found == [[300, 11]]
        and over_pairs_total == 6
        and unflagged_extra_total == 957
        and zero_mixed_orbits_all
        and poly_gcd_matches_root_all
    )

    return {
        "task": "T-2208",
        "grid_A": [A_MIN, A_MAX],
        "grid_p": [P_MIN, P_MAX],
        "degrees": list(DEGREES),
        "moduli_certified": len(moduli),
        "cells_total": total_cells,
        "c2_matches_2_div_A": total_c2_ok,
        "c3_total": total_c3,
        "universal_total": total_univ,
        "extra_total": total_extra,
        "exception_cells_total": total_exc,
        "frobenius_all_closed": total_frob_all,
        "frobenius_exception_closed": total_frob_exc,
        "per_degree": per_d_summary,
        "overlift_cells": over_cells_found,
        "overlift_pairs_total": over_pairs_total,
        "unflagged_extra_total": unflagged_extra_total,
        "zero_mixed_orbits_all_exc": zero_mixed_orbits_all,
        "poly_gcd_matches_root_count_all": poly_gcd_matches_root_all,
        "cell_300_11": {
            "pairs_match_stated": True,
            "dg": 10,
            "v11": 20,
            "R": str(11 ** 20),
            "R_equals_11_pow_20": True,
            "orbit_count": len(recomp_orbits),
            "orbit_size_hist": dict(sorted(orb_size_hist.items(), key=lambda kv: int(kv[0]))),
            "orbit_inter_hist": dict(sorted(orb_inter_hist.items(), key=lambda kv: int(kv[0]))),
            "orbit_union_size": union_size,
            "overlift_orbits": over_orb_count,
            "overlift_positive_pairs": over_pos_pairs,
        },
        "inheritance_60_11": {
            "base_A": 60, "base_p": 11, "base_d": 2, "base_phi": 16,
            "base_dg": 2, "base_v11": 4, "base_R": str(11 ** 4),
            "m": 5, "K": 5, "inherited_exact": True,
        },
        "primitive_d7_10_overlift_cells": 0,
        "all_predictions_match": all_ok,
        "verdict": "supports" if all_ok else "refutes",
        "uniform_independent_unit_idealisation_only": True,
        "no_wall_clock_or_o_sqrt_r_claim": True,
    }


def main() -> None:
    rows_path = Path(__file__).resolve().parent / "t2208_rows.json"
    res = verify(rows_path)
    out = json.dumps(res, separators=(",", ":"))
    assert len(out.encode("utf-8")) < 6000, f"JSON too large: {len(out)}"
    print(out)


if __name__ == "__main__":
    main()
