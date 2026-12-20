#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-2331: p=61, A=3720k (k=1..2)."""
import base64
import gzip
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

P = 61
C_VAL = 83664983757595749037941403948169896920343840462495712041
SQRT_BASE_R = 16039189228129839297449178760717079528751018741439315327184329991960521
BASE_R = SQRT_BASE_R * SQRT_BASE_R
EXPECTED_SHA256 = "be55d0290a994038095fb2d1e9dfa5b99020c1806d95b7395ccc12c986136e6b"

CELL_SPECS = [
    {"k": 1, "A": 3720, "d": 2, "f": [2, 0, 1], "g": [2, 1]},
    {"k": 2, "A": 7440, "d": 4, "f": [2, 0, 0, 0, 1], "g": [0, 60, 0, 1]},
]


def poly_mul_mod(a, b, f, mod):
    d = len(f) - 1
    res = [0] * (2 * d - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    for i in range(len(res) - 1, d - 1, -1):
        c = res[i] % mod
        if c:
            for j in range(d):
                res[i - d + j] -= c * f[j]
    return [res[i] % mod for i in range(d)]


def poly_pow_mod(a, e, f, mod):
    d = len(f) - 1
    res = [1] + [0] * (d - 1)
    base = [x % mod for x in a]
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, f, mod)
        base = poly_mul_mod(base, base, f, mod)
        e >>= 1
    return res


def poly_gcd_fp(a, b, p):
    def trim(v):
        v = [x % p for x in v]
        while v and v[-1] == 0:
            v.pop()
        return v

    a, b = trim(a), trim(b)
    while b:
        inv_lc = pow(b[-1], -1, p)
        while len(a) >= len(b):
            shift = len(a) - len(b)
            coef = (a[-1] * inv_lc) % p
            for i in range(len(b)):
                a[shift + i] = (a[shift + i] - coef * b[i]) % p
            a = trim(a)
        a, b = b, a
    return a


def poly_mul_fp(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return res


def poly_divmod_fp(a, b, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    inv_lc = pow(b[-1], -1, p)
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        coef = (a[-1] * inv_lc) % p
        q[shift] = coef
        for i in range(len(b)):
            a[shift + i] = (a[shift + i] - coef * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
    return q, a


def cyclotomic_fp(A, p):
    divs = [d for d in range(1, A + 1) if A % d == 0]

    def mobius(n):
        m, q = 1, 2
        while q * q <= n:
            if n % q == 0:
                n //= q
                if n % q == 0:
                    return 0
                m = -m
            q += 1
        if n > 1:
            m = -m
        return m

    num, den = [1], [1]
    for d in divs:
        mu = mobius(A // d)
        if mu == 0:
            continue
        poly = [(-1) % p] + [0] * (d - 1) + [1]
        if mu == 1:
            num = poly_mul_fp(num, poly, p)
        else:
            den = poly_mul_fp(den, poly, p)
    q, r = poly_divmod_fp(num, den, p)
    assert not r
    return q


def x_pow_mod_poly(e, mod_poly, p):
    res = [1]
    base = [0, 1]
    while e > 0:
        if e & 1:
            _, res = poly_divmod_fp(poly_mul_fp(res, base, p), mod_poly, p)
        _, base = poly_divmod_fp(poly_mul_fp(base, base, p), mod_poly, p)
        e >>= 1
    return res


def prime_factors(n):
    res, q = [], 2
    while q * q <= n:
        if n % q == 0:
            res.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        res.append(n)
    return res


def is_irreducible_rabin(f, p):
    d = len(f) - 1
    x = [0, 1] + [0] * (d - 2)
    xp = x[:]
    for _ in range(d):
        xp = poly_pow_mod(xp, p, f, p)
    if xp != x:
        return False
    for q in prime_factors(d):
        xq = x[:]
        for _ in range(d // q):
            xq = poly_pow_mod(xq, p, f, p)
        xq[1] = (xq[1] - 1) % p
        if len(poly_gcd_fp(f, xq, p)) > 1:
            return False
    return True


def poly_inv_mod_pk(a, f, p, k):
    d = len(f) - 1
    inv = poly_pow_mod([x % p for x in a], p**d - 2, f, p)
    cur_mod = p
    target = p**k
    while cur_mod < target:
        nxt_mod = min(cur_mod * cur_mod, target)
        ai = poly_mul_mod(a, inv, f, nxt_mod)
        two_minus_ai = [(-x) % nxt_mod for x in ai]
        two_minus_ai[0] = (two_minus_ai[0] + 2) % nxt_mod
        inv = poly_mul_mod(inv, two_minus_ai, f, nxt_mod)
        cur_mod = nxt_mod
    return inv


def hensel_lift_root(g, A, f, p, k):
    d = len(f) - 1
    G = g[:]
    cur_mod = p
    target = p**k
    while cur_mod < target:
        nxt_mod = min(cur_mod * cur_mod, target)
        g_am1 = poly_pow_mod(G, A - 1, f, nxt_mod)
        g_a = poly_mul_mod(g_am1, G, f, nxt_mod)
        fg = g_a[:]
        fg[0] = (fg[0] - 1) % nxt_mod
        dfg = [(A * x) % nxt_mod for x in g_am1]
        exp_k = 1
        while p**exp_k < nxt_mod:
            exp_k += 1
        inv_dfg = poly_inv_mod_pk(dfg, f, p, exp_k)
        step = poly_mul_mod(fg, inv_dfg, f, nxt_mod)
        G = [(G[i] - step[i]) % nxt_mod for i in range(d)]
        cur_mod = nxt_mod
    one = [1] + [0] * (d - 1)
    assert poly_pow_mod(G, A, f, target) == one
    assert [x % p for x in G] == g
    return G


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_split_primes(A, bound_target):
    start_m = (1 << 50) // A + 1
    primes, prod, m = [], 1, start_m
    while prod <= bound_target:
        q = m * A + 1
        if is_prime(q):
            primes.append(q)
            prod *= q
        m += 1
    return primes, prod


def prim_A_root_mod_q(A, q, pf_A):
    cof = (q - 1) // A
    for g in range(2, q):
        w = pow(g, cof, q)
        if w != 1 and all(pow(w, A // r, q) != 1 for r in pf_A):
            return w
    raise RuntimeError("no primitive A-th root")


def crt_reconstruct(residues, moduli):
    M = 1
    for q in moduli:
        M *= q
    x = 0
    for r, q in zip(residues, moduli):
        Mi = M // q
        x = (x + r * Mi * pow(Mi % q, -1, q)) % M
    if x > M // 2:
        x -= M
    return x, M


def p_adic_val(n, p):
    assert n != 0
    v, t = 0, abs(n)
    while t % p == 0:
        t //= p
        v += 1
    return v, t


def main():
    assert (P**8) * C_VAL == SQRT_BASE_R
    assert (P**16) * (C_VAL**2) == BASE_R

    # Load and hash-check shipped row artifact
    art_path = Path("rows_t2331.json.gz.b64")
    raw_b64 = art_path.read_bytes()
    sha = hashlib.sha256(raw_b64).hexdigest()
    assert sha == EXPECTED_SHA256, f"sha mismatch: {sha}"
    shipped = json.loads(gzip.decompress(base64.b64decode(raw_b64)).decode("ascii"))
    assert shipped["p"] == P and len(shipped["cells"]) == 2

    # Precompute Phi_3720(x) mod 61 for direct F_61 gcd cross-checks
    phi3720_fp = cyclotomic_fp(3720, P)
    assert len(phi3720_fp) - 1 == 960
    # Phi_7440(x) = Phi_3720(x^2) since 2 | 3720
    phi7440_fp = [0] * (2 * len(phi3720_fp) - 1)
    for i, c in enumerate(phi3720_fp):
        phi7440_fp[2 * i] = c
    assert len(phi7440_fp) - 1 == 1920

    cell_summaries = []
    tot_extra = 0
    tot_over_actual = 0
    tot_ordinary = 0
    tot_rows_matched = 0
    tot_over_crt_ok = 0
    tot_ord_crt_ok = 0
    frob_extra_ok = 0
    frob_over_ok = 0
    subfield_norm_ok = False

    for idx, spec in enumerate(CELL_SPECS):
        k, A, d, f, g = spec["k"], spec["A"], spec["d"], spec["f"], spec["g"]
        ship_cell = shipped["cells"][idx]
        assert ship_cell["k"] == k and ship_cell["A"] == A and ship_cell["f"] == f and ship_cell["g"] == g

        # 1. Order d = ord_A(p)
        d_chk = 1
        while pow(P, d_chk, A) != 1:
            d_chk += 1
        assert d_chk == d

        # 2. Irreducibility & exact order A of g
        assert is_irreducible_rabin(f, P)
        pf_A = prime_factors(A)
        one = [1] + [0] * (d - 1)
        assert poly_pow_mod(g, A, f, P) == one
        assert all(poly_pow_mod(g, A // r, f, P) != one for r in pf_A)

        U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
        phi = len(U_A)
        K = phi // 960
        assert K == k and phi == 960 * k

        # 3. Enumerate mu_A and close3 pairs
        dlog, pows = {}, [None] * A
        cur = one[:]
        for i in range(A):
            t = tuple(cur)
            dlog[t] = i
            pows[i] = t
            cur = poly_mul_mod(cur, g, f, P)
        assert len(dlog) == A
        neg1 = tuple([(-1) % P] + [0] * (d - 1))
        c2 = 1 if neg1 in dlog else 0
        assert c2 == 1 and dlog[neg1] == A // 2

        close3 = set()
        for a in range(A):
            ga = pows[a]
            tgt = tuple(((-1 - ga[0]) % P,) + tuple((-ga[j]) % P for j in range(1, d)))
            if tgt in dlog:
                close3.add((a, dlog[tgt]))
        assert len(close3) == 3719
        if k == 2:
            assert all(a % 2 == 0 and b % 2 == 0 for a, b in close3)

        univ = {(A // 3, 2 * A // 3), (2 * A // 3, A // 3)}
        assert univ.issubset(close3)
        # Verify universal orbit has size 2 and is disjoint from extra
        univ_orb = set(((u * (A // 3)) % A, (u * (2 * A // 3)) % A) for u in U_A)
        assert univ_orb == univ
        extra = sorted(close3 - univ)
        extra_set = set(extra)
        assert len(extra) == 3717
        tot_extra += len(extra)

        if all(((P * a) % A, (P * b) % A) in extra_set for a, b in extra):
            frob_extra_ok += 1

        # 4. Hensel lifts mod p^2 and p^3
        G2 = hensel_lift_root(g, A, f, P, 2)
        G3 = hensel_lift_root(g, A, f, P, 3)
        p2, p3 = P * P, P * P * P
        pows2 = [one[:]]
        pows3 = [one[:]]
        for _ in range(A - 1):
            pows2.append(poly_mul_mod(pows2[-1], G2, f, p2))
            pows3.append(poly_mul_mod(pows3[-1], G3, f, p3))

        local_flag = {}
        flagged2, flagged3 = [], []
        for a, b in extra:
            s2 = [(pows2[a][j] + pows2[b][j] + (1 if j == 0 else 0)) % p2 for j in range(d)]
            if all(x == 0 for x in s2):
                flagged2.append((a, b))
                s3 = [(pows3[a][j] + pows3[b][j] + (1 if j == 0 else 0)) % p3 for j in range(d)]
                if all(x == 0 for x in s3):
                    flagged3.append((a, b))
                    local_flag[(a, b)] = 2
                else:
                    local_flag[(a, b)] = 1
            else:
                local_flag[(a, b)] = 0
        assert len(flagged2) == 6 and len(flagged3) == 0

        # 5. U_A orbits and exact local valuations
        seen = set()
        orb_size_hist = Counter()
        inter_hist = Counter()
        dg_hist = Counter()
        union_sz = 0
        over_orbits = []
        ord_reps = []
        recomputed_rows = {}

        for pair in extra:
            if pair in seen:
                continue
            a, b = pair
            orb = set(((u * a) % A, (u * b) % A) for u in U_A)
            inter = sorted(orb & extra_set)
            osz, isz = len(orb), len(inter)
            assert orb.isdisjoint(univ_orb)
            dg = isz * (phi // osz)
            orb_size_hist[osz] += 1
            inter_hist[isz] += 1
            union_sz += osz

            fl_in_orb = [x for x in inter if local_flag[x] > 0]
            is_over = 1 if fl_in_orb else 0
            if is_over:
                assert osz == 960 and isz == 14 and dg == 14 * K and len(fl_in_orb) == 2
                over_orbits.append((orb, inter))
                # Explicitly check EVERY pair in inter by summing local valuations over u in U_A
                for xa, xb in inter:
                    loc_v = Counter()
                    for u in U_A:
                        ua, ub = (u * xa) % A, (u * xb) % A
                        if (ua, ub) in extra_set:
                            loc_v[1 + local_flag[(ua, ub)]] += 1
                    assert loc_v == Counter({1: 12 * K, 2: 2 * K})
                    v61 = 12 * K * 1 + 2 * K * 2
                    assert v61 == 16 * K
                    recomputed_rows[(xa, xb)] = [xa, xb, dg, local_flag[(xa, xb)], 1, v61, osz, isz]
                    dg_hist[dg] += 1
            else:
                if len(ord_reps) < 3:
                    ord_reps.append((inter[0], dg))
                for xa, xb in inter:
                    recomputed_rows[(xa, xb)] = [xa, xb, dg, 0, 0, dg, osz, isz]
                    dg_hist[dg] += 1
            for x in inter:
                seen.add(x)

        assert len(over_orbits) == 3
        over_pairs = sorted(x for _, inter in over_orbits for x in inter)
        over_set = set(over_pairs)
        assert len(over_pairs) == 42
        over_pos = sum(len(orb) for orb, _ in over_orbits)
        assert over_pos == 2880
        if all(((P * a) % A, (P * b) % A) in over_set for a, b in over_pairs):
            frob_over_ok += 1

        # Verify S_3 symmetry links the 3 over-lift orbits
        orb_sets = [orb for orb, _ in over_orbits]
        rep0 = over_orbits[0][1][0]
        a0, b0 = rep0
        s3_imgs = [
            (a0, b0),
            (b0, a0),
            ((-a0) % A, (b0 - a0) % A),
            ((b0 - a0) % A, (-a0) % A),
            ((-b0) % A, (a0 - b0) % A),
            ((a0 - b0) % A, (-b0) % A),
        ]
        hit_orbs = {next(j for j, os in enumerate(orb_sets) if img in os) for img in s3_imgs}
        assert hit_orbs == {0, 1, 2}

        # Verify Frobenius swap u=61 on one over-lift orbit (exact-square explanation)
        swap_orbs = [
            j
            for j, (_, inter) in enumerate(over_orbits)
            if ((P * inter[0][0]) % A, (P * inter[0][1]) % A) == (inter[0][1], inter[0][0])
        ]
        assert len(swap_orbs) == 1

        # Verify 100% match against shipped rows
        assert len(ship_cell["rows"]) == 3717
        for row in ship_cell["rows"]:
            key = (row[0], row[1])
            assert recomputed_rows[key] == row
            tot_rows_matched += 1

        tot_over_actual += len(over_pairs)
        tot_ordinary += len(extra) - len(over_pairs)

        # 6. Direct F_61 polynomial gcd cross-check on 3 over-lift + 3 ordinary reps
        phi_fp = phi3720_fp if k == 1 else phi7440_fp
        check_gcd_pairs = [(inter[0], 14 * K) for _, inter in over_orbits] + ord_reps
        for (qa, qb), exp_dg in check_gcd_pairs:
            xa = x_pow_mod_poly(qa, phi_fp, P)
            xb = x_pow_mod_poly(qb, phi_fp, P)
            m = max(len(xa), len(xb), 1)
            tr = [
                ((xa[i] if i < len(xa) else 0) + (xb[i] if i < len(xb) else 0) + (1 if i == 0 else 0)) % P
                for i in range(m)
            ]
            g_poly = poly_gcd_fp(phi_fp, tr, P)
            assert len(g_poly) - 1 == exp_dg

        # 7. Exact split-prime CRT certification for ALL 42 over-lift pairs + 3 ordinary reps
        crt_bound = 2 * (3**phi)
        primes, M = find_split_primes(A, crt_bound)
        assert M > crt_bound
        crt_targets = over_pairs + [pair for pair, _ in ord_reps]
        res_lists = [[] for _ in crt_targets]
        for q in primes:
            w = prim_A_root_mod_q(A, q, pf_A)
            qpows = [1] * A
            for i in range(1, A):
                qpows[i] = (qpows[i - 1] * w) % q
            for ti, (ta, tb) in enumerate(crt_targets):
                prod = 1
                for u in U_A:
                    val = qpows[(u * ta) % A] + qpows[(u * tb) % A] + 1
                    if val >= q:
                        val -= q
                    if val >= q:
                        val -= q
                    prod = (prod * val) % q
                res_lists[ti].append(prod)

        exp_R = BASE_R**K
        for ti in range(len(over_pairs)):
            R, _ = crt_reconstruct(res_lists[ti], primes)
            assert R == exp_R
            v61, cof = p_adic_val(R, P)
            assert v61 == 16 * K and cof == C_VAL ** (2 * K)
            tot_over_crt_ok += 1

        for oi, (_, exp_dg) in enumerate(ord_reps):
            R, _ = crt_reconstruct(res_lists[len(over_pairs) + oi], primes)
            v61, _ = p_adic_val(R, P)
            assert v61 == exp_dg
            tot_ord_crt_ok += 1

        # 8. At k=1, also CRT-certify the index-2 fixed-subfield norm N_{K/Q} = +sqrt(base_R)
        if k == 1:
            sa, sb = over_orbits[swap_orbs[0]][1][0]
            cosets, cseen = [], set()
            for u in U_A:
                if u not in cseen:
                    cosets.append(u)
                    cseen.add(u)
                    cseen.add((P * u) % A)
            assert len(cosets) == 480
            sub_res = []
            for q in primes:
                w = prim_A_root_mod_q(A, q, pf_A)
                qpows = [1] * A
                for i in range(1, A):
                    qpows[i] = (qpows[i - 1] * w) % q
                prod = 1
                for u in cosets:
                    val = (qpows[(u * sa) % A] + qpows[(u * sb) % A] + 1) % q
                    prod = (prod * val) % q
                sub_res.append(prod)
            nk, _ = crt_reconstruct(sub_res, primes)
            assert nk == SQRT_BASE_R
            subfield_norm_ok = True

        assert dict(sorted(orb_size_hist.items())) == {8: 18, 16: 36, 60: 3, 120: 21, 240: 168, 480: 420, 960: 1095}
        assert dict(sorted(inter_hist.items())) == {1: 51, 2: 1617, 4: 81, 6: 6, 10: 3, 14: 3}
        assert sum(orb_size_hist.values()) == 1761
        assert union_sz == 1296540

        cell_summaries.append(
            {
                "k": k,
                "A": A,
                "d": d,
                "phi": phi,
                "K": K,
                "c2": c2,
                "c3": 3719,
                "extra": 3717,
                "orbits": 1761,
                "union": union_sz,
                "pos_gcd_union": union_sz + 2,
                "local_flagged_p2": 6,
                "local_flagged_p3": 0,
                "over_orbits": 3,
                "over_actual": 42,
                "over_pos": over_pos,
                "dg_over": 14 * K,
                "v61_over": 16 * K,
                "e_over": 2 * K,
                "ordinary_flag0": 3675,
                "crt_primes": len(primes),
                "crt_M_bits": M.bit_length(),
                "crt_bound_bits": crt_bound.bit_length(),
                "dg_hist": {str(key): val for key, val in sorted(dg_hist.items())},
            }
        )

    out = {
        "ok": True,
        "p": P,
        "A": [3720, 7440],
        "d": [2, 4],
        "c2": [1, 1],
        "phi": [960, 1920],
        "K": [1, 2],
        "c3": [3719, 3719],
        "extra": [3717, 3717],
        "total_extra": tot_extra,
        "rows_matched": tot_rows_matched,
        "orbits": [1761, 1761],
        "orbit_size_hist": {"8": 18, "16": 36, "60": 3, "120": 21, "240": 168, "480": 420, "960": 1095},
        "inter_hist": {"1": 51, "2": 1617, "4": 81, "6": 6, "10": 3, "14": 3},
        "union": [1296540, 1296540],
        "pos_gcd_union": [1296542, 1296542],
        "over_lift_orbits": [3, 3],
        "over_lift_actual": [42, 42],
        "over_lift_positive": [2880, 2880],
        "local_flagged_g": [6, 6],
        "orbit_mates_other_roots": [36, 36],
        "ordinary_flag0_v_eq_dg": [3675, 3675],
        "total_ordinary": tot_ordinary,
        "dg_over": [14, 28],
        "v61_over": [16, 32],
        "e_over": [2, 4],
        "ratio": "8/7",
        "frobenius_extra": f"{frob_extra_ok}/2",
        "frobenius_over": f"{frob_over_ok}/2",
        "over_crt_certified": f"{tot_over_crt_ok}/{tot_over_actual}",
        "ordinary_crt_spot_ok": f"{tot_ord_crt_ok}/6",
        "subfield_norm_square_ok": subfield_norm_ok,
        "C": str(C_VAL),
        "sqrt_base_R": str(SQRT_BASE_R),
        "rows_sha256": sha,
        "cells": cell_summaries,
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
