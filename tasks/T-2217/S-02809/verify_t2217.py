#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2217 (p=17, A=144k, k=1..8).

Independently rechecks from shipped t2217_rows.json:
  1. Rabin irreducibility certification of all 4 F_{17^d} moduli (d=2,4,6,8).
  2. For all 8 cells A=144k (k=1..8) at p=17: d=ord_A(17), phi(A), K=phi(A)/48,
     explicit primitive A-th root certification, full group mu_A (|mu_A|=A,
     powers/closure/inverses, -1 in mu_A iff 2|A), close2/close3 counts,
     universal zero-resultant pair separation, and Frobenius closure (8/8
     for both extra and over-lift sets).
  3. Hensel lifts g2 mod 17^2 and g3 mod 17^3 for all 8 cells, direct F_17[X]
     polynomial gcd(Phi_A mod 17, f_{a,b} mod 17) cross-checked against U_A
     root counting for ALL 1,428/1,428 extra pairs, branch valuation histograms
     mod 17^3, zero mixed U_A orbits, exact v_17 = dg proof for all 1,332
     unflagged extra pairs, and exact (2K at v=2, 2K at v=1) mixed-valuation
     structure for all 96 over-lift pairs.
  4. Complete U_A orbit catalog re-verification for all 8 cells (723 orbits,
     orbit counts, size/intersection histograms, union sizes, 3 over-lift
     orbits of size 48 and intersection 4 -> 144 positive over-lift pairs/cell),
     exhaustive 144^2 positive-gcd union check at base A=144, and exact
     primitive base inheritance Over(144k) = k * Over(144).
  5. Exact integer CRT resultants (product bound > 3^phi(A)) for ALL 96/96
     over-lift actual pairs confirming R = 17^(6K), independently cross-checked
     by non-splitting Euclidean polynomial resultant mod (2^61 - 1) across all
     8 cells and exact 48x48 Bareiss integer norm determinant at base (17,144).

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import time
from pathlib import Path

P = 17
KS = list(range(1, 9))
AS = [144 * k for k in KS]

EXPECTED_D = [2, 2, 6, 4, 4, 6, 6, 8]
EXPECTED_PHI = [48, 96, 144, 192, 192, 288, 288, 384]
EXPECTED_K = [1, 2, 3, 4, 4, 6, 6, 8]
EXPECTED_C3 = [71, 287, 71, 287, 83, 287, 71, 287]
EXPECTED_EXTRA = [69, 285, 69, 285, 81, 285, 69, 285]
EXPECTED_ORBITS = [39, 141, 39, 141, 42, 141, 39, 141]
EXPECTED_UNIONS = [1008, 10224, 1008, 10224, 1152, 10224, 1008, 10224]

HIST_ODD = {"4": 3, "8": 12, "12": 3, "24": 6, "48": 15}
HIST_EVEN = {"4": 3, "8": 12, "12": 3, "24": 6, "32": 9, "48": 15, "96": 93}
HIST_K5 = {"4": 3, "8": 12, "12": 3, "24": 6, "48": 18}
EXPECTED_SIZE_HISTS = [HIST_ODD, HIST_EVEN, HIST_ODD, HIST_EVEN, HIST_K5, HIST_EVEN, HIST_ODD, HIST_EVEN]

INTER_ODD = {"1": 15, "2": 21, "4": 3}
INTER_EVEN = {"1": 15, "2": 120, "4": 3, "6": 3}
INTER_K5 = {"1": 15, "2": 21, "4": 6}
EXPECTED_INTER_HISTS = [INTER_ODD, INTER_EVEN, INTER_ODD, INTER_EVEN, INTER_K5, INTER_EVEN, INTER_ODD, INTER_EVEN]


def is_prime_mr(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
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


def euler_phi(n: int) -> int:
    res = n
    for q in factorize(n):
        res = res // q * (q - 1)
    return res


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


def r_mul(a: tuple[int, ...], b: tuple[int, ...], h: list[int], mod: int, d: int) -> tuple[int, ...]:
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


def r_pow(base: tuple[int, ...], exp: int, h: list[int], mod: int, d: int) -> tuple[int, ...]:
    res = (1,) + (0,) * (d - 1)
    b = tuple(c % mod for c in base)
    while exp > 0:
        if exp & 1:
            res = r_mul(res, b, h, mod, d)
        exp >>= 1
        if exp:
            b = r_mul(b, b, h, mod, d)
    return res


def hensel_lift_root(g: tuple[int, ...], A: int, p: int, h: list[int], d: int, prec_target: int) -> tuple[int, ...]:
    cur = g
    prec = 1
    while prec < prec_target:
        nxt = min(2 * prec, prec_target)
        mod = p ** nxt
        invA = pow(A, -1, mod)
        xa = r_pow(cur, A, h, mod, d)
        e = ((xa[0] - 1) % mod,) + xa[1:]
        xe = r_mul(cur, e, h, mod, d)
        cur = tuple((cur[i] - invA * xe[i]) % mod for i in range(d))
        prec = nxt
    mod = p ** prec_target
    assert r_pow(cur, A, h, mod, d) == (1,) + (0,) * (d - 1)
    assert tuple(c % p for c in cur) == g
    return cur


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


def f_ab_poly(a: int, b: int, A: int) -> list[int]:
    s = (a + b) % A
    poly = [0] * (max(b, s) + 1)
    poly[0] += 1
    poly[b] += 1
    poly[s] += 1
    return ipoly_trim(poly)


def bareiss_norm_det(phi: list[int], f: list[int]) -> int:
    d = len(phi) - 1
    r = ipoly_mod_monic(f, phi)
    cols = []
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
    M = [[cols[j][i] for j in range(d)] for i in range(d)]
    prev_piv = 1
    sign = 1
    for k in range(d - 1):
        if M[k][k] == 0:
            swap_r = None
            for i in range(k + 1, d):
                if M[i][k] != 0:
                    swap_r = i
                    break
            if swap_r is None:
                return 0
            M[k], M[swap_r] = M[swap_r], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, d):
            for j in range(k + 1, d):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev_piv
        prev_piv = piv
    return sign * M[d - 1][d - 1]


def find_splitting_primes_composite(A: int, count: int, start_bits: int = 61) -> list[tuple[int, int]]:
    qfacs = list(factorize(A).keys())
    base = (1 << (start_bits - 1)) // A * A + 1
    if base <= (1 << (start_bits - 1)):
        base += A
    if base % 2 == 0:
        base += A
    step = 2 * A
    out = []
    q = base
    while len(out) < count:
        if is_prime_mr(q):
            exp = (q - 1) // A
            g = 2
            while True:
                w = pow(g, exp, q)
                if w != 1 and pow(w, A, q) == 1 and all(pow(w, A // r, q) != 1 for r in qfacs):
                    out.append((q, w))
                    break
                g += 1
        q += step
    return out


def res_phi_A_mod_splitting(A: int, u_list: list[int], a: int, b: int, q: int, w: int) -> int:
    s = (a + b) % A
    wp = [1] * A
    for k in range(1, A):
        wp[k] = (wp[k - 1] * w) % q
    acc = 1
    for u in u_list:
        acc = (acc * (1 + wp[(u * b) % A] + wp[(u * s) % A])) % q
    return acc


def exact_res_crt_composite(A: int, u_list: list[int], a: int, b: int, sprimes: list[tuple[int, int]]) -> int:
    M = 1
    R = 0
    for q, w in sprimes:
        rq = res_phi_A_mod_splitting(A, u_list, a, b, q, w)
        t = ((rq - R) % q) * pow(M, -1, q) % q
        R += M * t
        M *= q
    assert M > 3 ** len(u_list)
    return R


def poly_res_euclid_mod(f: list[int], g: list[int], q: int) -> int:
    f = [c % q for c in f]
    while f and f[-1] == 0:
        f.pop()
    g = [c % q for c in g]
    while g and g[-1] == 0:
        g.pop()
    res = 1
    while g:
        df = len(f) - 1
        dg = len(g) - 1
        if dg == 0:
            return (res * pow(g[0], df, q)) % q
        r = list(f)
        inv_lg = pow(g[-1], -1, q)
        while len(r) - 1 >= dg:
            c = (r.pop() * inv_lg) % q
            if c:
                sh = len(r) - dg
                for i in range(dg):
                    r[sh + i] = (r[sh + i] - c * g[i]) % q
        while r and r[-1] == 0:
            r.pop()
        if not r:
            return 0
        dr = len(r) - 1
        if (df * dg) & 1:
            res = (-res) % q
        res = (res * pow(g[-1], df - dr, q)) % q
        f, g = g, r
    return 0


def main():
    t0 = time.time()
    data = json.loads(Path(__file__).with_name("t2217_rows.json").read_text())

    # 1. Rabin-certify all 4 moduli
    moduli = data["moduli"]
    assert set(moduli.keys()) == {"2", "4", "6", "8"}
    for ds, h in moduli.items():
        assert is_irred_rabin(h, P, int(ds)), f"Rabin failed for d={ds}"

    cells = data["cells"]
    assert len(cells) == 8
    over_by_A: dict[int, list[dict]] = {}
    for rec in data["over_pairs"]:
        over_by_A.setdefault(rec["A"], []).append(rec)

    q_nonsplit = (1 << 61) - 1
    assert is_prime_mr(q_nonsplit)

    base_over_144 = [tuple(x) for x in data["base_over_pairs_144"]]
    assert len(base_over_144) == 12
    assert all(math.gcd(math.gcd(a, b), 144) == 1 for a, b in base_over_144)

    total_extra = 0
    total_over_actual = 0
    total_over_u1 = 0
    total_unflagged = 0
    total_fp_gcd_checked = 0
    total_orbits = 0
    frob_extra_ok = 0
    frob_over_ok = 0
    bareiss_144_ok = False
    exhaustive_144_union_ok = False
    euclid_crosschecks = 0

    for idx, cell in enumerate(cells):
        k = KS[idx]
        A = 144 * k
        assert cell["k"] == k and cell["A"] == A and cell["p"] == P
        d = ord_mod(P, A)
        phi = euler_phi(A)
        K = phi // 48
        assert d == EXPECTED_D[idx] and phi == EXPECTED_PHI[idx] and K == EXPECTED_K[idx]
        assert cell["d"] == d and cell["phi"] == phi and cell["K"] == K

        h = moduli[str(d)]
        g = tuple(cell["g"])
        one = (1,) + (0,) * (d - 1)
        neg_one = (P - 1,) + (0,) * (d - 1)

        # Certify g has exact order A and build mu_A with explicit inverses and closure
        pows = [one]
        for _ in range(1, A):
            pows.append(r_mul(pows[-1], g, h, P, d))
        assert r_mul(pows[-1], g, h, P, d) == one
        for q in factorize(A):
            assert pows[A // q] != one
        elem_to_k = {e: j for j, e in enumerate(pows)}
        assert len(elem_to_k) == A
        for j in range(A):
            assert r_mul(pows[j], pows[(-j) % A], h, P, d) == one
        has_neg1 = neg_one in elem_to_k
        assert has_neg1 == (A % 2 == 0)
        assert cell["c2"] == (1 if has_neg1 else 0)

        # Enumerate close3 pairs over (Z/AZ)^2
        univ_pairs = set()
        extra_pairs = set()
        for b in range(A):
            gb = pows[b]
            tgt = ((-1 - gb[0]) % P,) + tuple((-c) % P for c in gb[1:])
            s = elem_to_k.get(tgt)
            if s is not None:
                a = (s - b) % A
                if (a == A // 3 and b == A // 3) or (a == 2 * A // 3 and b == 2 * A // 3):
                    univ_pairs.add((a, b))
                else:
                    extra_pairs.add((a, b))
        assert len(univ_pairs) == 2
        assert len(univ_pairs) + len(extra_pairs) == EXPECTED_C3[idx] == cell["c3"]
        assert len(extra_pairs) == EXPECTED_EXTRA[idx] == cell["extra"]

        # Hensel lifts mod 17^2 and mod 17^3
        g2 = hensel_lift_root(g, A, P, h, d, 2)
        g3 = hensel_lift_root(g, A, P, h, d, 3)
        assert tuple(c % (P * P) for c in g3) == g2
        p2 = P * P
        p3 = p2 * P
        pows3 = [one]
        for _ in range(1, A):
            pows3.append(r_mul(pows3[-1], g3, h, p3, d))
        assert r_mul(pows3[-1], g3, h, p3, d) == one

        u_list = [u for u in range(1, A) if math.gcd(u, A) == 1]
        assert len(u_list) == phi

        # Direct F_17[X] polynomial gcd(Phi_A mod 17, f_{a,b} mod 17) + mod 17^3 branch valuation for ALL extra pairs
        phi_poly = cyclotomic_poly(A)
        phi_mod_p = [c % P for c in phi_poly]

        over_any = set()
        over_u1 = set()
        pair_meta = {}
        for a, b in sorted(extra_pairs):
            s = (a + b) % A
            dg = 0
            v2_cnt = 0
            v3_cnt = 0
            u1_lifts = False
            for u in u_list:
                ub = (u * b) % A
                us = (u * s) % A
                e1 = pows3[ub]
                e2 = pows3[us]
                c0 = (1 + e1[0] + e2[0]) % p3
                if c0 % P != 0 or any((e1[i] + e2[i]) % P != 0 for i in range(1, d)):
                    continue
                dg += 1
                if c0 % p2 == 0 and all((e1[i] + e2[i]) % p2 == 0 for i in range(1, d)):
                    if c0 == 0 and all((e1[i] + e2[i]) % p3 == 0 for i in range(1, d)):
                        v3_cnt += 1
                    else:
                        v2_cnt += 1
                    if u == 1:
                        u1_lifts = True
            assert v3_cnt == 0
            # Cross-check direct F_17[X] polynomial gcd degree == dg
            fab = f_ab_poly(a, b, A)
            gpoly = fp_poly_gcd(phi_mod_p, fab, P)
            assert len(gpoly) - 1 == dg
            total_fp_gcd_checked += 1
            pair_meta[(a, b)] = (dg, v2_cnt, u1_lifts)
            if v2_cnt > 0:
                over_any.add((a, b))
            if u1_lifts:
                over_u1.add((a, b))

        assert len(over_any) == 12 and len(over_u1) == 6
        assert sorted(over_any) == sorted((k * a0, k * b0) for a0, b0 in base_over_144)

        # Frobenius closure
        assert all(((P * a) % A, (P * b) % A) in extra_pairs for a, b in extra_pairs)
        assert all(((P * a) % A, (P * b) % A) in over_any for a, b in over_any)
        frob_extra_ok += 1
        frob_over_ok += 1

        # Complete U_A orbit catalog verification
        seen_orbits = set()
        size_hist: dict[str, int] = {}
        inter_hist: dict[str, int] = {}
        union_all = set()
        over_orbits = []
        catalog = []
        for a, b in sorted(extra_pairs):
            orb = frozenset(((u * a) % A, (u * b) % A) for u in u_list)
            if orb in seen_orbits:
                continue
            seen_orbits.add(orb)
            rep = min(orb & extra_pairs)
            sz = len(orb)
            inter = len(orb & extra_pairs)
            dg, v2_cnt, _ = pair_meta[rep]
            is_over = 1 if v2_cnt > 0 else 0
            # Zero mixed orbits
            assert len(orb & over_any) == (inter if is_over else 0)
            size_hist[str(sz)] = size_hist.get(str(sz), 0) + 1
            inter_hist[str(inter)] = inter_hist.get(str(inter), 0) + 1
            union_all |= orb
            if is_over:
                assert sz == 48 and inter == 4 and dg == 4 * K and v2_cnt == 2 * K
                over_orbits.append((sz, inter))
            catalog.append([rep[0], rep[1], sz, inter, dg, is_over])

        assert len(catalog) == EXPECTED_ORBITS[idx] == cell["orbits_count"]
        assert len(union_all) == EXPECTED_UNIONS[idx] == cell["union_size"]
        assert size_hist == EXPECTED_SIZE_HISTS[idx] == cell["size_hist"]
        assert inter_hist == EXPECTED_INTER_HISTS[idx] == cell["inter_hist"]
        assert over_orbits == [(48, 4), (48, 4), (48, 4)]
        assert catalog == data["orbit_catalogs"][str(A)]
        total_orbits += len(catalog)

        # Exhaustive 144^2 positive-gcd union check at base A=144
        if A == 144:
            pos_gcd_144 = set()
            for a in range(144):
                for b in range(144):
                    if (a, b) in univ_pairs:
                        continue
                    s = (a + b) % 144
                    # Pair (a,b) shares root with Phi_144 mod 17 iff exists u in U_144 with 1 + g^{ub} + g^{us} = 0
                    # Equivalently (u*a, u*b) in extra_pairs -> check directly via pows!
                    hit = False
                    for u in u_list:
                        e1 = pows[(u * b) % 144]
                        e2 = pows[(u * s) % 144]
                        if (1 + e1[0] + e2[0]) % P == 0 and (e1[1] + e2[1]) % P == 0:
                            hit = True
                            break
                    if hit:
                        pos_gcd_144.add((a, b))
            assert pos_gcd_144 == union_all and len(pos_gcd_144) == 1008
            exhaustive_144_union_ok = True

        # Exact integer CRT resultant for ALL 12 over-lift pairs
        bits_needed = math.ceil(phi * math.log2(3)) + 2
        n_primes = (bits_needed + 59) // 60 + 1
        sprimes = find_splitting_primes_composite(A, n_primes, 61)
        exact_target = P ** (6 * K)
        shipped_over = over_by_A[A]
        assert len(shipped_over) == 12
        for rec in shipped_over:
            a, b = rec["a"], rec["b"]
            assert (a, b) in over_any
            dg, v2_cnt, u1_lifts = pair_meta[(a, b)]
            assert dg == 4 * K and v2_cnt == 2 * K and rec["dg"] == dg and rec["v_17"] == 6 * K
            R = exact_res_crt_composite(A, u_list, a, b, sprimes)
            assert R == exact_target and str(R) == rec["R"]

        # Independent non-splitting Euclidean resultant mod (2^61 - 1) on pair 0 of each cell
        a0, b0 = sorted(over_any)[0]
        fab0 = f_ab_poly(a0, b0, A)
        assert (q_nonsplit - 1) % A != 0
        assert poly_res_euclid_mod(phi_poly, fab0, q_nonsplit) == exact_target % q_nonsplit
        euclid_crosschecks += 1

        # Independent exact 48x48 Bareiss integer norm determinant at base A=144
        if A == 144:
            det_144 = bareiss_norm_det(phi_poly, fab0)
            assert det_144 == P ** 6 == 24137569
            bareiss_144_ok = True

        total_extra += len(extra_pairs)
        total_over_actual += len(over_any)
        total_over_u1 += len(over_u1)
        total_unflagged += len(extra_pairs) - len(over_any)

    assert total_extra == 1428 and total_over_actual == 96 and total_unflagged == 1332
    assert total_over_u1 == 48 and total_fp_gcd_checked == 1428
    assert frob_extra_ok == 8 and frob_over_ok == 8 and euclid_crosschecks == 8
    assert bareiss_144_ok and exhaustive_144_union_ok

    out = {
        "task": "T-2217",
        "verdict": "supports",
        "p": P,
        "cells_verified": 8,
        "rabin_moduli_certified": 4,
        "d_list": EXPECTED_D,
        "phi_list": EXPECTED_PHI,
        "K_list": EXPECTED_K,
        "c3_list": EXPECTED_C3,
        "universal_per_cell": 2,
        "extra_list": EXPECTED_EXTRA,
        "total_extra_pairs": total_extra,
        "over_actual_per_cell": 12,
        "over_u1_per_cell": 6,
        "total_over_actual_pairs": total_over_actual,
        "total_over_u1_pairs": total_over_u1,
        "total_unflagged_extra_pairs": total_unflagged,
        "over_orbits_per_cell": 3,
        "over_positive_pairs_per_cell": 144,
        "orbits_list": EXPECTED_ORBITS,
        "total_orbits_verified": total_orbits,
        "union_sizes": EXPECTED_UNIONS,
        "dg_list": [4 * K for K in EXPECTED_K],
        "v17_list": [6 * K for K in EXPECTED_K],
        "exact_R_17_pow_6K_count": total_over_actual,
        "fp_gcd_pairs_checked": total_fp_gcd_checked,
        "euclid_nonsplit_crosschecks": euclid_crosschecks,
        "bareiss_base144_ok": bareiss_144_ok,
        "exhaustive_144_union_ok": exhaustive_144_union_ok,
        "frob_extra_ok": frob_extra_ok,
        "frob_over_ok": frob_over_ok,
        "mixed_orbits": 0,
        "all_checks_passed": True,
        "elapsed_s": round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
