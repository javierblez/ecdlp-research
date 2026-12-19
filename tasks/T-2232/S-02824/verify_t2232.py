#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2232 (p=13, A=183k, k=1..5).

Independently rechecks from shipped t2232_rows.json:
  1. Rabin irreducibility certification of both F_{13^d} moduli (d=3, 12).
  2. For all 5 cells A=183k (k=1..5) at p=13: d=ord_A(13), phi(A), K=phi(A)/120,
     explicit primitive A-th root certification, full group mu_A (|mu_A|=A,
     powers/inverses/closure, -1 in mu_A iff 2|A), close2/close3 counts,
     universal zero-resultant pair separation, and Frobenius closure (5/5 for
     extra, over-lift, and local-lift sets).
  3. Hensel lifts g2 mod 13^2 and g3 mod 13^3 for all 5 cells, direct F_13[X]
     polynomial gcd(Phi_A mod 13, f_{a,b} mod 13) cross-checked against U_A
     root counting for ALL 507/507 extra pairs, mod 13^3 branch valuations
     proving (3K at v=2, 6K at v=1, 0 at v>=3) for all 90 over-lift pairs and
     zero local lifting across U_A for all 417 non-over-lift pairs.
  4. Direct exact integer CRT resultants (product bound > 3^phi(A)) for ALL
     507/507 extra pairs: confirming exact R = (13^12 * 61^3)^K = 13^(12K)*61^(3K)
     on all 90/90 over-lift pairs (0 counterexamples), and exact v_13(R) = dg
     and v_61(R) = 0 on all 417/417 non-over-lift pairs (0 counterexamples).
  5. Independent non-splitting Euclidean polynomial resultant mod (2^61 - 45)
     across all 5 cells, exact 120x120 Bareiss integer norm determinant at base
     (13, 183) plus exact factorization Res(Phi_183, Phi_3) = 61^2 and
     Res(Phi_183, f/Phi_3) = 13^12 * 61, and algebraic 61-adic double-root
     mechanism (Phi_3 | f_{a,b}, a^2 + ab + b^2 = 0 mod 61, 60:60 split on
     each reciprocal base over-lift orbit).
  6. Complete U_A orbit catalog re-verification for all 5 cells (155 orbits,
     orbit counts, size/intersection histograms, union sizes, 2 over-lift orbits
     of size 120 and intersection 9 -> 240 positive over-lift pairs/cell),
     exact base inheritance OverUnion(183k) = k * OverUnion(183), and exhaustive
     183^2 positive-gcd union verification at base A=183.

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
from pathlib import Path

P = 13
KS = [1, 2, 3, 4, 5]
AS = [183 * k for k in KS]

EXPECTED_D = [3, 3, 3, 3, 12]
EXPECTED_C2 = [0, 1, 0, 1, 0]
EXPECTED_PHI = [120, 120, 360, 240, 480]
EXPECTED_K = [1, 1, 3, 2, 4]
EXPECTED_C3 = [26, 80, 134, 251, 26]
EXPECTED_EXTRA = [24, 78, 132, 249, 24]
EXPECTED_ORBITS = [4, 22, 40, 85, 4]
EXPECTED_UNIONS = [360, 2520, 13320, 15516, 360]

EXPECTED_SIZE_HISTS = [
    {"60": 2, "120": 2},
    {"60": 2, "120": 20},
    {"60": 2, "120": 2, "360": 36},
    {"4": 9, "60": 2, "120": 20, "240": 54},
    {"60": 2, "120": 2},
]
EXPECTED_INTER_HISTS = [
    {"3": 2, "9": 2},
    {"3": 20, "9": 2},
    {"3": 38, "9": 2},
    {"1": 9, "3": 74, "9": 2},
    {"3": 2, "9": 2},
]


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


def valuation(n: int, prime: int) -> int:
    v = 0
    while n % prime == 0:
        v += 1
        n //= prime
    return v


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
            swap_r = next((i for i in range(k + 1, d) if M[i][k] != 0), None)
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


def exact_res_crt_composite(A: int, u_list: list[int], a: int, b: int, sprimes_wp: list[tuple[int, list[int]]]) -> int:
    s = (a + b) % A
    M = 1
    R = 0
    for q, wp in sprimes_wp:
        acc = 1
        for u in u_list:
            acc = (acc * (1 + wp[(u * b) % A] + wp[(u * s) % A])) % q
        t = ((acc - R) % q) * pow(M, -1, q) % q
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
    data = json.loads(Path(__file__).with_name("t2232_rows.json").read_text())

    # 1. Rabin-certify both moduli
    moduli = data["moduli"]
    assert set(moduli.keys()) == {"3", "12"}
    for ds, h in moduli.items():
        assert is_irred_rabin(h, P, int(ds)), f"Rabin failed for d={ds}"

    cells = data["cells"]
    assert len(cells) == 5
    over_by_A: dict[int, list[dict]] = {}
    for rec in data["over_pairs"]:
        over_by_A.setdefault(rec["A"], []).append(rec)

    q_nonsplit = (1 << 61) - 45  # gcd(q-1, 915) == 1
    assert is_prime_mr(q_nonsplit)

    base_over_183 = [tuple(x) for x in data["base_over_pairs_183"]]
    assert len(base_over_183) == 18
    assert all(math.gcd(math.gcd(a, b), 183) == 1 for a, b in base_over_183)
    u183 = [u for u in range(1, 183) if math.gcd(u, 183) == 1]
    base_over_union_183 = set(((u * a) % 183, (u * b) % 183) for a, b in base_over_183 for u in u183)
    assert len(base_over_union_183) == 240

    total_extra = 0
    total_over_actual = 0
    total_over_u1 = 0
    total_over_mates = 0
    total_unflagged = 0
    total_fp_gcd_checked = 0
    total_crt_checked = 0
    total_orbits = 0
    frob_extra_ok = 0
    frob_over_ok = 0
    frob_u1_ok = 0
    inheritance_ok = 0
    euclid_crosschecks = 0
    bareiss_base183_ok = False
    cofactor61_mechanism_ok = False
    exhaustive_183_union_ok = False
    counterexamples = 0

    for idx, cell in enumerate(cells):
        k = KS[idx]
        A = 183 * k
        assert cell["k"] == k and cell["A"] == A and cell["p"] == P
        d = ord_mod(P, A)
        phi = euler_phi(A)
        K = phi // 120
        assert d == EXPECTED_D[idx] and phi == EXPECTED_PHI[idx] and K == EXPECTED_K[idx]
        assert cell["d"] == d and cell["phi"] == phi and cell["K"] == K

        h = moduli[str(d)]
        g = tuple(cell["g"])
        one = (1,) + (0,) * (d - 1)
        neg_one = (P - 1,) + (0,) * (d - 1)

        # Certify g has exact order A and full group mu_A (powers, inverses, closure, -1 iff 2|A)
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
            assert r_mul(pows[j], pows[(7 * j + 13) % A], h, P, d) == pows[(8 * j + 13) % A]
        has_neg1 = neg_one in elem_to_k
        assert has_neg1 == (A % 2 == 0)
        assert cell["c2"] == EXPECTED_C2[idx] == (1 if has_neg1 else 0)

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

        # Hensel lifts mod 13^2 and mod 13^3
        g2 = hensel_lift_root(g, A, P, h, d, 2)
        g3 = hensel_lift_root(g, A, P, h, d, 3)
        assert list(g2) == cell["g2"]
        assert tuple(c % (P * P) for c in g3) == g2
        p2 = P * P
        p3 = p2 * P
        pows3 = [one]
        for _ in range(1, A):
            pows3.append(r_mul(pows3[-1], g3, h, p3, d))
        assert r_mul(pows3[-1], g3, h, p3, d) == one

        u_list = [u for u in range(1, A) if math.gcd(u, A) == 1]
        assert len(u_list) == phi

        # Prepare splitting primes for exact integer CRT across ALL extra pairs
        bits_needed = math.ceil(phi * math.log2(3)) + 2
        n_primes = (bits_needed + 59) // 60 + 1
        sprimes = find_splitting_primes_composite(A, n_primes, 61)
        sprimes_wp = []
        for q, w in sprimes:
            wp = [1] * A
            for j in range(1, A):
                wp[j] = (wp[j - 1] * w) % q
            sprimes_wp.append((q, wp))

        phi_poly = cyclotomic_poly(A)
        phi_mod_p = [c % P for c in phi_poly]
        exact_target = (13 ** 12 * 61 ** 3) ** K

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
                e1 = pows3[(u * b) % A]
                e2 = pows3[(u * s) % A]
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
            # Direct F_13[X] polynomial gcd degree cross-check
            fab = f_ab_poly(a, b, A)
            gpoly = fp_poly_gcd(phi_mod_p, fab, P)
            assert len(gpoly) - 1 == dg
            total_fp_gcd_checked += 1

            # Direct exact integer CRT resultant on EVERY extra pair
            R = exact_res_crt_composite(A, u_list, a, b, sprimes_wp)
            v13 = valuation(R, 13)
            v61 = valuation(R, 61)
            total_crt_checked += 1

            if v2_cnt > 0:
                over_any.add((a, b))
                if not (dg == 9 * K and v2_cnt == 3 * K and v13 == 12 * K and v61 == 3 * K and R == exact_target):
                    counterexamples += 1
            else:
                if not (not u1_lifts and v13 == dg and v61 == 0):
                    counterexamples += 1
            if u1_lifts:
                over_u1.add((a, b))
            pair_meta[(a, b)] = (dg, v2_cnt, u1_lifts, v13, v61, R)

        assert counterexamples == 0
        assert len(over_any) == 18 and len(over_u1) == 6

        # Exact base inheritance: k | (a, b), OverUnion(183k) == k * OverUnion(183), and unit-scaled actual pairs
        assert all(a % k == 0 and b % k == 0 for a, b in over_any)
        over_union = set(((u * a) % A, (u * b) % A) for a, b in over_any for u in u_list)
        assert over_union == set((k * a0, k * b0) for a0, b0 in base_over_union_183)
        reduced_over = set((a // k, b // k) for a, b in over_any)
        assert any(set(((u * a0) % 183, (u * b0) % 183) for a0, b0 in base_over_183) == reduced_over for u in u183)
        inheritance_ok += 1

        # Frobenius closure for extra, over-lift, and local-lift sets
        assert all(((P * a) % A, (P * b) % A) in extra_pairs for a, b in extra_pairs)
        assert all(((P * a) % A, (P * b) % A) in over_any for a, b in over_any)
        assert all(((P * a) % A, (P * b) % A) in over_u1 for a, b in over_u1)
        frob_extra_ok += 1
        frob_over_ok += 1
        frob_u1_ok += 1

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
            act = orb & extra_pairs
            rep = min(act)
            sz = len(orb)
            inter = len(act)
            dg, v2_cnt, _, v13, v61, _ = pair_meta[rep]
            is_over = 1 if v2_cnt > 0 else 0
            assert len(orb & over_any) == (inter if is_over else 0)
            size_hist[str(sz)] = size_hist.get(str(sz), 0) + 1
            inter_hist[str(inter)] = inter_hist.get(str(inter), 0) + 1
            union_all |= orb
            if is_over:
                assert sz == 120 and inter == 9 and dg == 9 * K and v2_cnt == 3 * K and v13 == 12 * K and v61 == 3 * K
                over_orbits.append((sz, inter))
            catalog.append([rep[0], rep[1], sz, inter, dg, v13, v61, is_over])

        assert len(catalog) == EXPECTED_ORBITS[idx] == cell["orbits_count"]
        assert len(union_all) == EXPECTED_UNIONS[idx] == cell["union_size"]
        assert size_hist == EXPECTED_SIZE_HISTS[idx] == cell["size_hist"]
        assert inter_hist == EXPECTED_INTER_HISTS[idx] == cell["inter_hist"]
        assert over_orbits == [(120, 9), (120, 9)]
        assert catalog == data["orbit_catalogs"][str(A)]
        total_orbits += len(catalog)

        # Verify all 18 shipped over_pairs rows for this cell
        shipped_over = over_by_A[A]
        assert len(shipped_over) == 18
        for rec in shipped_over:
            a, b = rec["a"], rec["b"]
            assert (a, b) in over_any
            dg, v2_cnt, u1_lifts, v13, v61, R = pair_meta[(a, b)]
            assert rec["dg"] == dg == 9 * K
            assert rec["v13"] == v13 == 12 * K
            assert rec["v61"] == v61 == 3 * K
            assert rec["v2_roots"] == v2_cnt == 3 * K
            assert rec["v1_roots"] == dg - v2_cnt == 6 * K
            assert rec["u1_lifts"] == u1_lifts
            assert rec["R"] == str(R) == str(exact_target)

        # Non-splitting Euclidean polynomial resultant mod (2^61 - 45) on pair 0 of each cell
        a0, b0 = sorted(over_any)[0]
        fab0 = f_ab_poly(a0, b0, A)
        assert (q_nonsplit - 1) % A != 0
        assert poly_res_euclid_mod(phi_poly, fab0, q_nonsplit) == exact_target % q_nonsplit
        euclid_crosschecks += 1

        # Base A=183 deep checks: Bareiss 120x120 determinant, 61^3 mechanism, exhaustive 183^2 positive-gcd union
        if A == 183:
            phi3 = [1, 1, 1]
            det_full = bareiss_norm_det(phi_poly, fab0)
            det_phi3 = bareiss_norm_det(phi_poly, phi3)
            det_quot = bareiss_norm_det(phi_poly, ipoly_div_exact(fab0, phi3))
            assert det_full == 13 ** 12 * 61 ** 3 == 5288222659185859861
            assert det_phi3 == 61 ** 2 == 3721
            assert det_quot == 13 ** 12 * 61 == 1421183192471341
            assert det_phi3 * det_quot == det_full
            bareiss_base183_ok = True

            # Verify Phi_3 | f_{a,b} over Z, a^2+ab+b^2=0 mod 61, and 60:60 double-root split across both reciprocal orbits
            base_orbs = []
            seen_b = set()
            for a, b in base_over_183:
                fab = f_ab_poly(a, b, 183)
                _ = ipoly_div_exact(fab, phi3)
                assert (a * a + a * b + b * b) % 61 == 0
                orb = frozenset(((u * a) % 183, (u * b) % 183) for u in u183)
                if orb not in seen_b:
                    seen_b.add(orb)
                    base_orbs.append(orb)
            assert len(base_orbs) == 2
            assert frozenset((b, a) for a, b in base_orbs[0]) == base_orbs[1]
            for orb in base_orbs:
                c13 = c47 = 0
                for a, b in orb:
                    s = (a + b) % 183
                    d13 = (b * pow(13, (b - 1) % 3, 61) + s * pow(13, (s - 1) % 3, 61)) % 61
                    d47 = (b * pow(47, (b - 1) % 3, 61) + s * pow(47, (s - 1) % 3, 61)) % 61
                    assert (d13 == 0) != (d47 == 0)
                    if d13 == 0:
                        c13 += 1
                    else:
                        c47 += 1
                assert c13 == 60 and c47 == 60
            cofactor61_mechanism_ok = True

            # Exhaustive 183^2 positive-gcd union check
            pos_gcd_183 = set()
            for a in range(183):
                for b in range(183):
                    if (a, b) in univ_pairs:
                        continue
                    s = (a + b) % 183
                    for u in u183:
                        e1 = pows[(u * b) % 183]
                        e2 = pows[(u * s) % 183]
                        if (1 + e1[0] + e2[0]) % P == 0 and (e1[1] + e2[1]) % P == 0 and (e1[2] + e2[2]) % P == 0:
                            pos_gcd_183.add((a, b))
                            break
            assert pos_gcd_183 == union_all and len(pos_gcd_183) == 360
            exhaustive_183_union_ok = True

        total_extra += len(extra_pairs)
        total_over_actual += len(over_any)
        total_over_u1 += len(over_u1)
        total_over_mates += len(over_any) - len(over_u1)
        total_unflagged += len(extra_pairs) - len(over_any)

    assert total_extra == 507 and total_over_actual == 90 and total_unflagged == 417
    assert total_over_u1 == 30 and total_over_mates == 60
    assert total_fp_gcd_checked == 507 and total_crt_checked == 507
    assert total_orbits == 155
    assert frob_extra_ok == 5 and frob_over_ok == 5 and frob_u1_ok == 5
    assert inheritance_ok == 5 and euclid_crosschecks == 5
    assert bareiss_base183_ok and cofactor61_mechanism_ok and exhaustive_183_union_ok
    assert counterexamples == 0

    out = {
        "task": "T-2232",
        "verdict": "supports",
        "p": P,
        "cells_verified": 5,
        "rabin_moduli_certified": 2,
        "d_list": EXPECTED_D,
        "c2_list": EXPECTED_C2,
        "phi_list": EXPECTED_PHI,
        "K_list": EXPECTED_K,
        "c3_list": EXPECTED_C3,
        "universal_per_cell": 2,
        "extra_list": EXPECTED_EXTRA,
        "total_extra_pairs": total_extra,
        "over_actual_per_cell": 18,
        "over_u1_per_cell": 6,
        "over_mates_per_cell": 12,
        "total_over_actual_pairs": total_over_actual,
        "total_over_u1_pairs": total_over_u1,
        "total_over_mate_pairs": total_over_mates,
        "total_unflagged_extra_pairs": total_unflagged,
        "over_orbits_per_cell": 2,
        "over_positive_pairs_per_cell": 240,
        "orbits_list": EXPECTED_ORBITS,
        "total_orbits_verified": total_orbits,
        "union_sizes": EXPECTED_UNIONS,
        "dg_list": [9 * K for K in EXPECTED_K],
        "v13_list": [12 * K for K in EXPECTED_K],
        "v61_list": [3 * K for K in EXPECTED_K],
        "v2_roots_list": [3 * K for K in EXPECTED_K],
        "v1_roots_list": [6 * K for K in EXPECTED_K],
        "exact_R_13_12_61_3_pow_K_count": total_over_actual,
        "fp_gcd_pairs_checked": total_fp_gcd_checked,
        "crt_exact_pairs_checked": total_crt_checked,
        "non_over_v13_eq_dg_and_v61_eq_0_count": total_unflagged,
        "euclid_nonsplit_crosschecks": euclid_crosschecks,
        "bareiss_base183_ok": bareiss_base183_ok,
        "cofactor61_mechanism_ok": cofactor61_mechanism_ok,
        "exhaustive_183_union_ok": exhaustive_183_union_ok,
        "inheritance_ok": inheritance_ok,
        "frob_extra_ok": frob_extra_ok,
        "frob_over_ok": frob_over_ok,
        "frob_u1_ok": frob_u1_ok,
        "mixed_orbits": 0,
        "counterexamples": counterexamples,
        "all_checks_passed": True,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
