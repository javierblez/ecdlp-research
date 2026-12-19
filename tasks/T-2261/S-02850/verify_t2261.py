#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2261:
Eighth base over-lift family from primitive root (103, 624):
p = 103, A = 624*k (k = 1..2; A = 624, 1248).

Independently rechecks from shipped t2261_rows.json:
  1. Primality of p=103 and auxiliary factor q_aux=4998431569 (q_aux == 1 mod 624,
     625 mod 1248), exact base_R = 103^4 * 4998431569^2 = 2812007018964066616881901441
     = 53028360515521^2 (not a pure power of 103).
  2. For both cells A in {624, 1248}: d = ord_A(103) = [2, 4], phi = [192, 384],
     K = phi(A)/phi(624) = [1, 2]; Rabin irreducibility of F_{103^d} moduli;
     primitive A-th roots g; full mu_A (|mu_A|=A, inverses, multiplication closure,
     (-1 in mu_A) iff 2|A); exact root_gcd_deg == 26.
  3. Complete close2/close3 enumeration (c2=[1,1], c3=[26,26], univ=[2,2], extra=[24,24]),
     independent Hensel lift check of g2 mod (f, 103^2), local lift flags on all 48
     extra pairs (12/cell lifted = 24 total, 12/cell non-lifted = 24 total).
  4. Direct polynomial deg gcd(Phi_A, X^a + X^b + 1) mod 103 AND U_A root count on all
     48 extra pairs, non-actual U_A translates across all 24 orbits, and 50 deterministic
     non-union pairs (confirming deg gcd == 0 outside the 1,512-pair orbit union).
  5. Exact CRT resultant R = Res(Phi_A, X^a + X^b + 1) = Res(Phi_A, f_{(a-b)%A, b})
     (with CRT prime product > 2 * 3^phi(A)) and exact v_103(R) on ALL 48 extra pairs
     plus explicit U_A-invariance checks on every orbit:
       - 24/24 over-lift pairs: lift_flag=1, dg=2K, v_103=4K, ratio=2, e=2K,
         R == (103^4 * 4998431569^2)^K;
       - 24/24 other extra pairs: lift_flag=0, exact v_103 == dg (0 other over-lifts).
  6. Frobenius closure 2/2 for extra and over-lift sets; complete U_A orbit catalogs
     ([12,12] orbits, size hist {24:3, 96:3, 192:6}, intersection hist {2:12},
     union sizes [1512,1512], 6 over-lift orbits/cell with union [1152,1152]).

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
from pathlib import Path

P = 103
P2 = P * P
BASE_A = 624
AUX_PRIME = 4998431569
BASE_R = (P**4) * (AUX_PRIME**2)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def factorize(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def prime_factors(n):
    return sorted(factorize(n).keys())


def euler_phi(n):
    res = n
    for q in prime_factors(n):
        res = res // q * (q - 1)
    return res


def mult_order(a, m):
    a %= m
    assert math.gcd(a, m) == 1
    phi = euler_phi(m)
    d = phi
    for q in prime_factors(phi):
        while d % q == 0 and pow(a, d // q, m) == 1:
            d //= q
    return d


def p_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def p_add(a, b, mod):
    n = max(len(a), len(b))
    c = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    return p_trim(c)


def p_sub(a, b, mod):
    n = max(len(a), len(b))
    c = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    return p_trim(c)


def p_mul(a, b, mod):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    c[i + j] = (c[i + j] + ai * bj) % mod
    return p_trim(c)


def p_mod_monic(a, m, mod):
    a = [x % mod for x in a]
    p_trim(a)
    dm = len(m) - 1
    assert m[-1] % mod == 1
    while len(a) - 1 >= dm:
        coeff = a[-1]
        sh = len(a) - 1 - dm
        if coeff:
            for i in range(dm):
                a[sh + i] = (a[sh + i] - coeff * m[i]) % mod
        a.pop()
        p_trim(a)
    return a


def p_mulmod(a, b, m, mod):
    return p_mod_monic(p_mul(a, b, mod), m, mod)


def p_powmod(base, exp, m, mod):
    res = [1]
    b = p_mod_monic(base, m, mod)
    while exp > 0:
        if exp & 1:
            res = p_mulmod(res, b, m, mod)
        exp >>= 1
        if exp:
            b = p_mulmod(b, b, m, mod)
    return res


def p_gcd(a, b, mod):
    a = p_trim([x % mod for x in a])
    b = p_trim([x % mod for x in b])
    while b:
        inv_lc = pow(b[-1], -1, mod)
        bm = [(x * inv_lc) % mod for x in b]
        a, b = b, p_mod_monic(a, bm, mod)
    if a:
        inv_lc = pow(a[-1], -1, mod)
        a = [(x * inv_lc) % mod for x in a]
    return a


def poly_divexact_int(a, b):
    a = list(a)
    db = len(b) - 1
    assert b[-1] == 1
    q = [0] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        c = a[i]
        q[i - db] = c
        if c:
            for j in range(db + 1):
                a[i - db + j] -= c * b[j]
    assert all(x == 0 for x in a)
    return q


def cyclotomic_poly_int(n):
    divs = [d for d in range(1, n + 1) if n % d == 0]
    phis = {}
    for d in divs:
        poly = [-1] + [0] * (d - 1) + [1]
        for k in divs:
            if k < d and d % k == 0:
                poly = poly_divexact_int(poly, phis[k])
        phis[d] = poly
    return phis[n]


def is_irreducible_rabin(f, mod):
    d = len(f) - 1
    if d <= 0 or f[-1] % mod != 1:
        return False
    cur = [0, 1]
    powers = {0: cur}
    for k in range(1, d + 1):
        cur = p_powmod(cur, mod, f, mod)
        powers[k] = cur
    if powers[d] != [0, 1]:
        return False
    for q in prime_factors(d):
        if len(p_gcd(p_sub(powers[d // q], [0, 1], mod), f, mod)) > 1:
            return False
    return True


def root_gcd_deg_fast(A, mod):
    """Exact deg gcd(X^A - 1, (X+1)^A - (-1)^A) mod p via binary power mod (X^A - 1)."""
    # Compute (X + 1)^A mod (X^A - 1) mod p using cyclic convolution
    res = [1] + [0] * (A - 1)
    base = [1, 1] + [0] * (A - 2)

    def cyc_mul(u, v):
        # sparse optimization when one operand has few nonzeros
        nz_u = [(i, x) for i, x in enumerate(u) if x]
        nz_v = [(j, y) for j, y in enumerate(v) if y]
        if len(nz_u) > len(nz_v):
            nz_u, nz_v = nz_v, nz_u
        out = [0] * A
        for i, x in nz_u:
            for j, y in nz_v:
                idx = i + j
                if idx >= A:
                    idx -= A
                out[idx] = (out[idx] + x * y) % mod
        return out

    exp = A
    b = base
    while exp > 0:
        if exp & 1:
            res = cyc_mul(res, b)
        exp >>= 1
        if exp:
            b = cyc_mul(b, b)
    sign = 1 if A % 2 == 0 else -1
    res[0] = (res[0] - sign) % mod
    # Coprime halving of X^A - 1
    total = 0
    m = A
    cur_g = res
    while m % 2 == 0:
        half = m // 2
        g_minus = [(cur_g[i] + cur_g[i + half]) % mod for i in range(half)]
        g_plus = [(cur_g[i] - cur_g[i + half]) % mod for i in range(half)]
        f_plus = [1] + [0] * (half - 1) + [1]
        total += len(p_gcd(f_plus, g_plus, mod)) - 1
        cur_g = g_minus
        m = half
    f_m = [mod - 1] + [0] * (m - 1) + [1]
    return total + (len(p_gcd(f_m, cur_g, mod)) - 1)


def find_prim_root_q(q, A):
    pfs = prime_factors(A)
    cof = (q - 1) // A
    for b in range(2, q):
        w = pow(b, cof, q)
        if w != 1 and all(pow(w, A // pf, q) != 1 for pf in pfs):
            return w
    raise RuntimeError("no root mod q")


def crt_combine(residues, moduli):
    M = 1
    for m in moduli:
        M *= m
    tot = 0
    for r, m in zip(residues, moduli):
        Mi = M // m
        tot = (tot + r * Mi * pow(Mi, -1, m)) % M
    if tot * 2 > M:
        tot -= M
    return tot


def main():
    data_path = Path(__file__).resolve().parent / "t2261_rows.json"
    data = json.loads(data_path.read_text())

    assert data["task"] == "T-2261" and data["p"] == P and data["base_A"] == BASE_A
    assert is_prime(P) and is_prime(AUX_PRIME)
    assert AUX_PRIME % 624 == 1 and AUX_PRIME % 1248 == 625
    assert BASE_R == 2812007018964066616881901441
    assert BASE_R == 53028360515521**2
    assert BASE_R == (P**4) * (AUX_PRIME**2)
    assert BASE_R % P == 0 and (BASE_R // (P**4)) == AUX_PRIME**2 != 1
    assert data["base_R"] == str(BASE_R) and data["base_R_sqrt"] == "53028360515521"

    cells = data["cells"]
    assert len(cells) == 2

    d_list = []
    phi_list = []
    K_list = []
    c2_list = []
    c3_list = []
    univ_list = []
    extra_list = []
    ol_actual_list = []
    non_ol_actual_list = []
    orbit_counts = []
    ol_orbit_counts = []
    union_all_sizes = []
    union_ol_sizes = []
    frob_extra_ok = 0
    frob_ol_ok = 0
    ol_total_verified = 0
    non_ol_total_verified = 0
    counterexamples = 0

    for idx, cell in enumerate(cells):
        k = idx + 1
        A = BASE_A * k
        assert cell["k"] == k and cell["A"] == A and cell["p"] == P

        d = mult_order(P, A)
        phi = euler_phi(A)
        K = phi // euler_phi(BASE_A)
        assert cell["d"] == d and cell["phi"] == phi and cell["K"] == K
        d_list.append(d)
        phi_list.append(phi)
        K_list.append(K)

        # Modulus Rabin irreducibility + primitive A-th root g
        fmod = cell["modulus"]
        g = cell["g"]
        g2 = cell["g2"]
        assert len(fmod) == d + 1 and fmod[-1] == 1
        assert is_irreducible_rabin(fmod, P)
        assert (P**d - 1) % A == 0

        pfs = prime_factors(A)
        assert p_powmod(g, A, fmod, P) == [1]
        assert all(p_powmod(g, A // q, fmod, P) != [1] for q in pfs)

        # Build mu_A and verify powers, inverses, multiplication closure, (-1 in mu_A) iff (2 | A)
        powers = [None] * A
        e2i = {}
        cur = [1]
        for e in range(A):
            powers[e] = cur
            e2i[tuple(cur)] = e
            cur = p_mulmod(cur, g, fmod, P)
        assert len(e2i) == A and cur == [1]
        for e in range(A):
            assert p_mulmod(powers[e], powers[(A - e) % A], fmod, P) == [1]
            assert p_mulmod(powers[e], powers[e], fmod, P) == powers[(2 * e) % A]
        for step in (1, 2, 3, 5, 13, A // 2, A - 1):
            ps = powers[step]
            for e in range(A):
                assert p_mulmod(powers[e], ps, fmod, P) == powers[(e + step) % A]

        c2 = [a for a in range(1, A) if powers[a] == [P - 1]]
        assert c2 == [A // 2] and cell["c2"] == 1
        c2_list.append(len(c2))

        # Root-GCD criterion cross-check
        assert root_gcd_deg_fast(A, P) == 26
        assert pow(-2, A, P) != 1

        # Close3 + universal pair separation
        c3 = []
        for a in range(1, A):
            ga1 = p_add(powers[a], [1], P)
            tgt = tuple((P - c) % P for c in ga1)
            if tgt in e2i and e2i[tgt] != 0:
                c3.append((a, e2i[tgt]))
        univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)]
        for pair in univ:
            assert pair in c3
        extra = [pair for pair in c3 if pair not in univ]
        extra_set = set(extra)
        assert len(c3) == 26 and cell["c3"] == 26
        assert len(univ) == 2 and cell["univ"] == 2
        assert len(extra) == 24 and cell["extra"] == 24
        c3_list.append(len(c3))
        univ_list.append(len(univ))
        extra_list.append(len(extra))

        if k == 2:
            # Verify doubling lift from A=624: all extra pairs have even exponents
            assert all(a % 2 == 0 and b % 2 == 0 for a, b in extra)

        # Hensel lift g2 mod (f, 103^2)
        assert p_mod_monic(g2, fmod, P) == g
        assert p_powmod(g2, A, fmod, P2) == [1]
        powers2 = [None] * A
        cur2 = [1]
        for e in range(A):
            powers2[e] = cur2
            cur2 = p_mulmod(cur2, g2, fmod, P2)
        assert cur2 == [1]

        # Prepare CRT tables + Phi_A mod P
        UA = [u for u in range(1, A) if math.gcd(u, A) == 1]
        assert len(UA) == phi
        qs = cell["crt_primes"]
        prod_M = 1
        qtbl = []
        for q in qs:
            assert is_prime(q) and (q - 1) % A == 0
            prod_M *= q
            w = find_prim_root_q(q, A)
            W = [1] * A
            for i in range(1, A):
                W[i] = (W[i - 1] * w) % q
            qtbl.append((q, W))
        assert prod_M > 2 * (3**phi)

        def crt_res(a, b):
            rs = []
            for q, W in qtbl:
                prod = 1
                for u in UA:
                    v = W[(u * a) % A] + W[(u * b) % A] + 1
                    if v >= q:
                        v -= q
                    if v >= q:
                        v -= q
                    prod = (prod * v) % q
                rs.append(prod)
            return crt_combine(rs, qs)

        phi_poly_p = [c % P for c in cyclotomic_poly_int(A)]

        def poly_deg_gcd_ab(a, b):
            poly = [0] * (max(a, b) + 1)
            poly[0] = 1
            poly[a] = (poly[a] + 1) % P
            poly[b] = (poly[b] + 1) % P
            return len(p_gcd(phi_poly_p, poly, P)) - 1

        # Recheck ALL 24 extra pairs: lift_flag, dg (U_A + direct poly gcd), exact CRT R, exact v_103
        shipped_extra = cell["extra_rows"]
        assert len(shipped_extra) == 24
        lifted_pairs = []
        non_lifted_pairs = []
        expected_ol_R = BASE_R**K

        for (a, b), erow in zip(extra, shipped_extra):
            assert erow["a"] == a and erow["b"] == b
            assert erow["a_fold"] == (a - b) % A and erow["b_fold"] == b
            assert erow["gcd_abA"] == math.gcd(math.gcd(a, b), A)

            s2 = p_add(p_add(powers2[a], powers2[b], P2), [1], P2)
            lflag = 1 if s2 == [] else 0
            assert erow["lift_flag"] == lflag

            dg_ua = sum(1 for u in UA if ((u * a) % A, (u * b) % A) in extra_set)
            dg_poly = poly_deg_gcd_ab(a, b)
            assert dg_ua == dg_poly and erow["dg"] == dg_ua

            R = crt_res(a, b)
            assert R != 0 and erow["R"] == str(R)
            tmp = abs(R)
            vp = 0
            while tmp % P == 0:
                tmp //= P
                vp += 1
            assert erow["v_103"] == vp and erow["excess"] == vp - dg_ua

            if lflag == 1:
                lifted_pairs.append((a, b))
                if dg_ua == 2 * K and vp == 4 * K and R == expected_ol_R:
                    ol_total_verified += 1
                else:
                    counterexamples += 1
            else:
                non_lifted_pairs.append((a, b))
                if vp == dg_ua:
                    non_ol_total_verified += 1
                else:
                    counterexamples += 1

        assert len(lifted_pairs) == 12 and cell["overlift_actual_count"] == 12
        assert len(non_lifted_pairs) == 12 and cell["non_overlift_actual_count"] == 12
        ol_actual_list.append(len(lifted_pairs))
        non_ol_actual_list.append(len(non_lifted_pairs))

        # Frobenius closure for extra and over-lift sets
        lifted_set = set(lifted_pairs)
        f_extra = all(((P * a) % A, (P * b) % A) in extra_set for a, b in extra)
        f_ol = all(((P * a) % A, (P * b) % A) in lifted_set for a, b in lifted_pairs)
        assert f_extra and f_ol and cell["frob_extra_closed"] and cell["frob_overlift_closed"]
        frob_extra_ok += 1
        frob_ol_ok += 1

        # Complete U_A orbit catalog + explicit U_A invariance + positive-gcd orbit union checks
        seen = set()
        rebuilt_orbits = []
        size_hist = {}
        inter_hist = {}
        union_all = set()
        union_ol = set()
        non_trivial_us = [u for u in UA if u > 1][:2]  # e.g., [5, 7]

        for a, b in extra:
            if (a, b) in seen:
                continue
            orb = set(((u * a) % A, (u * b) % A) for u in UA)
            inter = sorted(orb & extra_set)
            seen.update(inter)
            rep = inter[0]
            is_ol = rep in lifted_set
            assert all((x in lifted_set) == is_ol for x in inter)
            size_hist[str(len(orb))] = size_hist.get(str(len(orb)), 0) + 1
            inter_hist[str(len(inter))] = inter_hist.get(str(len(inter)), 0) + 1
            union_all |= orb
            if is_ol:
                union_ol |= orb
            rebuilt_orbits.append((rep, inter, len(orb), is_ol, orb))

            # Explicit U_A invariance of R and positive poly_gcd on non-actual translates!
            R_rep = crt_res(rep[0], rep[1])
            expected_dg = len(inter) * phi // len(orb)
            for u in non_trivial_us:
                ua, ub = (u * rep[0]) % A, (u * rep[1]) % A
                assert crt_res(ua, ub) == R_rep
                assert poly_deg_gcd_ab(ua, ub) == expected_dg

        assert len(rebuilt_orbits) == 12 and cell["orbit_count"] == 12
        assert sum(1 for o in rebuilt_orbits if o[3]) == 6 and cell["overlift_orbit_count"] == 6
        assert size_hist == {"24": 3, "96": 3, "192": 6} and cell["orbit_size_hist"] == size_hist
        assert inter_hist == {"2": 12} and cell["orbit_inter_hist"] == inter_hist
        assert len(union_all) == 1512 and cell["union_all_size"] == 1512
        assert len(union_ol) == 1152 and cell["union_overlift_size"] == 1152

        # Match shipped orbit rows
        assert len(cell["orbits"]) == 12
        for (rep, inter, sz, is_ol, _), orow in zip(rebuilt_orbits, cell["orbits"]):
            assert orow["rep"] == [rep[0], rep[1]]
            assert orow["inter_pairs"] == [[x[0], x[1]] for x in inter]
            assert orow["orbit_size"] == sz and orow["inter_size"] == len(inter)
            assert orow["is_overlift"] == is_ol

        # Confirm 50 deterministic non-union non-universal pairs have deg gcd(Phi_A, X^a+X^b+1) mod P == 0
        univ_set = set(univ)
        checked_zero = 0
        for a in range(1, A):
            for b in range(1, A):
                if (a, b) not in union_all and (a, b) not in univ_set:
                    assert poly_deg_gcd_ab(a, b) == 0
                    checked_zero += 1
                    if checked_zero >= 50:
                        break
            if checked_zero >= 50:
                break
        assert checked_zero == 50

        orbit_counts.append(len(rebuilt_orbits))
        ol_orbit_counts.append(6)
        union_all_sizes.append(len(union_all))
        union_ol_sizes.append(len(union_ol))

    assert counterexamples == 0
    assert ol_total_verified == 24 and non_ol_total_verified == 24

    summary = {
        "task": "T-2261",
        "p": P,
        "base_A": BASE_A,
        "orders": [624, 1248],
        "d_by_cell": d_list,
        "phi_by_cell": phi_list,
        "K_by_cell": K_list,
        "aux_prime": AUX_PRIME,
        "aux_prime_is_prime": True,
        "aux_prime_mod_624": AUX_PRIME % 624,
        "aux_prime_mod_1248": AUX_PRIME % 1248,
        "base_R": str(BASE_R),
        "base_R_sqrt": "53028360515521",
        "base_R_is_pure_p_power": False,
        "c2_by_cell": c2_list,
        "c3_by_cell": c3_list,
        "univ_by_cell": univ_list,
        "extra_by_cell": extra_list,
        "overlift_actual_by_cell": ol_actual_list,
        "non_overlift_actual_by_cell": non_ol_actual_list,
        "overlift_formula_verified_count": ol_total_verified,
        "non_overlift_exact_vp_eq_dg_count": non_ol_total_verified,
        "counterexamples_count": counterexamples,
        "overlift_dg_by_cell": [2, 4],
        "overlift_vp_by_cell": [4, 8],
        "overlift_ratio_v_over_dg": 2,
        "overlift_excess_by_cell": [2, 4],
        "frob_extra_closed_count": frob_extra_ok,
        "frob_overlift_closed_count": frob_ol_ok,
        "orbit_counts_by_cell": orbit_counts,
        "overlift_orbit_counts_by_cell": ol_orbit_counts,
        "orbit_size_hist_both": {"24": 3, "96": 3, "192": 6},
        "orbit_inter_hist_both": {"2": 12},
        "union_all_sizes_by_cell": union_all_sizes,
        "union_overlift_sizes_by_cell": union_ol_sizes,
        "all_moduli_rabin_certified": True,
        "all_roots_mu_A_hensel_certified": True,
        "all_poly_gcd_and_UA_invariance_verified": True,
        "all_checks_passed": True,
    }
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
