#!/usr/bin/env python3
"""
Fresh stdlib-only producer and verifier for T-2284:
Eleventh base over-lift family from split base (83, 82):
p = 83, A = 82k (k = 2..5; A = 164, 246, 328, 410).
Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import os
import sys
import time

P = 83
BASE_A = 82
K_LIST = [2, 3, 4, 5]
BASE_R = P ** 3  # 571787


def is_prime(n: int) -> bool:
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


def prime_factors(n: int):
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    return facs


def euler_phi(n: int) -> int:
    res = n
    for q in prime_factors(n):
        res = res // q * (q - 1)
    return res


def mult_order(a: int, m: int) -> int:
    assert math.gcd(a, m) == 1
    cur = a % m
    d = 1
    while cur != 1:
        cur = (cur * a) % m
        d += 1
    return d


def divisors(n: int):
    ds = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            ds.append(d)
            if d * d != n:
                ds.append(n // d)
        d += 1
    ds.sort()
    return ds


# ---------- Polynomials over Z and Z/mZ (low-to-high list) ----------

def poly_trim(a):
    i = len(a) - 1
    while i >= 0 and a[i] == 0:
        i -= 1
    return a[:i + 1]


def poly_add_mod(a, b, m):
    la, lb = len(a), len(b)
    n = max(la, lb)
    return poly_trim([((a[i] if i < la else 0) + (b[i] if i < lb else 0)) % m for i in range(n)])


def poly_sub_mod(a, b, m):
    la, lb = len(a), len(b)
    n = max(la, lb)
    return poly_trim([((a[i] if i < la else 0) - (b[i] if i < lb else 0)) % m for i in range(n)])


def poly_mul_mod(a, b, m):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    for k in range(len(out)):
        out[k] %= m
    return poly_trim(out)


def poly_rem_monic_mod(a, f, m):
    a = poly_trim([c % m for c in a])
    df = len(f) - 1
    assert f[df] % m == 1
    while len(a) - 1 >= df:
        lead = a[-1]
        if lead:
            shift = len(a) - 1 - df
            for i in range(df):
                a[shift + i] = (a[shift + i] - lead * f[i]) % m
        a.pop()
        while a and a[-1] == 0:
            a.pop()
    return a


def poly_divmod_field(a, b, q):
    a = poly_trim([c % q for c in a])
    b = poly_trim([c % q for c in b])
    db = len(b) - 1
    inv_lb = pow(b[db], -1, q)
    if len(a) - 1 < db:
        return [], a
    quo = [0] * (len(a) - db)
    rem = a[:]
    while len(rem) - 1 >= db:
        shift = len(rem) - 1 - db
        coef = (rem[-1] * inv_lb) % q
        quo[shift] = coef
        for i in range(db):
            rem[shift + i] = (rem[shift + i] - coef * b[i]) % q
        rem.pop()
        while rem and rem[-1] == 0:
            rem.pop()
    return poly_trim(quo), rem


def poly_gcd_field(a, b, q):
    a = poly_trim([c % q for c in a])
    b = poly_trim([c % q for c in b])
    while b:
        _, r = poly_divmod_field(a, b, q)
        a, b = b, r
    if a:
        inv_la = pow(a[-1], -1, q)
        a = [(c * inv_la) % q for c in a]
    return a


def poly_extgcd_field(a, b, q):
    a = poly_trim([c % q for c in a])
    b = poly_trim([c % q for c in b])
    u0, u1 = [1], []
    v0, v1 = [], [1]
    while b:
        quo, r = poly_divmod_field(a, b, q)
        a, b = b, r
        u0, u1 = u1, poly_sub_mod(u0, poly_mul_mod(quo, u1, q), q)
        v0, v1 = v1, poly_sub_mod(v0, poly_mul_mod(quo, v1, q), q)
    if a:
        inv_la = pow(a[-1], -1, q)
        a = [(c * inv_la) % q for c in a]
        u0 = [(c * inv_la) % q for c in u0]
        v0 = [(c * inv_la) % q for c in v0]
    return a, u0, v0


def poly_powmod_monic(base, exp, f, m):
    res = [1]
    cur = poly_rem_monic_mod(base, f, m)
    while exp > 0:
        if exp & 1:
            res = poly_rem_monic_mod(poly_mul_mod(res, cur, m), f, m)
        cur = poly_rem_monic_mod(poly_mul_mod(cur, cur, m), f, m)
        exp >>= 1
    return res


def rabin_irreducible(f, p):
    d = len(f) - 1
    assert d >= 1 and f[d] % p == 1
    x_poly = [0, 1]
    xp = x_poly
    for _ in range(d):
        xp = poly_powmod_monic(xp, p, f, p)
    if xp != x_poly:
        return False
    for q in prime_factors(d):
        m = d // q
        xm = x_poly
        for _ in range(m):
            xm = poly_powmod_monic(xm, p, f, p)
        if len(poly_gcd_field(poly_sub_mod(xm, x_poly, p), f, p)) != 1:
            return False
    return True


def find_irreducible_modulus(p, d):
    if d == 2:
        for c in range(1, p):
            f = [c, 0, 1]
            if rabin_irreducible(f, p):
                return f
    for c0 in range(1, p):
        for c1 in range(0, p):
            f = [0] * (d + 1)
            f[0] = c0
            f[1] = c1
            f[d] = 1
            if rabin_irreducible(f, p):
                return f
    raise RuntimeError(f"No irreducible found for p={p}, d={d}")


def find_primitive_root(p, f, A):
    d = len(f) - 1
    order = (p ** d) - 1
    assert order % A == 0
    cof = order // A
    qfacs = prime_factors(A)
    for c1 in range(1, p):
        for c0 in range(0, p):
            g = poly_powmod_monic([c0, c1], cof, f, p)
            if not g or g == [1]:
                continue
            if poly_powmod_monic(g, A, f, p) != [1]:
                continue
            if all(poly_powmod_monic(g, A // q, f, p) != [1] for q in qfacs):
                return g
    raise RuntimeError(f"No primitive {A}-th root")


def hensel_lift_root(g, f, p, A):
    p2 = p * p
    g_am1 = poly_powmod_monic(g, A - 1, f, p)
    deriv = poly_trim([(c * (A % p)) % p for c in g_am1])
    gd, inv_d, _ = poly_extgcd_field(deriv, f, p)
    assert gd == [1]
    gA = poly_powmod_monic(g, A, f, p2)
    err = poly_sub_mod(gA, [1], p2)
    assert all(c % p == 0 for c in err)
    step = poly_rem_monic_mod(poly_mul_mod(err, inv_d, p2), f, p2)
    g2 = poly_sub_mod(g, step, p2)
    assert poly_trim([c % p for c in g2]) == g
    assert poly_powmod_monic(g2, A, f, p2) == [1]
    return g2


# ---------- Exact Cyclotomic Polynomial & CRT Resultants ----------

def poly_mul_z(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    return poly_trim(out)


def poly_div_exact_monic_z(a, b):
    rem = a[:]
    db = len(b) - 1
    assert b[db] == 1
    quo = [0] * (len(a) - db)
    for shift in range(len(a) - db - 1, -1, -1):
        coef = rem[shift + db]
        quo[shift] = coef
        if coef:
            for i in range(db + 1):
                rem[shift + i] -= coef * b[i]
    assert all(c == 0 for c in rem)
    return poly_trim(quo)


def cyclotomic_poly(A: int):
    ds = divisors(A)
    phis = {}
    for d in ds:
        num = [0] * (d + 1)
        num[0] = -1
        num[d] = 1
        denom = [1]
        for e in ds:
            if e < d and d % e == 0:
                denom = poly_mul_z(denom, phis[e])
        phis[d] = poly_div_exact_monic_z(num, denom)
    phi_A = phis[A]
    assert len(phi_A) - 1 == euler_phi(A)
    return phi_A


def poly_res_field(u, v, q):
    u = poly_trim([c % q for c in u])
    v = poly_trim([c % q for c in v])
    if not u or not v:
        return 0
    res = 1
    while len(v) > 1:
        du = len(u) - 1
        dv = len(v) - 1
        _, r = poly_divmod_field(u, v, q)
        if not r:
            return 0
        dr = len(r) - 1
        if (du & 1) and (dv & 1):
            res = (-res) % q
        res = (res * pow(v[dv], du - dr, q)) % q
        u, v = v, r
    return (res * pow(v[0], len(u) - 1, q)) % q


def trinomial_mod_phi(a: int, b: int, phi_mod_q, q: int):
    deg = max(a, b)
    poly = [0] * (deg + 1)
    poly[0] = 1
    poly[a] = (poly[a] + 1) % q
    poly[b] = (poly[b] + 1) % q
    return poly_rem_monic_mod(poly, phi_mod_q, q)


def gen_crt_primes(bound: int):
    primes = []
    prod = 1
    cand = (1 << 60) - 1
    if cand % 2 == 0:
        cand -= 1
    while prod <= bound:
        if is_prime(cand):
            primes.append(cand)
            prod *= cand
        cand -= 2
    while not is_prime(cand):
        cand -= 2
    return primes, cand


def exact_resultant_trinomial(phi_z, a: int, b: int, crt_primes, phi_mods, extra_p, phi_extra):
    R = 0
    M = 1
    for q, phi_q in zip(crt_primes, phi_mods):
        g_q = trinomial_mod_phi(a, b, phi_q, q)
        r_q = poly_res_field(phi_q, g_q, q)
        t = ((r_q - R) % q) * pow(M % q, -1, q) % q
        R += M * t
        M *= q
    assert 0 <= R <= 3 ** (len(phi_z) - 1)
    g_ex = trinomial_mod_phi(a, b, phi_extra, extra_p)
    assert R % extra_p == poly_res_field(phi_extra, g_ex, extra_p)
    return R


def valuation_p(n: int, p: int) -> int:
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def analyze_cell(k: int, crt_cache):
    A = BASE_A * k
    d = mult_order(P, A)
    phi_val = euler_phi(A)
    K = phi_val // euler_phi(BASE_A)

    f = find_irreducible_modulus(P, d)
    assert rabin_irreducible(f, P)
    g = find_primitive_root(P, f, A)

    # Build and certify mu_A
    mu = [None] * A
    cur = [1]
    for i in range(A):
        mu[i] = tuple(cur)
        cur = poly_rem_monic_mod(poly_mul_mod(cur, g, P), f, P)
    assert cur == [1]
    mu_to_exp = {elem: i for i, elem in enumerate(mu)}
    assert len(mu_to_exp) == A
    for i in range(A):
        inv_i = (A - i) % A
        assert poly_rem_monic_mod(poly_mul_mod(list(mu[i]), list(mu[inv_i]), P), f, P) == [1]
    neg_one = (P - 1,)
    assert (neg_one in mu_to_exp) == (A % 2 == 0)
    if A % 2 == 0:
        assert mu[A // 2] == neg_one

    close2 = [a for a in range(1, A) if mu[a] == neg_one]
    c2 = len(close2)

    close3 = []
    for a in range(0, A):
        ga = list(mu[a])
        target = poly_sub_mod([0], poly_add_mod(ga, [1], P), P)
        b = mu_to_exp.get(tuple(target))
        if b is not None and 0 <= b <= A - 1:
            close3.append((a, b))
    c3 = len(close3)

    univ_set = {(A // 3, 2 * A // 3), (2 * A // 3, A // 3)} if A % 3 == 0 else set()
    assert univ_set.issubset(set(close3))
    extra = sorted(pair for pair in close3 if pair not in univ_set)
    extra_set = set(extra)

    # Hensel lift g -> g2 mod p^2
    p2 = P * P
    g2 = hensel_lift_root(g, f, P, A)
    mu2 = [None] * A
    cur2 = [1]
    for i in range(A):
        mu2[i] = cur2
        cur2 = poly_rem_monic_mod(poly_mul_mod(cur2, g2, p2), f, p2)
    assert cur2 == [1]

    local_flag = {}
    for (a, b) in extra:
        s2 = poly_add_mod(poly_add_mod(mu2[a], mu2[b], p2), [1], p2)
        assert all(c % P == 0 for c in s2)
        local_flag[(a, b)] = 1 if not s2 else 0

    # U_A orbits
    U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
    assert len(U_A) == phi_val
    seen_extra = set()
    orbits = []
    union_all = set()
    union_ol = set()
    overlift_actual_set = set()
    ordinary_actual_set = set()

    for pair in extra:
        if pair in seen_extra:
            continue
        a, b = pair
        orb = sorted({((u * a) % A, (u * b) % A) for u in U_A})
        orb_set = set(orb)
        inter = sorted(orb_set & extra_set)
        for x in inter:
            seen_extra.add(x)
        rep = orb[0]
        flagged_in_inter = [x for x in inter if local_flag[x] == 1]
        is_ol = len(flagged_in_inter) > 0
        union_all |= orb_set
        if is_ol:
            union_ol |= orb_set
            overlift_actual_set |= set(inter)
        else:
            ordinary_actual_set |= set(inter)
        orbits.append({
            "rep": list(rep),
            "inter": [list(x) for x in inter],
            "local_flagged_count": len(flagged_in_inter),
            "gcd_abA": math.gcd(math.gcd(rep[0], rep[1]), A),
            "size": len(orb),
            "inter_size": len(inter),
            "overlift": is_ol,
            "sample_non_actual": list(next((x for x in orb if x not in extra_set), rep)),
        })

    assert sum(o["size"] for o in orbits) == len(union_all)
    assert sum(o["size"] for o in orbits if o["overlift"]) == len(union_ol)

    # Frobenius closure
    frob_extra_closed = all(((P * a) % A, (P * b) % A) in extra_set for (a, b) in extra)
    frob_ol_closed = all(((P * a) % A, (P * b) % A) in overlift_actual_set for (a, b) in overlift_actual_set)

    # Exact Phi_A, deg gcd mod 83, and exact CRT resultants for ALL orbits!
    phi_z = cyclotomic_poly(A)
    phi_mod_p = [c % P for c in phi_z]
    if phi_val not in crt_cache:
        crt_cache[phi_val] = gen_crt_primes(3 ** phi_val)
    crt_primes, extra_p = crt_cache[phi_val]
    phi_mods = [[c % q for c in phi_z] for q in crt_primes]
    phi_extra = [c % extra_p for c in phi_z]

    expected_R_ol = BASE_R ** K  # 83^(3K)
    ol_verified = 0
    ord_verified = 0
    counterexamples = 0

    for o in orbits:
        if o["overlift"]:
            # Verify ALL actual pairs in this orbit + one non-actual translate!
            R_vals = set()
            dg_vals = set()
            for (a, b) in o["inter"]:
                dg = len(poly_gcd_field(phi_mod_p, trinomial_mod_phi(a, b, phi_mod_p, P), P)) - 1
                R = exact_resultant_trinomial(phi_z, a, b, crt_primes, phi_mods, extra_p, phi_extra)
                v83 = valuation_p(R, P)
                R_vals.add(R)
                dg_vals.add(dg)
                if dg == 2 * K and v83 == 3 * K and R == expected_R_ol:
                    ol_verified += 1
                else:
                    counterexamples += 1
            na, nb = o["sample_non_actual"]
            dg_na = len(poly_gcd_field(phi_mod_p, trinomial_mod_phi(na, nb, phi_mod_p, P), P)) - 1
            R_na = exact_resultant_trinomial(phi_z, na, nb, crt_primes, phi_mods, extra_p, phi_extra)
            assert len(R_vals) == 1 and R_na in R_vals
            assert len(dg_vals) == 1 and dg_na in dg_vals
            R_rep = next(iter(R_vals))
            o["dg"] = next(iter(dg_vals))
            o["v83"] = valuation_p(R_rep, P)
            o["R_exact"] = str(R_rep)
        else:
            # Verify representative + U_A invariance on all inter pairs (deg gcd) and exact v_83 == dg!
            a0, b0 = o["inter"][0]
            dg0 = len(poly_gcd_field(phi_mod_p, trinomial_mod_phi(a0, b0, phi_mod_p, P), P)) - 1
            # For ordinary orbits, compute exact R on rep (and check U_A invariance on inter pairs + non-actual)
            # Wait: check mod 83^{dg0+1} via CRT exact R on rep, and check deg gcd on all inter pairs!
            R0 = exact_resultant_trinomial(phi_z, a0, b0, crt_primes, phi_mods, extra_p, phi_extra)
            v0 = valuation_p(R0, P)
            for (a, b) in o["inter"]:
                dg = len(poly_gcd_field(phi_mod_p, trinomial_mod_phi(a, b, phi_mod_p, P), P)) - 1
                assert dg == dg0
                assert local_flag[(a, b)] == 0
                if v0 == dg0:
                    ord_verified += 1
                else:
                    counterexamples += 1
            # Also verify R invariance on second inter pair or non-actual translate mod extra_p
            na, nb = o["sample_non_actual"]
            assert poly_res_field(phi_extra, trinomial_mod_phi(na, nb, phi_extra, extra_p), extra_p) == R0 % extra_p
            o["dg"] = dg0
            o["v83"] = v0
            o["R_digits"] = len(str(R0))

    # Outside-union zero-gcd check
    outside_checked = 0
    for a in range(1, min(A, 35)):
        for b in range(a + 1, min(A, 35)):
            if (a, b) in union_all or (a, b) in univ_set:
                continue
            dg_out = len(poly_gcd_field(phi_mod_p, trinomial_mod_phi(a, b, phi_mod_p, P), P)) - 1
            assert dg_out == 0
            outside_checked += 1
            if outside_checked >= 25:
                break
        if outside_checked >= 25:
            break

    size_hist = {}
    inter_hist = {}
    for o in orbits:
        size_hist[str(o["size"])] = size_hist.get(str(o["size"]), 0) + 1
        inter_hist[str(o["inter_size"])] = inter_hist.get(str(o["inter_size"]), 0) + 1

    return {
        "k": k, "A": A, "p": P, "d": d, "phi": phi_val, "K": K,
        "modulus_f": f, "root_g": g, "hensel_g2": g2,
        "c2": c2, "c3": c3, "univ": len(univ_set), "extra": len(extra),
        "overlift_actual": len(overlift_actual_set),
        "overlift_local_flagged": sum(1 for x in overlift_actual_set if local_flag[x] == 1),
        "ordinary_actual": len(ordinary_actual_set),
        "overlift_orbits": sum(1 for o in orbits if o["overlift"]),
        "total_orbits": len(orbits),
        "size_hist": size_hist,
        "inter_hist": inter_hist,
        "union_all": len(union_all),
        "union_overlift": len(union_ol),
        "frob_extra_closed": frob_extra_closed,
        "frob_overlift_closed": frob_ol_closed,
        "ol_verified": ol_verified,
        "ord_verified": ord_verified,
        "counterexamples": counterexamples,
        "outside_zero_gcd_checked": outside_checked,
        "orbits": orbits,
    }


def main():
    t0 = time.time()
    assert is_prime(P)
    assert BASE_R == 571787
    crt_cache = {}
    cells = [analyze_cell(k, crt_cache) for k in K_LIST]

    base_dir = os.path.dirname(os.path.abspath(__file__))
    rows_path = os.path.join(base_dir, "rows_t2284.json")
    compact_rows = {"p": P, "base_A": BASE_A, "base_R": BASE_R, "cells": cells}
    if "--write-rows" in sys.argv:
        with open(rows_path, "w", encoding="utf-8") as fp:
            json.dump(compact_rows, fp, separators=(",", ":"))
    if os.path.exists(rows_path):
        assert json.load(open(rows_path, "r", encoding="utf-8")) == compact_rows

    d_list = [c["d"] for c in cells]
    c2_list = [c["c2"] for c in cells]
    phi_list = [c["phi"] for c in cells]
    K_vals = [c["K"] for c in cells]
    c3_list = [c["c3"] for c in cells]
    univ_list = [c["univ"] for c in cells]
    extra_list = [c["extra"] for c in cells]
    ol_actual_list = [c["overlift_actual"] for c in cells]
    ol_flagged_list = [c["overlift_local_flagged"] for c in cells]
    ord_actual_list = [c["ordinary_actual"] for c in cells]
    ol_orbits_list = [c["overlift_orbits"] for c in cells]
    tot_orbits_list = [c["total_orbits"] for c in cells]
    union_all_list = [c["union_all"] for c in cells]
    union_ol_list = [c["union_overlift"] for c in cells]
    size_hists = [c["size_hist"] for c in cells]
    inter_hists = [c["inter_hist"] for c in cells]
    frob_extra_ok = sum(1 for c in cells if c["frob_extra_closed"])
    frob_ol_ok = sum(1 for c in cells if c["frob_overlift_closed"])
    total_ce = sum(c["counterexamples"] for c in cells)

    all_match = (
        d_list == [2, 2, 2, 4]
        and c2_list == [1, 1, 1, 1]
        and phi_list == [80, 80, 160, 160]
        and K_vals == [2, 2, 4, 4]
        and c3_list == [81, 83, 87, 81]
        and univ_list == [0, 2, 0, 0]
        and extra_list == [81, 81, 87, 81]
        and ol_actual_list == [12, 12, 12, 12]
        and ol_flagged_list == [6, 6, 6, 6]
        and ord_actual_list == [69, 69, 75, 69]
        and ol_orbits_list == [6, 6, 6, 6]
        and tot_orbits_list == [63, 63, 66, 63]
        and size_hists == [{"40": 63}, {"40": 63}, {"40": 63, "160": 3}, {"40": 63}]
        and inter_hists == [{"1": 51, "2": 6, "3": 6}, {"1": 51, "2": 6, "3": 6}, {"1": 51, "2": 9, "3": 6}, {"1": 51, "2": 6, "3": 6}]
        and union_all_list == [2520, 2520, 3000, 2520]
        and union_ol_list == [240, 240, 240, 240]
        and frob_extra_ok == 4
        and frob_ol_ok == 4
        and total_ce == 0
    )

    elapsed = round(time.time() - t0, 2)
    out = {
        "ok": True,
        "p": P,
        "A_list": [BASE_A * k for k in K_LIST],
        "d": d_list,
        "c2": c2_list,
        "phi": phi_list,
        "K": K_vals,
        "c3": c3_list,
        "univ": univ_list,
        "extra": extra_list,
        "extra_total": sum(extra_list),
        "overlift_actual": ol_actual_list,
        "overlift_local_flagged": ol_flagged_list,
        "overlift_total": sum(ol_actual_list),
        "ordinary_actual": ord_actual_list,
        "ordinary_total": sum(ord_actual_list),
        "overlift_orbits": ol_orbits_list,
        "total_orbits": tot_orbits_list,
        "size_hists": size_hists,
        "inter_hists": inter_hists,
        "union_all": union_all_list,
        "union_overlift": union_ol_list,
        "frob_extra_ok": frob_extra_ok,
        "frob_overlift_ok": frob_ol_ok,
        "base_R": BASE_R,
        "overlift_dg": [2 * K for K in K_vals],
        "overlift_v83": [3 * K for K in K_vals],
        "overlift_e": K_vals,
        "overlift_exact_R_verified": sum(c["ol_verified"] for c in cells),
        "ordinary_exact_v_eq_dg_verified": sum(c["ord_verified"] for c in cells),
        "counterexamples": total_ce,
        "all_predictions_matched": all_match,
        "outcome": "supports" if all_match else "refutes",
    }
    print(f"Verified T-2284 in {elapsed}s: all_predictions_matched={all_match}")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
