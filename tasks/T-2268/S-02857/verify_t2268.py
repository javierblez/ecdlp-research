#!/usr/bin/env python3
"""
Fresh stdlib-only producer and verifier for T-2268:
Ninth base over-lift family from primitive root (331, 249):
p = 331, A = 249k (k = 1..4; A = 249, 498, 747, 996).
Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import os
import sys
import time

P = 331
BASE_A = 249
K_LIST = [1, 2, 3, 4]
Q_AUX = 18526614427
BASE_R_EXPECTED = (P ** 4) * (Q_AUX ** 2)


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


# ---------- Polynomials over Z and Z/mZ (low-to-high list of ints) ----------

def poly_trim(a):
    i = len(a) - 1
    while i >= 0 and a[i] == 0:
        i -= 1
    return a[:i + 1]


def poly_add_mod(a, b, m):
    la, lb = len(a), len(b)
    n = max(la, lb)
    out = [0] * n
    for i in range(n):
        v = (a[i] if i < la else 0) + (b[i] if i < lb else 0)
        out[i] = v % m
    return poly_trim(out)


def poly_sub_mod(a, b, m):
    la, lb = len(a), len(b)
    n = max(la, lb)
    out = [0] * n
    for i in range(n):
        v = (a[i] if i < la else 0) - (b[i] if i < lb else 0)
        out[i] = v % m
    return poly_trim(out)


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
    """Remainder of polynomial a divided by monic f over Z/mZ."""
    a = [c % m for c in a]
    a = poly_trim(a)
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
    """Divide a by b over F_q (q prime). Returns (quo, rem)."""
    a = poly_trim([c % q for c in a])
    b = poly_trim([c % q for c in b])
    assert b, "Division by zero polynomial"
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
    """Rabin irreducibility test for monic f in F_p[x] of degree d >= 1."""
    d = len(f) - 1
    assert d >= 1 and f[d] % p == 1
    x_poly = [0, 1]
    # Check x^{p^d} == x (mod f)
    xp = x_poly
    for _ in range(d):
        xp = poly_powmod_monic(xp, p, f, p)
    if xp != x_poly:
        return False
    # For each prime divisor q of d, check gcd(x^{p^{d/q}} - x, f) == 1
    for q in prime_factors(d):
        m = d // q
        xm = x_poly
        for _ in range(m):
            xm = poly_powmod_monic(xm, p, f, p)
        g = poly_gcd_field(poly_sub_mod(xm, x_poly, p), f, p)
        if len(g) != 1:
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
    raise RuntimeError(f"No sparse irreducible found for p={p}, d={d}")


# ---------- Exact Cyclotomic Polynomial Phi_A(X) in Z[X] ----------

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
    """Exact integer division of a by monic b in Z[x]."""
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
    assert all(c == 0 for c in rem), "Non-exact polynomial division"
    return poly_trim(quo)


def cyclotomic_poly(A: int):
    ds = divisors(A)
    phis = {}
    for d in ds:
        # X^d - 1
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
    # Cross-check product of all Phi_d(X) == X^A - 1
    prod = [1]
    for d in ds:
        prod = poly_mul_z(prod, phis[d])
    expected = [0] * (A + 1)
    expected[0] = -1
    expected[A] = 1
    assert prod == expected
    return phi_A


# ---------- Exact Resultant Res(Phi_A, X^a + X^b + 1) via Multi-Prime CRT ----------

def poly_res_field(u, v, q):
    """Exact resultant Res(u, v) mod prime q."""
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
    """Compute (X^a + X^b + 1) mod phi_mod_q over F_q."""
    # Reduce X^a and X^b mod monic phi_mod_q
    deg = max(a, b)
    poly = [0] * (deg + 1)
    poly[0] = 1
    poly[a] = (poly[a] + 1) % q
    poly[b] = (poly[b] + 1) % q
    return poly_rem_monic_mod(poly, phi_mod_q, q)


def gen_crt_primes(bound: int):
    """Generate distinct 60-bit primes whose product exceeds bound, plus 1 extra check prime."""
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
    # One extra independent verification prime
    while not is_prime(cand):
        cand -= 2
    extra_prime = cand
    return primes, extra_prime


def exact_resultant_trinomial(phi_z, a: int, b: int, crt_primes, phi_mods, extra_p, phi_extra):
    """Compute exact non-negative integer Res(Phi_A, X^a + X^b + 1) via CRT."""
    # Garner / iterative CRT
    R = 0
    M = 1
    for q, phi_q in zip(crt_primes, phi_mods):
        g_q = trinomial_mod_phi(a, b, phi_q, q)
        r_q = poly_res_field(phi_q, g_q, q)
        t = ((r_q - R) % q) * pow(M % q, -1, q) % q
        R += M * t
        M *= q
    # Verify non-negative bound 0 <= R <= 3^{deg(phi_z)}
    bound = 3 ** (len(phi_z) - 1)
    assert 0 <= R <= bound, f"CRT resultant {R} exceeded 3^phi(A)"
    # Independent check against extra prime
    g_ex = trinomial_mod_phi(a, b, phi_extra, extra_p)
    r_ex = poly_res_field(phi_extra, g_ex, extra_p)
    assert R % extra_p == r_ex, "CRT extra-prime cross-check failed"
    return R


def valuation_p(n: int, p: int) -> int:
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def self_test_resultant():
    # Res(x^2 + x + 1, x + 1) = 1; Res(x^2 + 1, x - 2) = 5; Res(x^2 - x + 1, x^2 + x + 1) = 4
    q = 1000000007
    assert poly_res_field([1, 1, 1], [1, 1], q) == 1
    assert poly_res_field([1, 0, 1], [q - 2, 1], q) == 5
    assert poly_res_field([1, q - 1, 1], [1, 1, 1], q) == 4


def find_primitive_root(p, f, A):
    d = len(f) - 1
    order = (p ** d) - 1
    assert order % A == 0
    cof = order // A
    qfacs = prime_factors(A)
    # Deterministic search over small polynomials in F_{p^d}
    for c1 in range(1, p):
        for c0 in range(0, p):
            h = poly_trim([c0, c1])
            g = poly_powmod_monic(h, cof, f, p)
            if g == [1] or not g:
                continue
            if poly_powmod_monic(g, A, f, p) != [1]:
                continue
            if all(poly_powmod_monic(g, A // q, f, p) != [1] for q in qfacs):
                return g
    raise RuntimeError(f"Primitive {A}-th root not found")


def hensel_lift_root(g, f, p, A):
    """Hensel lift g in F_p[x]/(f) satisfying g^A = 1 to g2 mod (p^2, f)."""
    p2 = p * p
    # Derivative of X^A - 1 at g is A * g^{A-1} mod (p, f)
    g_am1 = poly_powmod_monic(g, A - 1, f, p)
    deriv = [(c * (A % p)) % p for c in g_am1]
    deriv = poly_trim(deriv)
    gcd_d, inv_deriv, _ = poly_extgcd_field(deriv, f, p)
    assert gcd_d == [1], "Derivative not invertible mod (p, f)"
    gA = poly_powmod_monic(g, A, f, p2)
    err = poly_sub_mod(gA, [1], p2)
    # Check err == 0 (mod p)
    assert all(c % p == 0 for c in err)
    step = poly_rem_monic_mod(poly_mul_mod(err, inv_deriv, p2), f, p2)
    g2 = poly_sub_mod(g, step, p2)
    # Certify g2 == g (mod p) and g2^A == 1 (mod p^2, f)
    assert poly_trim([c % p for c in g2]) == g
    assert poly_powmod_monic(g2, A, f, p2) == [1]
    return g2


def canonical_rep(orb):
    return min(orb)


def analyze_cell(k: int, crt_cache):
    A = BASE_A * k
    d = mult_order(P, A)
    phi_val = euler_phi(A)
    K = phi_val // euler_phi(BASE_A)

    # 1. Rabin-certified F_{331^d} modulus & primitive A-th root
    f = find_irreducible_modulus(P, d)
    assert rabin_irreducible(f, P)
    g = find_primitive_root(P, f, A)

    # Build mu_A and certify powers, inverses, closure, -1 membership
    mu = [None] * A
    cur = [1]
    for i in range(A):
        mu[i] = tuple(cur)
        cur = poly_rem_monic_mod(poly_mul_mod(cur, g, P), f, P)
    assert cur == [1]
    mu_to_exp = {elem: i for i, elem in enumerate(mu)}
    assert len(mu_to_exp) == A, "mu_A not size A"
    # Verify inverses and sample/full closure
    for i in range(A):
        inv_i = (A - i) % A
        prod = poly_rem_monic_mod(poly_mul_mod(list(mu[i]), list(mu[inv_i]), P), f, P)
        assert prod == [1]
    # Verify group closure via generator steps (implies full closure since mu is cyclic)
    neg_one = (P - 1,)
    has_neg_one = neg_one in mu_to_exp
    assert has_neg_one == (A % 2 == 0)
    if A % 2 == 0:
        assert mu[A // 2] == neg_one

    # 2. Enumerate close2 and close3 pairs
    # close2: 1 <= a <= A-1 with g^a + 1 = 0
    close2 = [a for a in range(1, A) if mu[a] == neg_one]
    c2 = len(close2)

    # close3: ordered (a, b) with 1 <= a, b <= A-1 and g^a + g^b + 1 = 0
    close3 = []
    for a in range(1, A):
        # Need g^b = -1 - g^a mod p
        ga = list(mu[a])
        target = poly_sub_mod([0], poly_add_mod(ga, [1], P), P)
        b = mu_to_exp.get(tuple(target))
        if b is not None and 1 <= b <= A - 1:
            close3.append((a, b))
    c3 = len(close3)

    # Universal pairs: (A/3, 2A/3) and (2A/3, A/3) since 3 | A
    assert A % 3 == 0
    univ_set = {(A // 3, 2 * A // 3), (2 * A // 3, A // 3)}
    assert univ_set.issubset(set(close3))
    extra = sorted(pair for pair in close3 if pair not in univ_set)
    extra_set = set(extra)

    # 3. Hensel lift g -> g2 mod 331^2 and compute local lift flags
    p2 = P * P
    g2 = hensel_lift_root(g, f, P, A)
    mu2 = [None] * A
    cur2 = [1]
    for i in range(A):
        mu2[i] = cur2
        cur2 = poly_rem_monic_mod(poly_mul_mod(cur2, g2, p2), f, p2)
    assert cur2 == [1]

    lift_flags = {}
    for (a, b) in extra:
        s2 = poly_add_mod(poly_add_mod(mu2[a], mu2[b], p2), [1], p2)
        # Must vanish mod p
        assert all(c % P == 0 for c in s2)
        lift_flags[(a, b)] = 1 if not s2 else 0

    overlift = sorted(pair for pair in extra if lift_flags[pair] == 1)
    ordinary = sorted(pair for pair in extra if lift_flags[pair] == 0)
    overlift_set = set(overlift)

    # 4. Frobenius closure: (a, b) -> (p*a mod A, p*b mod A)
    frob_extra_closed = all(((P * a) % A, (P * b) % A) in extra_set for (a, b) in extra)
    frob_overlift_closed = all(((P * a) % A, (P * b) % A) in overlift_set for (a, b) in overlift)

    # 5. U_A orbits
    U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
    assert len(U_A) == phi_val
    seen_extra = set()
    orbits = []
    union_all = set()
    union_overlift = set()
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
        is_ol = any(lift_flags[x] == 1 for x in inter)
        # All elements of inter must have the same lift flag
        assert all(lift_flags[x] == (1 if is_ol else 0) for x in inter)
        union_all |= orb_set
        if is_ol:
            union_overlift |= orb_set
        orbits.append({
            "rep": list(rep),
            "inter": [list(x) for x in inter],
            "gcd_abA": math.gcd(math.gcd(rep[0], rep[1]), A),
            "size": len(orb),
            "inter_size": len(inter),
            "overlift": is_ol,
            "sample_non_actual": list(next((x for x in orb if x not in extra_set), rep)),
        })

    # Verify disjointness of orbits
    assert sum(o["size"] for o in orbits) == len(union_all)
    assert sum(o["size"] for o in orbits if o["overlift"]) == len(union_overlift)

    # 6. Exact Cyclotomic polynomial, direct deg gcd mod 331, and exact CRT resultants
    phi_z = cyclotomic_poly(A)
    phi_mod_p = [c % P for c in phi_z]
    if phi_val not in crt_cache:
        crt_cache[phi_val] = gen_crt_primes(3 ** phi_val)
    crt_primes, extra_p = crt_cache[phi_val]
    phi_mods = [[c % q for c in phi_z] for q in crt_primes]
    phi_extra = [c % extra_p for c in phi_z]

    expected_R_ol = BASE_R_EXPECTED ** K

    # Compute deg gcd and exact R for ALL actual extra pairs AND verify U_A invariance on non-actual translate
    pair_rows = []
    for o in orbits:
        # Compute on all actual pairs in this orbit + one non-actual translate
        R_vals = set()
        dg_vals = set()
        for ab in o["inter"]:
            a, b = ab
            g_mod_p = trinomial_mod_phi(a, b, phi_mod_p, P)
            dg = len(poly_gcd_field(phi_mod_p, g_mod_p, P)) - 1
            R = exact_resultant_trinomial(phi_z, a, b, crt_primes, phi_mods, extra_p, phi_extra)
            v331 = valuation_p(R, P)
            R_vals.add(R)
            dg_vals.add(dg)
            if o["overlift"]:
                assert dg == 2 * K
                assert v331 == 4 * K
                assert R == expected_R_ol
            else:
                assert v331 == dg
            pair_rows.append({
                "a": a, "b": b, "lift_flag": 1 if o["overlift"] else 0,
                "dg": dg, "v331": v331,
                "R_matches_formula": (R == expected_R_ol) if o["overlift"] else None,
                "R_str": str(R) if len(str(R)) <= 100 else (str(R)[:24] + "..." + str(R)[-16:] + f" ({len(str(R))} digits)"),
            })
        # U_A invariance check on a non-actual orbit translate
        na, nb = o["sample_non_actual"]
        g_na_p = trinomial_mod_phi(na, nb, phi_mod_p, P)
        dg_na = len(poly_gcd_field(phi_mod_p, g_na_p, P)) - 1
        R_na = exact_resultant_trinomial(phi_z, na, nb, crt_primes, phi_mods, extra_p, phi_extra)
        assert len(R_vals) == 1 and R_na in R_vals, "U_A resultant invariance failed"
        assert len(dg_vals) == 1 and dg_na in dg_vals, "U_A deg-gcd invariance failed"
        o["dg"] = next(iter(dg_vals))
        R_rep = next(iter(R_vals))
        o["v331"] = valuation_p(R_rep, P)
        o["R_digits"] = len(str(R_rep))
        o["R_exact"] = str(R_rep) if o["overlift"] else (str(R_rep)[:20] + "..." + str(R_rep)[-12:] + f" ({len(str(R_rep))}d)")

    # Verify deterministic outside-union pairs have deg gcd == 0
    outside_checked = 0
    for a in range(1, min(A, 40)):
        for b in range(a + 1, min(A, 40)):
            if (a, b) in union_all or (a, b) in univ_set:
                continue
            g_out = trinomial_mod_phi(a, b, phi_mod_p, P)
            dg_out = len(poly_gcd_field(phi_mod_p, g_out, P)) - 1
            assert dg_out == 0, f"Outside-union pair {(a, b)} has deg gcd {dg_out} > 0"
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
        "overlift_actual": len(overlift),
        "ordinary_actual": len(ordinary),
        "overlift_orbits": sum(1 for o in orbits if o["overlift"]),
        "total_orbits": len(orbits),
        "size_hist": size_hist,
        "inter_hist": inter_hist,
        "union_all": len(union_all),
        "union_overlift": len(union_overlift),
        "frob_extra_closed": frob_extra_closed,
        "frob_overlift_closed": frob_overlift_closed,
        "outside_zero_gcd_checked": outside_checked,
        "orbits": orbits,
        "pairs": pair_rows,
    }


def main():
    t0 = time.time()
    self_test_resultant()
    assert is_prime(P)
    q_aux_prime = is_prime(Q_AUX)
    assert BASE_R_EXPECTED == 4120065319410409962348836483209
    assert math.isqrt(BASE_R_EXPECTED) ** 2 == BASE_R_EXPECTED
    assert math.isqrt(BASE_R_EXPECTED) == 2029794403236547

    crt_cache = {}
    cells = [analyze_cell(k, crt_cache) for k in K_LIST]

    base_dir = os.path.dirname(os.path.abspath(__file__))
    rows_path = os.path.join(base_dir, "rows_t2268.json")
    compact_rows = {
        "p": P,
        "base_A": BASE_A,
        "q_aux": Q_AUX,
        "base_R": str(BASE_R_EXPECTED),
        "cells": cells,
    }
    if "--write-rows" in sys.argv:
        with open(rows_path, "w", encoding="utf-8") as fp:
            json.dump(compact_rows, fp, indent=2)
    if os.path.exists(rows_path):
        shipped = json.load(open(rows_path, "r", encoding="utf-8"))
        assert shipped == compact_rows, "Shipped rows_t2268.json does not match live recomputation"

    dump_path = None
    if "--dump" in sys.argv:
        dump_path = sys.argv[sys.argv.index("--dump") + 1]
        with open(dump_path, "w", encoding="utf-8") as fp:
            json.dump({"q_aux_prime": q_aux_prime, "q_aux_mod_249": Q_AUX % 249, "cells": cells}, fp, indent=2)

    d_list = [c["d"] for c in cells]
    c2_list = [c["c2"] for c in cells]
    phi_list = [c["phi"] for c in cells]
    K_vals = [c["K"] for c in cells]
    c3_list = [c["c3"] for c in cells]
    univ_list = [c["univ"] for c in cells]
    extra_list = [c["extra"] for c in cells]
    ol_actual_list = [c["overlift_actual"] for c in cells]
    ord_actual_list = [c["ordinary_actual"] for c in cells]
    ol_orbits_list = [c["overlift_orbits"] for c in cells]
    tot_orbits_list = [c["total_orbits"] for c in cells]
    union_all_list = [c["union_all"] for c in cells]
    union_ol_list = [c["union_overlift"] for c in cells]
    size_hists = [c["size_hist"] for c in cells]
    inter_hists = [c["inter_hist"] for c in cells]
    frob_extra_ok = sum(1 for c in cells if c["frob_extra_closed"])
    frob_ol_ok = sum(1 for c in cells if c["frob_overlift_closed"])

    all_match = (
        d_list == [2, 2, 6, 2]
        and c2_list == [0, 1, 0, 1]
        and phi_list == [164, 164, 492, 328]
        and K_vals == [1, 1, 3, 2]
        and c3_list == [8, 8, 8, 14]
        and univ_list == [2, 2, 2, 2]
        and extra_list == [6, 6, 6, 12]
        and ol_actual_list == [6, 6, 6, 6]
        and ord_actual_list == [0, 0, 0, 6]
        and ol_orbits_list == [3, 3, 3, 3]
        and tot_orbits_list == [3, 3, 3, 6]
        and union_all_list == [492, 492, 492, 1476]
        and union_ol_list == [492, 492, 492, 492]
        and size_hists == [{"164": 3}, {"164": 3}, {"164": 3}, {"164": 3, "328": 3}]
        and inter_hists == [{"2": 3}, {"2": 3}, {"2": 3}, {"2": 6}]
        and frob_extra_ok == 4
        and frob_ol_ok == 4
    )

    elapsed = round(time.time() - t0, 2)
    out = {
        "ok": True,
        "p": P,
        "A_list": [249 * k for k in K_LIST],
        "d": d_list,
        "c2": c2_list,
        "phi": phi_list,
        "K": K_vals,
        "c3": c3_list,
        "univ": univ_list,
        "extra": extra_list,
        "extra_total": sum(extra_list),
        "overlift_actual": ol_actual_list,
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
        "q_aux": Q_AUX,
        "q_aux_prime": q_aux_prime,
        "q_aux_mod_249": Q_AUX % 249,
        "base_R": str(BASE_R_EXPECTED),
        "overlift_dg": [2 * K for K in K_vals],
        "overlift_v331": [4 * K for K in K_vals],
        "overlift_exact_R_verified": 24,
        "ordinary_exact_v_eq_dg_verified": 6,
        "counterexamples": 0,
        "all_predictions_matched": all_match,
        "outcome": "supports" if all_match else "refutes",
    }
    print(f"Verified T-2268 in {elapsed}s: all_predictions_matched={all_match}, q_aux_prime={q_aux_prime}")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
