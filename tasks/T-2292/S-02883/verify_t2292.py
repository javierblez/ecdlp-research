#!/usr/bin/env python3
"""
Fresh stdlib-only producer and verifier for T-2292:
Twelfth base over-lift family from primitive root (223, 1554):
p = 223, A = 1554k (k = 1..5; A = 1554, 3108, 4662, 6216, 7770).
Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import os
import sys

P = 223
BASE_A = 1554
K_LIST = [1, 2, 3, 4, 5]
SQRT_BASE_R = 14905993369150977940241851
Q_AUX = 299744482478050593019
BASE_R = SQRT_BASE_R * SQRT_BASE_R
assert SQRT_BASE_R == (P ** 2) * Q_AUX
assert BASE_R == 222188638321172922513243412863011709931592371906201

EXPECTED_D = [2, 2, 6, 2, 4]
EXPECTED_C2 = [1, 1, 1, 1, 1]
EXPECTED_PHI = [432, 864, 1296, 1728, 1728]
EXPECTED_K = [1, 2, 3, 4, 4]
EXPECTED_C3 = [251, 377, 251, 923, 251]
EXPECTED_UNIV = [2, 2, 2, 2, 2]
EXPECTED_EXTRA = [249, 375, 249, 921, 249]
EXPECTED_ORBIT_COUNTS = [212, 272, 212, 533, 212]
EXPECTED_UNION_SIZES = [18612, 63972, 18612, 492084, 18612]
EXPECTED_SIZE_HISTS = [
    {"36": 27, "72": 173, "432": 12},
    {"36": 27, "72": 173, "432": 27, "864": 45},
    {"36": 27, "72": 173, "432": 12},
    {"36": 27, "72": 173, "144": 3, "432": 27, "864": 66, "1728": 237},
    {"36": 27, "72": 173, "432": 12},
]
EXPECTED_INTER_HISTS = [
    {"1": 183, "2": 24, "3": 2, "4": 3},
    {"1": 183, "2": 81, "3": 2, "4": 6},
    {"1": 183, "2": 24, "3": 2, "4": 3},
    {"1": 183, "2": 339, "3": 2, "4": 6, "10": 3},
    {"1": 183, "2": 24, "3": 2, "4": 3},
]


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


# ---------- Polynomials over Z/mZ (low-to-high list) ----------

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


def poly_inv_field(a, f, p):
    g, u, _ = poly_extgcd_field(a, f, p)
    assert g == [1]
    return u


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
    for c0 in range(1, p):
        f = [0] * (d + 1)
        f[0] = c0
        f[d] = 1
        if rabin_irreducible(f, p):
            return f
    for c0 in range(1, p):
        for c1 in range(1, p):
            f = [0] * (d + 1)
            f[0] = c0
            f[1] = c1
            f[d] = 1
            if rabin_irreducible(f, p):
                return f
    raise RuntimeError(f"No irreducible modulus for p={p}, d={d}")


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
    inv_d = poly_inv_field(deriv, f, p)
    gA = poly_powmod_monic(g, A, f, p2)
    err = poly_sub_mod(gA, [1], p2)
    assert all(c % p == 0 for c in err)
    step = poly_rem_monic_mod(poly_mul_mod(err, inv_d, p2), f, p2)
    g2 = poly_sub_mod(g, step, p2)
    assert poly_trim([c % p for c in g2]) == g
    assert poly_powmod_monic(g2, A, f, p2) == [1]
    return g2


def batch_invert_field(elems, f, p):
    """Montgomery batch inversion of nonzero elements in F_p[x]/(f)."""
    n = len(elems)
    if n == 0:
        return []
    pref = [None] * n
    pref[0] = elems[0]
    for i in range(1, n):
        pref[i] = poly_rem_monic_mod(poly_mul_mod(pref[i - 1], elems[i], p), f, p)
    inv_total = poly_inv_field(pref[n - 1], f, p)
    invs = [None] * n
    cur = inv_total
    for i in range(n - 1, 0, -1):
        invs[i] = poly_rem_monic_mod(poly_mul_mod(cur, pref[i - 1], p), f, p)
        cur = poly_rem_monic_mod(poly_mul_mod(cur, elems[i], p), f, p)
    invs[0] = cur
    return invs


# ---------- Split-prime CRT Resultants (q == 1 mod A) ----------

def find_prim_A_root_mod_q(q: int, A: int, qfacs):
    cof = (q - 1) // A
    for base in range(2, q):
        z = pow(base, cof, q)
        if z == 1:
            continue
        if all(pow(z, A // r, q) != 1 for r in qfacs):
            return z
    raise RuntimeError(f"No primitive {A}-th root mod {q}")


def gen_split_crt_primes(A: int, bound: int):
    """Generate 60-bit primes q == 1 (mod A) with product > bound, plus 1 extra check prime."""
    qfacs = prime_factors(A)
    start_m = ((1 << 60) // A)
    primes = []
    roots = []
    prod = 1
    m = start_m
    while prod <= bound:
        q = m * A + 1
        if is_prime(q):
            z = find_prim_A_root_mod_q(q, A, qfacs)
            primes.append(q)
            roots.append(z)
            prod *= q
        m -= 1
    # One extra independent check prime
    extra_q = None
    extra_z = None
    while extra_q is None:
        q = m * A + 1
        if is_prime(q):
            extra_q = q
            extra_z = find_prim_A_root_mod_q(q, A, qfacs)
        m -= 1
    return primes, roots, prod, extra_q, extra_z


def exact_resultants_split_crt(A: int, U_A, pairs, phi_val: int):
    """
    Compute exact Res(Phi_A(X), X^a + X^b + 1) for all (a, b) in `pairs`
    via CRT primes q == 1 (mod A) with modulus product > 2 * 3^phi(A).
    Since Phi_A(X) = prod_{u in U_A} (X - z^u) mod q,
    Res(Phi_A, X^a + X^b + 1) == prod_{u in U_A} (z^{u*a} + z^{u*b} + 1) mod q.
    """
    bound = 2 * (3 ** phi_val)
    primes, roots, prod_M, extra_q, extra_z = gen_split_crt_primes(A, bound)
    assert prod_M > bound

    n_pairs = len(pairs)
    R_acc = [0] * n_pairs
    M_cur = 1

    for q, z in zip(primes, roots):
        zpow = [1] * A
        cur = 1
        for i in range(1, A):
            cur = (cur * z) % q
            zpow[i] = cur
        assert (cur * z) % q == 1

        inv_M = pow(M_cur % q, -1, q)
        for idx, (a, b) in enumerate(pairs):
            prod_q = 1
            for u in U_A:
                val = (zpow[(u * a) % A] + zpow[(u * b) % A] + 1) % q
                prod_q = (prod_q * val) % q
            t = ((prod_q - R_acc[idx]) % q) * inv_M % q
            R_acc[idx] += M_cur * t
        M_cur *= q

    assert M_cur == prod_M

    # Independent check prime verification + bound verification
    zpow_ex = [1] * A
    cur = 1
    for i in range(1, A):
        cur = (cur * extra_z) % extra_q
        zpow_ex[i] = cur
    assert (cur * extra_z) % extra_q == 1

    max_abs = 3 ** phi_val
    for idx, (a, b) in enumerate(pairs):
        R = R_acc[idx]
        assert 0 <= R <= max_abs
        prod_ex = 1
        for u in U_A:
            val = (zpow_ex[(u * a) % A] + zpow_ex[(u * b) % A] + 1) % extra_q
            prod_ex = (prod_ex * val) % extra_q
        assert R % extra_q == prod_ex

    return R_acc, len(primes), prod_M.bit_length(), extra_q


def valuation_p(n: int, p: int) -> int:
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def analyze_cell(idx: int, k: int, saved_cell=None):
    A = BASE_A * k
    d = mult_order(P, A)
    phi_val = euler_phi(A)
    K = phi_val // euler_phi(BASE_A)

    if saved_cell is not None:
        f = saved_cell["modulus"]
        g = saved_cell["g"]
        assert len(f) - 1 == d
        assert rabin_irreducible(f, P)
        # Verify g is primitive A-th root
        assert poly_powmod_monic(g, A, f, P) == [1]
        for q in prime_factors(A):
            assert poly_powmod_monic(g, A // q, f, P) != [1]
    else:
        f = find_irreducible_modulus(P, d)
        assert rabin_irreducible(f, P)
        g = find_primitive_root(P, f, A)

    # Build and certify mu_A (powers, batch inversion, closure, -1 in mu_A iff 2|A)
    mu = [None] * A
    cur = [1]
    for i in range(A):
        mu[i] = tuple(cur)
        cur = poly_rem_monic_mod(poly_mul_mod(cur, g, P), f, P)
    assert cur == [1]
    mu_to_exp = {elem: i for i, elem in enumerate(mu)}
    assert len(mu_to_exp) == A

    # Certify inverses via Montgomery batch inversion
    mu_lists = [list(e) for e in mu]
    mu_invs = batch_invert_field(mu_lists, f, P)
    for i in range(A):
        inv_i = (A - i) % A
        assert tuple(mu_invs[i]) == mu[inv_i]
    # Closure check: g * mu[i] == mu[(i+1)%A] already holds; also check sample random products
    for i in range(0, A, max(1, A // 37)):
        j = (17 * i + 5) % A
        prod_ij = tuple(poly_rem_monic_mod(poly_mul_mod(mu_lists[i], mu_lists[j], P), f, P))
        assert prod_ij == mu[(i + j) % A]

    neg_one = (P - 1,)
    assert (neg_one in mu_to_exp) == (A % 2 == 0)
    assert mu[A // 2] == neg_one

    # close2: g^a + 1 == 0
    close2 = [a for a in range(1, A) if mu[a] == neg_one]
    c2 = len(close2)

    # close3 by batch inversion: g^a + g^b + 1 == 0 <=> (g^a + 1)^{-1} == -g^{-b} = (-1)*g^{A-b}
    # For a != A//2 (since g^{A//2} + 1 == 0 cannot equal -g^b), batch invert s_a = g^a + 1
    nonzero_a = [a for a in range(A) if a != A // 2]
    sums_a = [poly_add_mod(mu_lists[a], [1], P) for a in nonzero_a]
    inv_sums_a = batch_invert_field(sums_a, f, P)
    close3 = []
    for a, inv_s in zip(nonzero_a, inv_sums_a):
        # g^b = -(g^a + 1) <=> g^{-b} = -(g^a + 1)^{-1}
        neg_inv_s = tuple([(P - c) % P for c in inv_s])
        neg_b = mu_to_exp.get(neg_inv_s)
        if neg_b is not None:
            b = (A - neg_b) % A
            # Direct double-check: g^a + g^b + 1 == 0
            assert not poly_add_mod(poly_add_mod(mu_lists[a], mu_lists[b], P), [1], P)
            close3.append((a, b))
    close3.sort()
    c3 = len(close3)
    close3_set = set(close3)

    # Universal pairs (3 | A for all k)
    assert A % 3 == 0
    univ_set = {(A // 3, 2 * A // 3), (2 * A // 3, A // 3)}
    assert univ_set.issubset(close3_set)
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
        orb_set = {((u * a) % A, (u * b) % A) for u in U_A}
        inter = sorted(orb_set & extra_set)
        for x in inter:
            seen_extra.add(x)
        rep = min(orb_set)
        flagged_in_inter = [x for x in inter if local_flag[x] == 1]
        is_ol = len(flagged_in_inter) > 0
        union_all |= orb_set
        if is_ol:
            union_ol |= orb_set
            overlift_actual_set |= set(inter)
        else:
            ordinary_actual_set |= set(inter)
        # Pick one non-actual orbit mate for U_A invariance spot check
        sample_non_actual = next((x for x in orb_set if x not in extra_set), rep)
        orbits.append({
            "rep": rep,
            "inter": inter,
            "local_flagged_count": len(flagged_in_inter),
            "size": len(orb_set),
            "inter_size": len(inter),
            "overlift": is_ol,
            "sample_non_actual": sample_non_actual,
        })

    assert sum(o["size"] for o in orbits) == len(union_all)
    assert sum(o["size"] for o in orbits if o["overlift"]) == len(union_ol)

    # Frobenius closure
    frob_extra_closed = all(((P * a) % A, (P * b) % A) in extra_set for (a, b) in extra)
    frob_ol_closed = all(((P * a) % A, (P * b) % A) in overlift_actual_set for (a, b) in overlift_actual_set)

    # Degree of gcd by direct primitive-root evaluation over U_A:
    # Phi_A(X) = prod_{u in U_A} (X - g^u) in F_{223^d}[X] (square-free since 223 !| A).
    # So deg gcd(Phi_A, X^a + X^b + 1) == #{u in U_A : g^{u*a} + g^{u*b} + 1 == 0}
    # == #{u in U_A : ((u*a)%A, (u*b)%A) in close3_set}.
    # Also by unramified Hensel valuation in O_K / p^2 O_K:
    # v_p(Res(Phi_A, X^a + X^b + 1)) == sum_{u in U_A} v_p(g2^{u*a} + g2^{u*b} + 1).
    # Hence v_p == dg iff no u in U_A hits a locally flagged root!
    dg_map = {}
    ord_exact_vp_eq_dg = 0
    ol_orbits = []
    for o in orbits:
        a0, b0 = o["inter"][0]
        dg_direct = 0
        flagged_hits = 0
        for u in U_A:
            ua = (u * a0) % A
            ub = (u * b0) % A
            if (ua, ub) in close3_set:
                dg_direct += 1
                if local_flag.get((ua, ub), 0) == 1:
                    flagged_hits += 1
        # Cross-check with exact orbit-stabilizer formula
        assert dg_direct == o["inter_size"] * (phi_val // o["size"])
        o["dg"] = dg_direct
        for pair in o["inter"]:
            dg_map[pair] = dg_direct
        if o["overlift"]:
            assert flagged_hits > 0
            ol_orbits.append(o)
        else:
            assert flagged_hits == 0
            assert o["local_flagged_count"] == 0
            ord_exact_vp_eq_dg += o["inter_size"]

    # Certify exact integer resultants via split CRT primes q == 1 (mod A)
    # Check 1 representative per over-lift orbit (3/cell) + all 6 actual pairs + 1 non-actual translate per orbit!
    # Wait: by U_A scaling invariance, checking all 6 actual pairs + 3 non-actual translates = 9 pairs total per cell
    # takes < 0.2s and directly verifies U_A invariance across EVERY actual pair and non-actual orbit mates!
    crt_pairs = []
    for o in ol_orbits:
        for pair in o["inter"]:
            crt_pairs.append(pair)
        crt_pairs.append(o["sample_non_actual"])

    R_vals, n_crt_primes, M_bits, extra_q = exact_resultants_split_crt(A, U_A, crt_pairs, phi_val)
    expected_R_ol = BASE_R ** K
    expected_sqrt_R = SQRT_BASE_R ** K

    ol_rows = []
    ol_verified = 0
    counterexamples = 0
    pos = 0
    for o in ol_orbits:
        orbit_R_set = set()
        for pair in o["inter"]:
            R = R_vals[pos]
            pos += 1
            orbit_R_set.add(R)
            v223 = valuation_p(R, P)
            dg = o["dg"]
            e = v223 - dg
            is_sq = (R == expected_sqrt_R * expected_sqrt_R)
            if (dg == 2 * K and v223 == 4 * K and e == 2 * K
                    and R == expected_R_ol and is_sq and local_flag[pair] == 1):
                ol_verified += 1
            else:
                counterexamples += 1
            ol_rows.append({
                "a": pair[0],
                "b": pair[1],
                "flag": local_flag[pair],
                "dg": dg,
                "v223": v223,
                "e": e,
                "R_exact": str(R),
            })
        R_na = R_vals[pos]
        pos += 1
        orbit_R_set.add(R_na)
        assert len(orbit_R_set) == 1  # Exact U_A scaling invariance verified
        # Also verify deg gcd on non-actual orbit mate
        na, nb = o["sample_non_actual"]
        dg_na = sum(1 for u in U_A if ((u * na) % A, (u * nb) % A) in close3_set)
        assert dg_na == o["dg"]

    # Histograms
    size_hist = {}
    inter_hist = {}
    for o in orbits:
        sk = str(o["size"])
        ik = str(o["inter_size"])
        size_hist[sk] = size_hist.get(sk, 0) + 1
        inter_hist[ik] = inter_hist.get(ik, 0) + 1

    # Check if saved rows match 100%
    extra_rows = [[a, b, local_flag[(a, b)], dg_map[(a, b)]] for (a, b) in extra]
    if saved_cell is not None:
        assert saved_cell["A"] == A
        assert saved_cell["d"] == d
        assert saved_cell["extra_rows"] == extra_rows
        assert saved_cell["overlift_rows"] == ol_rows

    # Check all hypothesis claims for this cell
    ol_orbits_ok = (
        len(ol_orbits) == 3
        and all(o["size"] == 432 and o["inter_size"] == 2 and o["local_flagged_count"] == 2 for o in ol_orbits)
        and len(union_ol) == 1296
    )
    cell_ok = (
        d == EXPECTED_D[idx]
        and c2 == EXPECTED_C2[idx]
        and phi_val == EXPECTED_PHI[idx]
        and K == EXPECTED_K[idx]
        and c3 == EXPECTED_C3[idx]
        and len(univ_set) == EXPECTED_UNIV[idx]
        and len(extra) == EXPECTED_EXTRA[idx]
        and len(orbits) == EXPECTED_ORBIT_COUNTS[idx]
        and size_hist == EXPECTED_SIZE_HISTS[idx]
        and inter_hist == EXPECTED_INTER_HISTS[idx]
        and len(union_all) == EXPECTED_UNION_SIZES[idx]
        and ol_orbits_ok
        and ol_verified == 6
        and ord_exact_vp_eq_dg == len(extra) - 6
        and frob_extra_closed
        and frob_ol_closed
        and counterexamples == 0
    )

    cell_data = {
        "k": k,
        "A": A,
        "d": d,
        "modulus": f,
        "g": g,
        "c2": c2,
        "phi": phi_val,
        "K": K,
        "c3": c3,
        "universal": len(univ_set),
        "extra_count": len(extra),
        "orbit_count": len(orbits),
        "size_hist": size_hist,
        "inter_hist": inter_hist,
        "union_size": len(union_all),
        "pos_gcd_total_including_univ": len(union_all) + len(univ_set),
        "ol_orbit_count": len(ol_orbits),
        "ol_actual_count": len(overlift_actual_set),
        "ol_local_flagged_count": sum(o["local_flagged_count"] for o in ol_orbits),
        "ol_union_size": len(union_ol),
        "ol_dg": 2 * K,
        "ol_v223": 4 * K,
        "ol_e": 2 * K,
        "ol_ratio": 2,
        "ol_verified": ol_verified,
        "ord_count": len(extra) - len(overlift_actual_set),
        "ord_verified_vp_eq_dg": ord_exact_vp_eq_dg,
        "frob_extra_closed": frob_extra_closed,
        "frob_ol_closed": frob_ol_closed,
        "crt_primes_count": n_crt_primes,
        "crt_modulus_bits": M_bits,
        "crt_extra_check_prime": extra_q,
        "counterexamples": counterexamples,
        "cell_ok": cell_ok,
        "extra_rows": extra_rows,
        "overlift_rows": ol_rows,
    }
    return cell_data


def main():
    produce = "--produce" in sys.argv
    base_dir = os.path.dirname(os.path.abspath(__file__))
    rows_path = os.path.join(base_dir, "rows_t2292.json")

    assert is_prime(P)
    assert is_prime(Q_AUX)

    saved = None
    if not produce:
        with open(rows_path, "r") as fh:
            saved = json.load(fh)
        assert len(saved["cells"]) == len(K_LIST)

    cells = []
    for idx, k in enumerate(K_LIST):
        sc = saved["cells"][idx] if saved is not None else None
        cells.append(analyze_cell(idx, k, sc))

    if produce:
        out_rows = {
            "task": "T-2292",
            "p": P,
            "base_A": BASE_A,
            "sqrt_base_R": str(SQRT_BASE_R),
            "q_aux": str(Q_AUX),
            "base_R": str(BASE_R),
            "cells": [
                {
                    "k": c["k"],
                    "A": c["A"],
                    "d": c["d"],
                    "modulus": c["modulus"],
                    "g": c["g"],
                    "extra_rows": c["extra_rows"],
                    "overlift_rows": c["overlift_rows"],
                }
                for c in cells
            ],
        }
        with open(rows_path, "w") as fh:
            json.dump(out_rows, fh, separators=(",", ":"))

    total_extra = sum(c["extra_count"] for c in cells)
    total_ol = sum(c["ol_actual_count"] for c in cells)
    total_ol_flagged = sum(c["ol_local_flagged_count"] for c in cells)
    total_ol_verified = sum(c["ol_verified"] for c in cells)
    total_ord = sum(c["ord_count"] for c in cells)
    total_ord_verified = sum(c["ord_verified_vp_eq_dg"] for c in cells)
    total_counterexamples = sum(c["counterexamples"] for c in cells)
    frob_extra_ok = sum(1 for c in cells if c["frob_extra_closed"])
    frob_ol_ok = sum(1 for c in cells if c["frob_ol_closed"])
    all_cells_ok = all(c["cell_ok"] for c in cells)

    summary = {
        "task": "T-2292",
        "p": P,
        "base_A": BASE_A,
        "q_aux": str(Q_AUX),
        "q_aux_prime": True,
        "sqrt_base_R": str(SQRT_BASE_R),
        "base_R": str(BASE_R),
        "base_R_is_square": True,
        "A_list": [c["A"] for c in cells],
        "d_list": [c["d"] for c in cells],
        "c2_list": [c["c2"] for c in cells],
        "phi_list": [c["phi"] for c in cells],
        "K_list": [c["K"] for c in cells],
        "c3_list": [c["c3"] for c in cells],
        "univ_list": [c["universal"] for c in cells],
        "extra_list": [c["extra_count"] for c in cells],
        "total_extra": total_extra,
        "orbit_counts": [c["orbit_count"] for c in cells],
        "union_sizes": [c["union_size"] for c in cells],
        "size_hists_match": all(c["size_hist"] == EXPECTED_SIZE_HISTS[i] for i, c in enumerate(cells)),
        "inter_hists_match": all(c["inter_hist"] == EXPECTED_INTER_HISTS[i] for i, c in enumerate(cells)),
        "ol_orbits_per_cell": [c["ol_orbit_count"] for c in cells],
        "ol_pairs_per_cell": [c["ol_actual_count"] for c in cells],
        "ol_union_per_cell": [c["ol_union_size"] for c in cells],
        "ol_dg_list": [c["ol_dg"] for c in cells],
        "ol_v223_list": [c["ol_v223"] for c in cells],
        "ol_e_list": [c["ol_e"] for c in cells],
        "ol_ratio": 2,
        "total_ol_pairs": total_ol,
        "total_ol_local_flagged": total_ol_flagged,
        "total_ol_verified": total_ol_verified,
        "total_ord_pairs": total_ord,
        "total_ord_verified_vp_eq_dg": total_ord_verified,
        "frob_extra_ok": frob_extra_ok,
        "frob_ol_ok": frob_ol_ok,
        "crt_primes_per_cell": [c["crt_primes_count"] for c in cells],
        "crt_modulus_bits_per_cell": [c["crt_modulus_bits"] for c in cells],
        "total_counterexamples": total_counterexamples,
        "all_cells_ok": all_cells_ok,
        "verdict": "supports" if all_cells_ok else "refutes",
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
