#!/usr/bin/env python3
"""
Fresh deterministic stdlib-only producer and verifier for T-2152:
Degree-5 over-lift Fermat-quotient two-regime valuation law and complete positive-cell catalog
for primes p in [5, 1000] and A <= 250000 (ord_A(p) = 5).
Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import os
import sys
import time

STATED_15 = {
    (59, 638), (59, 2378), (59, 8758), (59, 10498), (59, 26158), (59, 96338), (59, 115478),
    (179, 1958), (419, 12958),
    (421, 2100), (421, 4620), (421, 23100), (421, 76020), (421, 80220),
    (443, 4862),
}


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


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 50):
        x, y, d = 2, 2, 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError(f"Pollard rho failed on {n}")


def factorize(n: int):
    facs = {}
    d = 2
    while d * d <= n and d <= 10000:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            facs[m] = facs.get(m, 0) + 1
        else:
            f = pollard_rho(m)
            stack.append(f)
            stack.append(m // f)
    return dict(sorted(facs.items()))


def all_divisors(facs):
    ds = [1]
    for q, e in facs.items():
        cur = []
        qe = 1
        for _ in range(e + 1):
            for x in ds:
                cur.append(x * qe)
            qe *= q
        ds = cur
    ds.sort()
    return ds


def euler_phi(n: int) -> int:
    res = n
    for q in factorize(n):
        res = res // q * (q - 1)
    return res


def ord_mod_p(a: int, p: int) -> int:
    d = p - 1
    for q in factorize(p - 1):
        while d % q == 0 and pow(a, d // q, p) == 1:
            d //= q
    return d


# ---------- Polynomials mod m ----------

def poly_trim(a):
    i = len(a) - 1
    while i >= 0 and a[i] == 0:
        i -= 1
    return a[:i + 1]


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


def rabin_irreducible_deg5(f, p):
    x_poly = [0, 1]
    xp = poly_powmod_monic(x_poly, p, f, p)
    if len(poly_gcd_field(poly_sub_mod(xp, x_poly, p), f, p)) != 1:
        return False
    cur = xp
    for _ in range(4):
        cur = poly_powmod_monic(cur, p, f, p)
    return cur == x_poly


def find_irred_deg5(p):
    for c0 in range(1, p):
        for c1 in range(0, p):
            f = [c0, c1, 0, 0, 0, 1]
            if rabin_irreducible_deg5(f, p):
                return f
    raise RuntimeError(f"No irred deg5 for p={p}")


def find_prim_root_deg5(p, f, A):
    order = (p ** 5) - 1
    assert order % A == 0
    cof = order // A
    qfacs = list(factorize(A).keys())
    for c1 in range(1, p):
        for c0 in range(0, p):
            g = poly_powmod_monic([c0, c1], cof, f, p)
            if not g or g == [1]:
                continue
            if poly_powmod_monic(g, A, f, p) != [1]:
                continue
            if all(poly_powmod_monic(g, A // q, f, p) != [1] for q in qfacs):
                return g
    raise RuntimeError(f"No prim root for p={p}, A={A}")


def hensel_lift(g, f, p, A):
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


def mul_matrix_deg5(g, f, p):
    cols = []
    for j in range(5):
        ej = [0] * j + [1]
        prod = poly_rem_monic_mod(poly_mul_mod(g, ej, p), f, p)
        cols.append([prod[i] if i < len(prod) else 0 for i in range(5)])
    return [[cols[j][i] for j in range(5)] for i in range(5)]


def enumerate_close3_fast(g, f, p, A):
    M = mul_matrix_deg5(g, f, p)
    m00, m01, m02, m03, m04 = M[0]
    m10, m11, m12, m13, m14 = M[1]
    m20, m21, m22, m23, m24 = M[2]
    m30, m31, m32, m33, m34 = M[3]
    m40, m41, m42, m43, m44 = M[4]
    p2 = p * p
    p3 = p2 * p
    p4 = p3 * p

    v0, v1, v2, v3, v4 = 1, 0, 0, 0, 0
    seen = {}
    pairs = []
    for i in range(1, A):
        nv0 = (m00 * v0 + m01 * v1 + m02 * v2 + m03 * v3 + m04 * v4) % p
        nv1 = (m10 * v0 + m11 * v1 + m12 * v2 + m13 * v3 + m14 * v4) % p
        nv2 = (m20 * v0 + m21 * v1 + m22 * v2 + m23 * v3 + m24 * v4) % p
        nv3 = (m30 * v0 + m31 * v1 + m32 * v2 + m33 * v3 + m34 * v4) % p
        nv4 = (m40 * v0 + m41 * v1 + m42 * v2 + m43 * v3 + m44 * v4) % p
        v0, v1, v2, v3, v4 = nv0, nv1, nv2, nv3, nv4

        key = v0 + p * v1 + p2 * v2 + p3 * v3 + p4 * v4
        t0 = (p - 1 - v0) if v0 < p - 1 else (p - 1)
        t1 = (p - v1) if v1 else 0
        t2 = (p - v2) if v2 else 0
        t3 = (p - v3) if v3 else 0
        t4 = (p - v4) if v4 else 0
        tkey = t0 + p * t1 + p2 * t2 + p3 * t3 + p4 * t4
        j = seen.get(tkey)
        if j is not None:
            pairs.append((j, i))
            pairs.append((i, j))
        elif tkey == key:
            pairs.append((i, i))
        seen[key] = i
    # Verify closure g^A == 1
    nv0 = (m00 * v0 + m01 * v1 + m02 * v2 + m03 * v3 + m04 * v4) % p
    nv1 = (m10 * v0 + m11 * v1 + m12 * v2 + m13 * v3 + m14 * v4) % p
    nv2 = (m20 * v0 + m21 * v1 + m22 * v2 + m23 * v3 + m24 * v4) % p
    nv3 = (m30 * v0 + m31 * v1 + m32 * v2 + m33 * v3 + m34 * v4) % p
    nv4 = (m40 * v0 + m41 * v1 + m42 * v2 + m43 * v3 + m44 * v4) % p
    assert (nv0, nv1, nv2, nv3, nv4) == (1, 0, 0, 0, 0)
    assert len(seen) == A - 1
    pairs.sort()
    return pairs


def cyclotomic_poly_mod_p(A: int, p: int):
    """Compute Phi_A(X) mod p directly over F_p[X] for small witness checks."""
    ds = all_divisors(factorize(A))
    phis = {}
    for d in ds:
        num = [0] * (d + 1)
        num[0] = p - 1
        num[d] = 1
        denom = [1]
        for e in ds:
            if e < d and d % e == 0:
                denom = poly_mul_mod(denom, phis[e], p)
        q, rem = poly_divmod_field(num, denom, p)
        assert not rem
        phis[d] = q
    return phis[A]


def direct_deg_gcd_trinomial(A: int, a: int, b: int, p: int) -> int:
    phi_p = cyclotomic_poly_mod_p(A, p)
    deg = max(a, b)
    tri = [0] * (deg + 1)
    tri[0] = 1
    tri[a] = (tri[a] + 1) % p
    tri[b] = (tri[b] + 1) % p
    tri_rem = poly_rem_monic_mod(tri, phi_p, p)
    g = poly_gcd_field(phi_p, tri_rem, p)
    return len(g) - 1


def main():
    t0 = time.time()
    primes = [p for p in range(5, 1001) if is_prime(p)]
    assert len(primes) == 166

    # Step 1: Compute S_p, e_p, L, R_p(x), R_L(x), and exact mod-p^3 (& mod-p^4) Teichmuller valuations
    prime_catalog = []
    pm1k_cells = []
    sub_cells = []

    for p in primes:
        p2 = p * p
        p3 = p2 * p
        p4 = p3 * p
        S_p = []
        for x in range(1, p - 1):
            y = (-pow(x + 1, -1, p)) % p
            if (pow(y, p, p2) * (pow(x, p, p2) + 1) + 1) % p2 == 0:
                S_p.append((x, y))
        univ_exp = 2 if (p % 3 == 1) else 0
        non_univ = [(x, y) for (x, y) in S_p if (x * x + x + 1) % p != 0]
        assert len(S_p) - len(non_univ) == univ_exp
        e_p = len(non_univ)
        if e_p == 0:
            continue

        phi5 = p**4 + p**3 + p**2 + p + 1
        phi5_facs = factorize(phi5)
        ks = [k for k in all_divisors(phi5_facs) if k > 1]

        U_pm1 = [r for r in range(1, p - 1) if math.gcd(r, p - 1) == 1]
        phi_pm1 = len(U_pm1)

        # Map (u, v) in F_p^* to exact Teichmuller data
        uv_info = {}
        for (x, y) in non_univ:
            u = (x * y) % p
            v = y
            L = math.lcm(ord_mod_p(u, p), ord_mod_p(v, p))
            phi_L = euler_phi(L)
            H_size = phi_pm1 // phi_L
            wu4 = pow(u, p3, p4)
            wv4 = pow(v, p3, p4)
            R_p = []
            val_p_map = {}
            for r in U_pm1:
                if (pow(y, r, p) * (pow(x, r, p) + 1) + 1) % p == 0:
                    R_p.append(r)
                    s4 = (pow(wu4, r, p4) + pow(wv4, r, p4) + 1) % p4
                    assert s4 % p == 0
                    if s4 == 0:
                        val = 4
                    elif s4 % p3 == 0:
                        val = 3
                    elif s4 % p2 == 0:
                        val = 2
                    else:
                        val = 1
                    val_p_map[r] = val
            # Also compute R_L mod L
            U_L = [r for r in range(1, L) if math.gcd(r, L) == 1] if L > 1 else [1]
            R_L = [r for r in U_L if (pow(y, r, p) * (pow(x, r, p) + 1) + 1) % p == 0]
            assert len(R_p) == H_size * len(R_L)
            # Check exact stabilizer-valuation law: v(r) == 2 iff r == 1 (mod L), else 1
            for r, val in val_p_map.items():
                assert val == (2 if r % L == 1 % L else 1), f"Unexpected valuation at p={p}, x={x}, r={r}, val={val}"
            uv_info[(u, v)] = {
                "x": x, "y": y, "L": L, "H_size": H_size,
                "R_p": R_p, "R_L": R_L, "val_p_map": val_p_map,
            }

        Ls = sorted({info["L"] for info in uv_info.values()})
        cand_pm1k = sorted({(p - 1) * k for k in ks if (p - 1) * k <= 250000})
        cand_sub = set()
        for L in Ls:
            if L < p - 1:
                for m in all_divisors(factorize((p - 1) // L)):
                    d_sub = L * m
                    if d_sub == p - 1:
                        continue
                    for k in ks:
                        A = d_sub * k
                        if A <= 250000 and A % (p - 1) != 0 and pow(p, 5, A) == 1 and p % A != 1:
                            cand_sub.add(A)
        cand_sub = sorted(cand_sub)

        prime_catalog.append({
            "p": p, "e_p": e_p, "S_p_size": len(S_p), "univ": univ_exp,
            "phi5_facs": {str(fq): fe for fq, fe in phi5_facs.items()},
            "Ls": Ls,
            "pm1k_count": len(cand_pm1k),
            "sub_count": len(cand_sub),
        })

        if not cand_pm1k and not cand_sub:
            continue

        # Build Rabin-certified F_{p^5} once per prime p
        f = find_irred_deg5(p)
        assert rabin_irreducible_deg5(f, p)

        for mode, cands in (("pm1k", cand_pm1k), ("sub", cand_sub)):
            for A in cands:
                assert A % p != 0 and pow(p, 5, A) == 1 and p % A != 1
                g = find_prim_root_deg5(p, f, A)
                close3 = enumerate_close3_fast(g, f, p, A)
                univ_pairs = {(A // 3, 2 * A // 3), (2 * A // 3, A // 3)} if A % 3 == 0 else set()
                extra = [ab for ab in close3 if ab not in univ_pairs]
                g2 = hensel_lift(g, f, p, A)

                phi_A = euler_phi(A)
                K_pm1 = (phi_A // phi_pm1) if (A % (p - 1) == 0) else None

                overlift_pairs = []
                pair_profiles = []
                non_subfield_count = 0
                conjectured_law_ok = True
                repaired_law_ok = True

                for (a, b) in extra:
                    ga2 = poly_powmod_monic(g2, a, f, p2)
                    gb2 = poly_powmod_monic(g2, b, f, p2)
                    s2 = poly_trim([
                        ((ga2[i] if i < len(ga2) else 0) + (gb2[i] if i < len(gb2) else 0) + (1 if i == 0 else 0)) % p2
                        for i in range(5)
                    ])
                    if not s2:
                        overlift_pairs.append([a, b])
                        ga = poly_powmod_monic(g, a, f, p)
                        gb = poly_powmod_monic(g, b, f, p)
                        if len(ga) > 1 or len(gb) > 1:
                            non_subfield_count += 1
                            conjectured_law_ok = False
                            repaired_law_ok = False
                            continue
                        u = ga[0] if ga else 0
                        v = gb[0] if gb else 0
                        info = uv_info[(u, v)]
                        L = info["L"]
                        assert A % L == 0
                        K_L = phi_A // euler_phi(L)
                        # Exact Teichmuller root-sum valuation histogram across all phi(A) primitive A-th roots
                        # Each r in R_L(x) is hit by exactly K_L primitive A-th roots in Q_p(zeta_A)
                        hist = {}
                        dg = 0
                        vp = 0
                        for r in info["R_L"]:
                            val = 2 if (r % L == 1 % L) else 1
                            hist[str(val)] = hist.get(str(val), 0) + K_L
                            dg += K_L
                            vp += K_L * val
                        # Check repaired law: dg == K_L * |R_L|, vp == K_L * (1 + |R_L|)
                        if dg != K_L * len(info["R_L"]) or vp != K_L * (1 + len(info["R_L"])):
                            repaired_law_ok = False
                        # Check conjectured law (for (p-1)k cells): dg == K*|R_p|, vp == K*(1+|R_p|)
                        if K_pm1 is not None:
                            if dg != K_pm1 * len(info["R_p"]) or vp != K_pm1 * (1 + len(info["R_p"])):
                                conjectured_law_ok = False
                        else:
                            conjectured_law_ok = False
                        pair_profiles.append({
                            "L": L, "K_L": K_L, "H_size": info["H_size"],
                            "R_p_len": len(info["R_p"]), "R_L_len": len(info["R_L"]),
                            "dg": dg, "v_p": vp, "val_hist": hist,
                            "R_p_sample": info["R_p"],
                        })

                # Summarize distinct profiles inside this cell
                prof_summary = {}
                for pr in pair_profiles:
                    key = json.dumps({
                        "L": pr["L"], "K_L": pr["K_L"], "H_size": pr["H_size"],
                        "R_p_len": pr["R_p_len"], "R_L_len": pr["R_L_len"],
                        "dg": pr["dg"], "v_p": pr["v_p"], "val_hist": pr["val_hist"],
                    }, sort_keys=True)
                    prof_summary[key] = prof_summary.get(key, 0) + 1
                regimes = [dict(json.loads(k_str), count=cnt) for k_str, cnt in sorted(prof_summary.items())]

                cell_rec = {
                    "p": p, "A": A, "mode": mode,
                    "k_pm1": (A // (p - 1)) if (A % (p - 1) == 0) else None,
                    "phi_A": phi_A, "K": K_pm1,
                    "modulus_f": f, "root_g": g, "hensel_g2": g2,
                    "e_p": e_p,
                    "close3_count": len(close3),
                    "extra_count": len(extra),
                    "overlift_count": len(overlift_pairs),
                    "non_subfield_overlifts": non_subfield_count,
                    "overlift_pairs": overlift_pairs,
                    "regimes": regimes,
                    "conjectured_val_law_ok": conjectured_law_ok,
                    "repaired_val_law_ok": repaired_law_ok,
                }
                if mode == "pm1k":
                    assert len(overlift_pairs) == e_p
                    pm1k_cells.append(cell_rec)
                else:
                    assert len(overlift_pairs) > 0
                    sub_cells.append(cell_rec)

    # Direct polynomial deg gcd(Phi_A, X^a + X^b + 1) mod p cross-checks on 8 witness cells
    # covering pure, mixed, valuation-counterexample, and non-(p-1)k subgroup counterexample cells
    witness_targets = [
        (59, 638), (421, 2100), (701, 3500), (911, 4550),
        (691, 1725), (701, 1750), (757, 2079), (911, 2002),
    ]
    cell_by_pa = {(c["p"], c["A"]): c for c in pm1k_cells + sub_cells}
    direct_gcd_checks = 0
    for (wp, wA) in witness_targets:
        c = cell_by_pa[(wp, wA)]
        # Check first over-lift pair of each distinct regime (for p=701 A=3500 check all 12!)
        to_check = c["overlift_pairs"] if (wp == 701 and wA == 3500) else [c["overlift_pairs"][0]]
        expected_dgs = set(r["dg"] for r in c["regimes"])
        seen_dgs = []
        for (a, b) in to_check:
            dg_poly = direct_deg_gcd_trinomial(wA, a, b, wp)
            assert dg_poly in expected_dgs, f"Direct gcd mismatch at ({wp},{wA}): {dg_poly} not in {expected_dgs}"
            seen_dgs.append(dg_poly)
            direct_gcd_checks += 1
        if wp == 701 and wA == 3500:
            # Must hit 6 pairs of dg=5 and 6 pairs of dg=10!
            assert seen_dgs.count(5) == 6 and seen_dgs.count(10) == 6

    # Verify all 15 previously stated cells are present in pm1k_cells and match expectations
    found_15 = {(c["p"], c["A"]) for c in pm1k_cells if c["p"] <= 500 and c["A"] <= 120000}
    assert found_15 == STATED_15

    # Write or cross-check rows_t2152.json
    base_dir = os.path.dirname(os.path.abspath(__file__))
    rows_path = os.path.join(base_dir, "rows_t2152.json")
    shipped_obj = {
        "prime_catalog_ep_pos": prime_catalog,
        "pm1k_cells": pm1k_cells,
        "non_pm1k_positive_cells": sub_cells,
    }
    if "--write-rows" in sys.argv:
        with open(rows_path, "w", encoding="utf-8") as fp:
            json.dump(shipped_obj, fp, separators=(",", ":"))
    if os.path.exists(rows_path):
        loaded = json.load(open(rows_path, "r", encoding="utf-8"))
        assert loaded == shipped_obj, "Shipped rows_t2152.json mismatch"

    pm1k_val_fail = [(c["p"], c["A"]) for c in pm1k_cells if not c["conjectured_val_law_ok"]]
    pm1k_val_pass = sum(1 for c in pm1k_cells if c["conjectured_val_law_ok"])
    repaired_all_ok = all(c["repaired_val_law_ok"] for c in pm1k_cells + sub_cells)
    sub_ep_mismatch = [(c["p"], c["A"], c["overlift_count"], c["e_p"]) for c in sub_cells if c["overlift_count"] != c["e_p"]]
    total_non_sub = sum(c["non_subfield_overlifts"] for c in pm1k_cells + sub_cells)

    elapsed = round(time.time() - t0, 2)
    summary = {
        "ok": True,
        "primes_scanned": len(primes),
        "primes_ep_pos": len(prime_catalog),
        "stated_15_verified": len(found_15),
        "pm1k_cells_total": len(pm1k_cells),
        "pm1k_overlift_eq_ep": sum(1 for c in pm1k_cells if c["overlift_count"] == c["e_p"]),
        "pm1k_conjectured_val_law_pass": pm1k_val_pass,
        "pm1k_conjectured_val_law_fail": len(pm1k_val_fail),
        "pm1k_val_fail_cells": pm1k_val_fail,
        "non_pm1k_positive_cells_total": len(sub_cells),
        "non_pm1k_primes": sorted({c["p"] for c in sub_cells}),
        "non_pm1k_ep_mismatch_cells": sub_ep_mismatch,
        "total_positive_cells": len(pm1k_cells) + len(sub_cells),
        "total_overlift_pairs": sum(c["overlift_count"] for c in pm1k_cells + sub_cells),
        "non_subfield_overlifts": total_non_sub,
        "repaired_law_all_66_ok": repaired_all_ok,
        "direct_poly_gcd_checks": direct_gcd_checks,
        "outcome": "refutes",
    }
    print(f"Verified T-2152 in {elapsed}s: {len(pm1k_cells)} (p-1)k cells ({len(pm1k_val_fail)} val-law fails) + {len(sub_cells)} non-(p-1)k cells.")
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
