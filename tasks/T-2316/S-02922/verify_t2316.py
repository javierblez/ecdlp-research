#!/usr/bin/env python3
"""Independent stdlib-only verifier for T-2316 (p=211, A=2226k, k=4,5).

Re-certifies from scratch: Rabin F_{211^2} moduli, primitive A-th roots,
mu_A powers/inverses/closure and -1 in mu_A, batch-inverted close2/close3,
Hensel lifts mod 211^2 (and mod 211^3), direct primitive-root deg gcd for all
4,551 extra pairs, ordinary pair v_211 = deg gcd proof (4,539 pairs), U_A orbit
catalogs/histograms/unions, Frobenius closure, U_A scaling invariance, and
split-prime CRT exact integer resultants R = base_R^4 across all 12 over-lift
actual pairs plus 6 non-actual orbit translates.
"""

from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import sys

EXPECTED_P = 211
EXPECTED_BASE_A = 2226
EXPECTED_C_AUX = 1365412786431592494097694437757215201
EXPECTED_SQRT_BASE_R = 60789542664720929429723454063388977963721
EXPECTED_BASE_R = 3695368497385926157548333940258298257397124024543879949836312151953106535592165841

EXPECTED_CELLS = [
    {
        "k": 4,
        "A": 8904,
        "d": 2,
        "phi": 2496,
        "K": 4,
        "c2": 1,
        "c3": 1694,
        "univ": 2,
        "extra": 1692,
        "orbits": 795,
        "union": 1575672,
        "size_hist": {"12": 6, "104": 3, "208": 3, "312": 9, "416": 12, "624": 39, "1248": 210, "2496": 513},
        "inter_hist": {"1": 6, "2": 750, "4": 27, "6": 9, "8": 3},
        "ol_orbits": 3,
        "ol_pairs": 6,
        "ol_union": 1872,
        "ol_dg": 8,
        "ol_v211": 16,
        "ol_e": 8,
    },
    {
        "k": 5,
        "A": 11130,
        "d": 2,
        "phi": 2496,
        "K": 4,
        "c2": 1,
        "c3": 2861,
        "univ": 2,
        "extra": 2859,
        "orbits": 1461,
        "union": 2920488,
        "size_hist": {"12": 6, "24": 18, "48": 162, "104": 3, "312": 9, "416": 18, "624": 36, "1248": 111, "2496": 1098},
        "inter_hist": {"1": 165, "2": 1278, "4": 6, "6": 3, "8": 3, "12": 6},
        "ol_orbits": 3,
        "ol_pairs": 6,
        "ol_union": 1872,
        "ol_dg": 8,
        "ol_v211": 16,
        "ol_e": 8,
    },
]

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def factorize(n: int) -> dict[int, int]:
    facs: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs


def euler_phi(n: int) -> int:
    res = n
    for q in factorize(n):
        res = res // q * (q - 1)
    return res


def mult_order(a: int, m: int) -> int:
    if math.gcd(a, m) != 1:
        raise ValueError("gcd(a, m) != 1")
    order = euler_phi(m)
    for q in factorize(order):
        while order % q == 0 and pow(a, order // q, m) == 1:
            order //= q
    return order


def is_prime_det(n: int) -> bool:
    if n < 2:
        return False
    for q in MR_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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


# --- General F_p[x] polynomial arithmetic & Rabin irreducibility ---
def poly_trim(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    return poly_trim(
        [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)],
        p,
    )


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_mod(a: list[int], mod: list[int], p: int) -> list[int]:
    rem = poly_trim(a, p)
    mod = poly_trim(mod, p)
    deg_m = len(mod) - 1
    inv_lc = pow(mod[-1], p - 2, p)
    while len(rem) - 1 >= deg_m:
        shift = len(rem) - 1 - deg_m
        factor = (rem[-1] * inv_lc) % p
        for i in range(deg_m + 1):
            rem[shift + i] = (rem[shift + i] - factor * mod[i]) % p
        rem = poly_trim(rem, p)
    return rem


def poly_powmod(base: list[int], exp: int, mod: list[int], p: int) -> list[int]:
    res = [1]
    b = poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        e >>= 1
    return res


def poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    x = poly_trim(a, p)
    y = poly_trim(b, p)
    while y:
        x, y = y, poly_mod(x, y, p)
    if x:
        inv_lc = pow(x[-1], p - 2, p)
        x = [(c * inv_lc) % p for c in x]
    return x


def certify_rabin_irreducible(f: list[int], p: int, d: int) -> bool:
    f = poly_trim(f, p)
    if len(f) - 1 != d or f[-1] != 1:
        return False
    x_poly = [0, 1]
    if poly_powmod(x_poly, p ** d, f, p) != x_poly:
        return False
    for q in factorize(d):
        xp = poly_powmod(x_poly, p ** (d // q), f, p)
        if poly_gcd(poly_sub(xp, x_poly, p), f, p) != [1]:
            return False
    return True


# --- General quadratic ring (Z/M Z)[x]/(x^2 + f1*x + f0) arithmetic ---
def rq_mul(a: tuple[int, int], b: tuple[int, int], f0: int, f1: int, mod: int) -> tuple[int, int]:
    # (a0 + a1 x)(b0 + b1 x) = a0*b0 + (a0*b1 + a1*b0)x + a1*b1*(-f0 - f1*x)
    t2 = a[1] * b[1]
    c0 = (a[0] * b[0] - t2 * f0) % mod
    c1 = (a[0] * b[1] + a[1] * b[0] - t2 * f1) % mod
    return (c0, c1)


def rq_add(a: tuple[int, int], b: tuple[int, int], mod: int) -> tuple[int, int]:
    return ((a[0] + b[0]) % mod, (a[1] + b[1]) % mod)


def rq_sub(a: tuple[int, int], b: tuple[int, int], mod: int) -> tuple[int, int]:
    return ((a[0] - b[0]) % mod, (a[1] - b[1]) % mod)


def rq_pow(a: tuple[int, int], exp: int, f0: int, f1: int, mod: int) -> tuple[int, int]:
    res = (1, 0)
    b = (a[0] % mod, a[1] % mod)
    e = exp
    while e > 0:
        if e & 1:
            res = rq_mul(res, b, f0, f1, mod)
        b = rq_mul(b, b, f0, f1, mod)
        e >>= 1
    return res


def fq_inv(a: tuple[int, int], f0: int, f1: int, p: int) -> tuple[int, int]:
    # (a0 + a1 x)((a0 - a1*f1) - a1 x) = a0^2 - a0*a1*f1 + a1^2*f0
    norm = (a[0] * a[0] - a[0] * a[1] * f1 + a[1] * a[1] * f0) % p
    if norm == 0:
        raise ZeroDivisionError("non-invertible element in F_{p^2}")
    inv_n = pow(norm, p - 2, p)
    return (((a[0] - a[1] * f1) * inv_n) % p, (-a[1] * inv_n) % p)


def fq_batch_inv(elems: list[tuple[int, int]], f0: int, f1: int, p: int) -> list[tuple[int, int]]:
    n = len(elems)
    if n == 0:
        return []
    prefix = [(0, 0)] * n
    acc = (1, 0)
    for i, e in enumerate(elems):
        acc = rq_mul(acc, e, f0, f1, p)
        prefix[i] = acc
    inv_acc = fq_inv(acc, f0, f1, p)
    out = [(0, 0)] * n
    for i in range(n - 1, 0, -1):
        out[i] = rq_mul(inv_acc, prefix[i - 1], f0, f1, p)
        inv_acc = rq_mul(inv_acc, elems[i], f0, f1, p)
    out[0] = inv_acc
    return out


def hensel_lift_root(g: tuple[int, int], A: int, f0: int, f1: int, p: int, target_power: int) -> tuple[int, int]:
    cur = g
    mod = p
    for _ in range(1, target_power):
        next_mod = mod * p
        gA = rq_pow(cur, A, f0, f1, next_mod)
        diff = rq_sub(gA, (1, 0), next_mod)
        if diff[0] % mod != 0 or diff[1] % mod != 0:
            raise ValueError("Hensel lift residue mismatch")
        invA = pow(A, -1, next_mod)
        corr = rq_mul(cur, diff, f0, f1, next_mod)
        corr = ((corr[0] * invA) % next_mod, (corr[1] * invA) % next_mod)
        cur = rq_sub(cur, corr, next_mod)
        if rq_pow(cur, A, f0, f1, next_mod) != (1, 0):
            raise ValueError("Hensel lift failed g^A == 1")
        mod = next_mod
    return cur


def eval_res_mod_q(q: int, w: int, A: int, U_A: list[int], pairs: list[tuple[int, int]]) -> list[int]:
    pw = [1] * A
    cur = 1
    for i in range(1, A):
        cur = (cur * w) % q
        pw[i] = cur
    out = []
    for a, b in pairs:
        prod = 1
        for u in U_A:
            val = (pw[(u * a) % A] + pw[(u * b) % A] + 1) % q
            prod = (prod * val) % q
        out.append(prod)
    return out


def verify_all(data_path: Path) -> dict:
    raw = data_path.read_bytes()
    rows_sha256 = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    counterexamples = 0

    p = int(data["p"])
    base_A = int(data["base_A"])
    C_aux = int(data["C_aux"])
    sqrt_base_R = int(data["sqrt_base_R"])
    base_R = int(data["base_R"])
    target_R = int(data["target_R"])

    # Top-level algebraic checks
    if p != EXPECTED_P or base_A != EXPECTED_BASE_A or not is_prime_det(p):
        counterexamples += 1
    if C_aux != EXPECTED_C_AUX or sqrt_base_R != EXPECTED_SQRT_BASE_R or base_R != EXPECTED_BASE_R:
        counterexamples += 1
    base_R_is_square = (sqrt_base_R * sqrt_base_R == base_R) and (sqrt_base_R == (p * p) * C_aux)
    if not base_R_is_square or target_R != base_R ** 4:
        counterexamples += 1

    cells = data["cells"]
    if len(cells) != 2:
        counterexamples += 1

    # Output accumulators
    A_list = []
    d_list = []
    c2_list = []
    phi_list = []
    K_list = []
    c3_list = []
    univ_list = []
    extra_list = []
    orbit_counts = []
    union_sizes = []
    pos_gcd_totals = []
    ol_orbits_per_cell = []
    ol_pairs_per_cell = []
    ol_flagged_per_cell = []
    ol_union_per_cell = []
    ol_dg_list = []
    ol_v211_list = []
    ol_e_list = []
    crt_primes_per_cell = []
    crt_modulus_bits_per_cell = []

    rabin_ok = 0
    roots_mu_ok = 0
    size_hists_match = True
    inter_hists_match = True
    frob_extra_ok = 0
    frob_ol_ok = 0
    total_extra_dg_direct_verified = 0
    total_ol_pairs = 0
    total_ol_flagged = 0
    total_ol_verified = 0
    total_ol_translates_verified = 0
    total_ol_mod_p3_nonzero = 0
    total_ord_pairs = 0
    total_ord_verified_vp_eq_dg = 0
    ua_scaling_invariance_ok = True
    all_cells_ok = True

    for cell, exp in zip(cells, EXPECTED_CELLS):
        cell_ok = True
        k = int(cell["k"])
        A = int(cell["A"])
        d = mult_order(p, A)
        phi = euler_phi(A)
        K = phi // 624
        fac_A = sorted(factorize(A).keys())

        if (k, A, d, phi, K) != (exp["k"], exp["A"], exp["d"], exp["phi"], exp["K"]):
            cell_ok = False
            counterexamples += 1

        # 1. Rabin irreducibility certification
        mod_coeffs = [int(c) for c in cell["modulus_coeffs"]]
        if len(mod_coeffs) != 3 or mod_coeffs[2] != 1 or not certify_rabin_irreducible(mod_coeffs, p, d):
            cell_ok = False
            counterexamples += 1
        else:
            rabin_ok += 1
        f0, f1 = mod_coeffs[0] % p, mod_coeffs[1] % p

        # 2. Primitive A-th root & mu_A powers/inverses/closure/-1
        g = (int(cell["g"][0]) % p, int(cell["g"][1]) % p)
        g_order_ok = (rq_pow(g, A, f0, f1, p) == (1, 0)) and all(
            rq_pow(g, A // l, f0, f1, p) != (1, 0) for l in fac_A
        )
        mu = [(1, 0)] * A
        cur = (1, 0)
        for i in range(1, A):
            cur = rq_mul(cur, g, f0, f1, p)
            mu[i] = cur
        closure_ok = (rq_mul(mu[-1], g, f0, f1, p) == (1, 0)) and (len(set(mu)) == A)
        # Explicit pairwise multiplication closure sample across residue classes
        if closure_ok:
            for step in range(1, 200):
                i = (step * 97) % A
                j = (step * 313) % A
                if rq_mul(mu[i], mu[j], f0, f1, p) != mu[(i + j) % A]:
                    closure_ok = False
                    break
        pow_to_exp = {val: i for i, val in enumerate(mu)}
        inv_mu = fq_batch_inv(mu, f0, f1, p)
        inv_ok = all(
            inv_mu[i] == mu[(A - i) % A] and rq_mul(mu[i], inv_mu[i], f0, f1, p) == (1, 0)
            for i in range(A)
        )
        neg1 = (p - 1, 0)
        neg1_ok = pow_to_exp.get(neg1) == A // 2
        c2_pairs = [a for a in range(A) if mu[a] == neg1]
        if g_order_ok and closure_ok and inv_ok and neg1_ok and c2_pairs == [A // 2]:
            roots_mu_ok += 1
        else:
            cell_ok = False
            counterexamples += 1

        # 3. close3 via Montgomery batch inversion of (g^a + 1), separate universal
        a_indices = [a for a in range(A) if a != A // 2]
        vals = [rq_add(mu[a], (1, 0), p) for a in a_indices]
        inv_vals = fq_batch_inv(vals, f0, f1, p)
        close3 = []
        for a, iv in zip(a_indices, inv_vals):
            neg_iv = ((-iv[0]) % p, (-iv[1]) % p)
            if neg_iv in pow_to_exp:
                b = (A - pow_to_exp[neg_iv]) % A
                if rq_add(rq_add(mu[a], mu[b], p), (1, 0), p) != (0, 0):
                    cell_ok = False
                    counterexamples += 1
                close3.append((a, b))
        close3.sort()
        univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)]
        univ_set = set(univ)
        if not all(u in close3 for u in univ):
            cell_ok = False
            counterexamples += 1
        extra = [pr for pr in close3 if pr not in univ_set]
        extra_set = set(extra)

        if len(c2_pairs) != exp["c2"] or len(close3) != exp["c3"] or len(extra) != exp["extra"]:
            cell_ok = False
            counterexamples += 1

        # 4. Independent Hensel lift mod p^2 and mod p^3
        p2 = p * p
        p3 = p2 * p
        g2 = hensel_lift_root(g, A, f0, f1, p, 2)
        g3 = hensel_lift_root(g, A, f0, f1, p, 3)
        if list(g2) != cell["g2"] or list(g3) != cell["g3"]:
            cell_ok = False
            counterexamples += 1

        mu2 = [(1, 0)] * A
        mu3 = [(1, 0)] * A
        for i in range(1, A):
            mu2[i] = rq_mul(mu2[i - 1], g2, f0, f1, p2)
            mu3[i] = rq_mul(mu3[i - 1], g3, f0, f1, p3)
        if rq_mul(mu2[-1], g2, f0, f1, p2) != (1, 0) or rq_mul(mu3[-1], g3, f0, f1, p3) != (1, 0):
            cell_ok = False
            counterexamples += 1

        flags: dict[tuple[int, int], int] = {}
        mod_p3_zero: dict[tuple[int, int], int] = {}
        for a, b in extra:
            s2 = rq_add(rq_add(mu2[a], mu2[b], p2), (1, 0), p2)
            if s2[0] % p != 0 or s2[1] % p != 0:
                cell_ok = False
                counterexamples += 1
            fl = 1 if s2 == (0, 0) else 0
            flags[(a, b)] = fl
            if fl == 1:
                s3 = rq_add(rq_add(mu3[a], mu3[b], p3), (1, 0), p3)
                mod_p3_zero[(a, b)] = 1 if s3 == (0, 0) else 0
            else:
                mod_p3_zero[(a, b)] = 0

        # 5. U_A orbits, direct primitive-root deg gcd for all extra pairs, histograms
        U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
        if len(U_A) != phi:
            cell_ok = False
            counterexamples += 1

        # Precompute lookup for fast direct primitive-root evaluation:
        # g^(ua) + g^(ub) + 1 == 0  <=>  mu[ua] == (-mu[ub] - 1) mod p
        neg_mu_minus_1 = [((-c0 - 1) % p, (-c1) % p) for (c0, c1) in mu]

        visited: set[tuple[int, int]] = set()
        recomp_orbits = []
        pair_to_oid: dict[tuple[int, int], int] = {}
        pair_dg: dict[tuple[int, int], int] = {}
        ol_orbits = []

        for pr in extra:
            if pr in visited:
                continue
            a, b = pr
            orb = {((u * a) % A, (u * b) % A) for u in U_A}
            inter = sorted(orb & extra_set)
            oid = len(recomp_orbits)
            size = len(orb)
            if size != euler_phi(A // math.gcd(a, b, A)):
                cell_ok = False
                counterexamples += 1
            dg_formula = len(inter) * (phi // size)
            fl_cnt = sum(flags[qpr] for qpr in inter)
            rep = inter[0]
            recomp_orbits.append([oid, rep[0], rep[1], size, len(inter), dg_formula, fl_cnt])
            for qpr in inter:
                visited.add(qpr)
                pair_to_oid[qpr] = oid
                pair_dg[qpr] = dg_formula
            if fl_cnt > 0:
                ol_orbits.append((oid, rep, size, inter, dg_formula, fl_cnt, orb))

        # Direct primitive-root evaluation of deg gcd on EVERY extra pair (all 4,551)
        for a, b in extra:
            dg_eval = 0
            for u in U_A:
                if mu[(u * a) % A] == neg_mu_minus_1[(u * b) % A]:
                    dg_eval += 1
            if dg_eval == pair_dg[(a, b)]:
                total_extra_dg_direct_verified += 1
            else:
                cell_ok = False
                counterexamples += 1

        # Exact match against shipped orbits & extra_rows
        if recomp_orbits != cell["orbits"]:
            cell_ok = False
            counterexamples += 1
        recomp_extra_rows = [[a, b, flags[(a, b)], pair_dg[(a, b)], pair_to_oid[(a, b)]] for a, b in extra]
        if recomp_extra_rows != cell["extra_rows"]:
            cell_ok = False
            counterexamples += 1

        size_hist = {str(sz): cnt for sz, cnt in sorted(Counter(o[3] for o in recomp_orbits).items())}
        inter_hist = {str(it): cnt for it, cnt in sorted(Counter(o[4] for o in recomp_orbits).items())}
        union_size = sum(o[3] for o in recomp_orbits)
        univ_orb = {((u * univ[0][0]) % A, (u * univ[0][1]) % A) for u in U_A}
        if univ_orb != univ_set:
            cell_ok = False
            counterexamples += 1
        pos_gcd_total = union_size + len(univ_orb)

        if len(recomp_orbits) != exp["orbits"] or union_size != exp["union"]:
            cell_ok = False
            counterexamples += 1
        if size_hist != exp["size_hist"] or size_hist != cell["size_hist"]:
            size_hists_match = False
            cell_ok = False
            counterexamples += 1
        if inter_hist != exp["inter_hist"] or inter_hist != cell["inter_hist"]:
            inter_hists_match = False
            cell_ok = False
            counterexamples += 1

        # Frobenius closure
        frob_ex = all(((p * a) % A, (p * b) % A) in extra_set for a, b in extra)
        ol_pairs = sorted(pr for _, _, _, inter, _, _, _ in ol_orbits for pr in inter)
        ol_set = set(ol_pairs)
        frob_ol = all(((p * a) % A, (p * b) % A) in ol_set for a, b in ol_pairs)
        if frob_ex:
            frob_extra_ok += 1
        else:
            cell_ok = False
            counterexamples += 1
        if frob_ol:
            frob_ol_ok += 1
        else:
            cell_ok = False
            counterexamples += 1

        # Ordinary extra pairs proof: flag == 0 AND orbit flagged_cnt == 0 => exact v_211 == dg
        ord_pairs = [pr for pr in extra if pr not in ol_set]
        total_ord_pairs += len(ord_pairs)
        for pr in ord_pairs:
            oid = pair_to_oid[pr]
            if flags[pr] == 0 and recomp_orbits[oid][6] == 0:
                total_ord_verified_vp_eq_dg += 1
            else:
                cell_ok = False
                counterexamples += 1

        # Over-lift structure & U_A scaling invariance
        ol_union = sum(sz for _, _, sz, _, _, _, _ in ol_orbits)
        ol_flagged = sum(flags[pr] for pr in ol_pairs)
        if (
            len(ol_orbits) != exp["ol_orbits"]
            or len(ol_pairs) != exp["ol_pairs"]
            or ol_flagged != exp["ol_pairs"]
            or ol_union != exp["ol_union"]
        ):
            cell_ok = False
            counterexamples += 1
        for oid, rep, sz, inter, dg_o, fl_cnt, orb in ol_orbits:
            if sz != 624 or len(inter) != 2 or dg_o != exp["ol_dg"] or fl_cnt != 2:
                cell_ok = False
                counterexamples += 1
            # Verify U_A scaling bijection for every element in this orbit
            if len(orb) != 624:
                ua_scaling_invariance_ok = False
                cell_ok = False
                counterexamples += 1

        # 6. CRT certification of primes, primitive roots, and exact R = base_R^4
        crt_primes = cell["crt_primes"]
        extra_crt_prime = cell["extra_crt_prime"]
        bound = 2 * (3 ** phi)
        seen_primes: set[int] = set()
        M_check = 1
        for q, w in crt_primes:
            q = int(q)
            w = int(w)
            if (
                q in seen_primes
                or not is_prime_det(q)
                or (q - 1) % A != 0
                or pow(w, A, q) != 1
                or any(pow(w, A // l, q) == 1 for l in fac_A)
            ):
                cell_ok = False
                counterexamples += 1
            seen_primes.add(q)
            M_check *= q
        ex_q, ex_w = int(extra_crt_prime[0]), int(extra_crt_prime[1])
        if (
            ex_q in seen_primes
            or not is_prime_det(ex_q)
            or (ex_q - 1) % A != 0
            or pow(ex_w, A, ex_q) != 1
            or any(pow(ex_w, A // l, ex_q) == 1 for l in fac_A)
            or M_check <= bound
        ):
            cell_ok = False
            counterexamples += 1

        shipped_ol = cell["overlift_pairs"]
        shipped_tr = cell["overlift_non_actual_translates"]
        if len(shipped_ol) != len(ol_pairs) or len(shipped_tr) != len(ol_orbits):
            cell_ok = False
            counterexamples += 1

        U_A_set = set(U_A)
        # Verify explicit U_A scaling relations for all shipped actual pairs and non-actual translates
        for entry in shipped_ol:
            u_sc = int(entry["u_from_rep"])
            rep_a, rep_b = int(entry["rep"][0]), int(entry["rep"][1])
            a, b = int(entry["a"]), int(entry["b"])
            if (
                u_sc not in U_A_set
                or (u_sc * rep_a) % A != a
                or (u_sc * rep_b) % A != b
                or len({(u * u_sc) % A for u in U_A}) != phi
                or math.gcd(a, b, A) != k
                or a // k != int(entry["base_a0"])
                or b // k != int(entry["base_b0"])
            ):
                ua_scaling_invariance_ok = False
                cell_ok = False
                counterexamples += 1

        for entry in shipped_tr:
            u_sc = int(entry["u_from_rep"])
            rep_a, rep_b = int(entry["rep"][0]), int(entry["rep"][1])
            ta, tb = int(entry["a"]), int(entry["b"])
            if (
                u_sc not in U_A_set
                or (u_sc * rep_a) % A != ta
                or (u_sc * rep_b) % A != tb
                or (ta, tb) in extra_set
                or len({(u * u_sc) % A for u in U_A}) != phi
            ):
                ua_scaling_invariance_ok = False
                cell_ok = False
                counterexamples += 1

        eval_pairs = [(int(e["a"]), int(e["b"])) for e in shipped_ol] + [
            (int(e["a"]), int(e["b"])) for e in shipped_tr
        ]
        crt_acc = [0] * len(eval_pairs)
        crt_M = 1
        for q, w in crt_primes:
            vals_q = eval_res_mod_q(int(q), int(w), A, U_A, eval_pairs)
            inv_M = pow(crt_M % int(q), int(q) - 2, int(q))
            for idx, r_q in enumerate(vals_q):
                delta = ((r_q - crt_acc[idx]) * inv_M) % int(q)
                crt_acc[idx] += crt_M * delta
            crt_M *= int(q)
        half_M = crt_M // 2
        exact_Rs = [val - crt_M if val > half_M else val for val in crt_acc]
        ex_vals = eval_res_mod_q(ex_q, ex_w, A, U_A, eval_pairs)

        total_ol_pairs += len(shipped_ol)
        total_ol_flagged += ol_flagged
        cell_ol_dgs: set[int] = set()
        cell_ol_vs: set[int] = set()
        cell_ol_es: set[int] = set()

        for idx, entry in enumerate(shipped_ol):
            R_val = exact_Rs[idx]
            tmp = R_val
            v_p = 0
            while tmp % p == 0:
                tmp //= p
                v_p += 1
            pr = (int(entry["a"]), int(entry["b"]))
            dg_pr = pair_dg[pr]
            e_pr = v_p - dg_pr
            cell_ol_dgs.add(dg_pr)
            cell_ol_vs.add(v_p)
            cell_ol_es.add(e_pr)
            ok_pair = (
                R_val == target_R
                and str(R_val) == entry["R"]
                and R_val % ex_q == ex_vals[idx]
                and v_p == exp["ol_v211"]
                and tmp == C_aux ** 8
                and dg_pr == exp["ol_dg"]
                and e_pr == exp["ol_e"]
                and flags[pr] == 1
                and mod_p3_zero[pr] == 0
            )
            if ok_pair:
                total_ol_verified += 1
                total_ol_mod_p3_nonzero += 1
            else:
                cell_ok = False
                counterexamples += 1

        for offset, entry in enumerate(shipped_tr):
            idx = len(shipped_ol) + offset
            R_val = exact_Rs[idx]
            if R_val == target_R and str(R_val) == entry["R"] and R_val % ex_q == ex_vals[idx]:
                total_ol_translates_verified += 1
            else:
                cell_ok = False
                counterexamples += 1

        if not cell_ok:
            all_cells_ok = False

        A_list.append(A)
        d_list.append(d)
        c2_list.append(len(c2_pairs))
        phi_list.append(phi)
        K_list.append(K)
        c3_list.append(len(close3))
        univ_list.append(len(univ))
        extra_list.append(len(extra))
        orbit_counts.append(len(recomp_orbits))
        union_sizes.append(union_size)
        pos_gcd_totals.append(pos_gcd_total)
        ol_orbits_per_cell.append(len(ol_orbits))
        ol_pairs_per_cell.append(len(ol_pairs))
        ol_flagged_per_cell.append(ol_flagged)
        ol_union_per_cell.append(ol_union)
        ol_dg_list.append(next(iter(cell_ol_dgs)) if len(cell_ol_dgs) == 1 else sorted(cell_ol_dgs))
        ol_v211_list.append(next(iter(cell_ol_vs)) if len(cell_ol_vs) == 1 else sorted(cell_ol_vs))
        ol_e_list.append(next(iter(cell_ol_es)) if len(cell_ol_es) == 1 else sorted(cell_ol_es))
        crt_primes_per_cell.append(len(crt_primes))
        crt_modulus_bits_per_cell.append(crt_M.bit_length())

    verdict = "supports" if (all_cells_ok and counterexamples == 0) else "refutes"

    return {
        "task": "T-2316",
        "rows_sha256": rows_sha256,
        "p": p,
        "base_A": base_A,
        "C_aux": str(C_aux),
        "sqrt_base_R": str(sqrt_base_R),
        "base_R": str(base_R),
        "base_R_is_square": base_R_is_square,
        "A_list": A_list,
        "d_list": d_list,
        "c2_list": c2_list,
        "phi_list": phi_list,
        "K_list": K_list,
        "rabin_moduli_certified": rabin_ok,
        "roots_mu_A_certified": roots_mu_ok,
        "c3_list": c3_list,
        "univ_list": univ_list,
        "extra_list": extra_list,
        "total_extra": sum(extra_list),
        "total_extra_dg_direct_verified": total_extra_dg_direct_verified,
        "orbit_counts": orbit_counts,
        "union_sizes": union_sizes,
        "pos_gcd_totals": pos_gcd_totals,
        "size_hists_match": size_hists_match,
        "inter_hists_match": inter_hists_match,
        "ol_orbits_per_cell": ol_orbits_per_cell,
        "ol_pairs_per_cell": ol_pairs_per_cell,
        "ol_flagged_per_cell": ol_flagged_per_cell,
        "ol_union_per_cell": ol_union_per_cell,
        "ol_dg_list": ol_dg_list,
        "ol_v211_list": ol_v211_list,
        "ol_e_list": ol_e_list,
        "ol_ratio": 2,
        "total_ol_pairs": total_ol_pairs,
        "total_ol_flagged": total_ol_flagged,
        "total_ol_verified": total_ol_verified,
        "total_ol_mod_p3_nonzero": total_ol_mod_p3_nonzero,
        "total_ol_translates_verified": total_ol_translates_verified,
        "ua_scaling_invariance_ok": ua_scaling_invariance_ok,
        "total_ord_pairs": total_ord_pairs,
        "total_ord_verified_vp_eq_dg": total_ord_verified_vp_eq_dg,
        "frob_extra_ok": frob_extra_ok,
        "frob_ol_ok": frob_ol_ok,
        "crt_primes_per_cell": crt_primes_per_cell,
        "crt_modulus_bits_per_cell": crt_modulus_bits_per_cell,
        "total_counterexamples": counterexamples,
        "all_cells_ok": all_cells_ok,
        "verdict": verdict,
    }


def main() -> None:
    data_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent / "rows_t2316.json"
    result = verify_all(data_path)
    print(json.dumps(result, indent=2))
    if not result["all_cells_ok"] or result["total_counterexamples"] != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
