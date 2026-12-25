#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9383 (D-07):
Classical modular polynomial Phi_2(X, Y) 2-isogeny volcano degree classification,
explicit Velu 2-isogeny cross-check, and prime-subgroup order & dlog invariance
along multi-step 2-isogeny walks over p in {1009, 2003, 4001, 8009}
(plus a 6-curve p=1013 = 5 mod 8 supplement demonstrating v_2(t^2 - 4p) = 4,
which is algebraically forbidden for p = 1, 3 mod 8).
"""

import json
import sys
import time


PRIMES = [1009, 2003, 4001, 8009]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 325, 9375, 28178, 450775, 9780504, 1795265022]:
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


def v2(n: int) -> int:
    if n == 0:
        return 999
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def kronecker_2(D: int) -> int:
    """Kronecker symbol (D / 2) for discriminant D = 0, 1 mod 4."""
    if D % 2 == 0:
        return 0
    r = D % 8
    return 1 if r in (1, 7) else -1


def volcano_height_and_kron(D: int):
    """Extract maximal 2-adic conductor valuation h = v_2(c) with D = c^2 * D0, D0 = 0, 1 mod 4."""
    h = 0
    D0 = D
    while D0 % 4 == 0:
        cand = D0 // 4
        if cand % 4 in (0, 1):
            D0 = cand
            h += 1
        else:
            break
    return h, kronecker_2(D0), D0


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# ---------- Polynomial arithmetic over F_p ----------

def poly_trim(a, p: int):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_sub(a, b, p: int):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_mul(a, b, p: int):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_divmod(a, b, p: int):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    db = len(b) - 1
    inv_lc = pow(b[-1], -1, p)
    q = [0] * max(0, len(a) - db)
    r = list(a)
    while len(r) >= len(b):
        deg = len(r) - len(b)
        coef = (r[-1] * inv_lc) % p
        q[deg] = coef
        for i in range(len(b)):
            r[deg + i] = (r[deg + i] - coef * b[i]) % p
        r = poly_trim(r, p)
    return poly_trim(q, p), r


def poly_gcd(a, b, p: int):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if a:
        inv_lc = pow(a[-1], -1, p)
        a = [(c * inv_lc) % p for c in a]
    return a


def poly_powmod(base, exp: int, mod_poly, p: int):
    res = [1]
    cur = poly_divmod(base, mod_poly, p)[1]
    while exp > 0:
        if exp & 1:
            res = poly_divmod(poly_mul(res, cur, p), mod_poly, p)[1]
        cur = poly_divmod(poly_mul(cur, cur, p), mod_poly, p)[1]
        exp >>= 1
    return res


def poly_roots_with_mult(f, p: int):
    """Deterministically find all F_p-roots of f (deg <= 3) with exact multiplicities."""
    f = poly_trim(f, p)
    if len(f) <= 1:
        return []
    xp = poly_powmod([0, 1], p, f, p)
    xpx = poly_sub(xp, [0, 1], p)
    g = poly_gcd(f, xpx, p)
    distinct = []

    def split(h, shift_seed: int):
        deg = len(h) - 1
        if deg == 0:
            return
        if deg == 1:
            distinct.append((-h[0] * pow(h[1], -1, p)) % p)
            return
        if deg == 2:
            b_c, c_c = h[1], h[0]
            disc = (b_c * b_c - 4 * c_c) % p
            sd = mod_sqrt(disc, p)
            assert sd is not None
            inv2 = pow(2, -1, p)
            r1 = ((-b_c + sd) * inv2) % p
            r2 = ((-b_c - sd) * inv2) % p
            distinct.append(r1)
            if r2 != r1:
                distinct.append(r2)
            return
        for a in range(shift_seed, shift_seed + p):
            ap = a % p
            pw = poly_powmod([ap, 1], (p - 1) // 2, h, p)
            d = poly_gcd(poly_sub(pw, [1], p), h, p)
            if 1 <= len(d) - 1 < deg:
                q, rem = poly_divmod(h, d, p)
                assert not rem
                split(d, a + 1)
                split(q, a + 1)
                return
        raise RuntimeError("split failed")

    split(g, 1)
    distinct = sorted(set(distinct))
    roots_mult = []
    cur = list(f)
    for r in distinct:
        mult = 0
        lin = [(-r) % p, 1]
        while True:
            q, rem = poly_divmod(cur, lin, p)
            if not rem:
                mult += 1
                cur = q
            else:
                break
        assert mult >= 1
        for _ in range(mult):
            roots_mult.append(r)
    return sorted(roots_mult)


# ---------- Elliptic curves, Phi_2(X, Y), and explicit Velu 2-isogenies ----------

def j_invariant(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * b * b) % p
    return (num * pow(den, -1, p)) % p


def phi2_eval(X: int, Y: int, p: int) -> int:
    X %= p
    Y %= p
    X2 = (X * X) % p
    Y2 = (Y * Y) % p
    val = (
        X2 * X
        + Y2 * Y
        - X2 * Y2
        + 1488 * (X2 * Y + X * Y2)
        - 162000 * (X2 + Y2)
        + 40773375 * X * Y
        + 8748000000 * (X + Y)
        - 157464000000000
    )
    return val % p


def phi2_poly_in_Y(j: int, p: int):
    j %= p
    j2 = (j * j) % p
    j3 = (j2 * j) % p
    c0 = (j3 - 162000 * j2 + 8748000000 * j - 157464000000000) % p
    c1 = (1488 * j2 + 40773375 * j + 8748000000) % p
    c2 = (-j2 + 1488 * j - 162000) % p
    c3 = 1
    return [c0, c1, c2, c3]


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    # Unreduced double-and-add (never k %= r)
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def make_order_counter(p: int):
    pts_table = [0] * p
    pts_table[0] = 1
    for y in range(1, (p + 1) // 2):
        pts_table[(y * y) % p] = 2
    x3 = [(x * x * x) % p for x in range(p)]

    def count_order(a: int, b: int) -> int:
        pt = pts_table
        acc = 1
        ax = 0
        for x in range(p):
            acc += pt[(x3[x] + ax + b) % p]
            ax += a
            if ax >= p:
                ax -= p
        return acc

    return count_order


def velu2_curve_and_map(a: int, b: int, x0: int, p: int):
    t = (3 * x0 * x0 + a) % p
    assert t != 0
    w = (x0 * t) % p
    a_p = (a - 5 * t) % p
    b_p = (b - 7 * w) % p
    return a_p, b_p, t


def velu2_eval(P, x0: int, t: int, p: int):
    if P is None:
        return None
    x, y = P
    if x == x0 and y == 0:
        return None
    dx = (x - x0) % p
    inv_dx = pow(dx, -1, p)
    X = (x + t * inv_dx) % p
    Y = (y * (1 - t * inv_dx * inv_dx)) % p
    return (X, Y)


def two_torsion_xs(a: int, b: int, p: int):
    return poly_roots_with_mult([b % p, a % p, 0, 1], p)


def find_prime_subgroup_gen(a: int, b: int, p: int, order: int):
    cof = 1
    r = order
    while r % 2 == 0:
        r //= 2
        cof *= 2
    if r <= 3 or not is_prime(r):
        return None, None, None
    for x in range(1, p):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is None:
            continue
        P = ec_mul(cof, (x, y), a, p)
        if P is not None and ec_mul(r, P, a, p) is None:
            return r, cof, P
    return None, None, None


def verify_curve_kohel_and_velu(a: int, b: int, j: int, order: int, D: int, p: int, count_order):
    """Returns (violations_inc, deg, role_key, velu_edges_inc)."""
    viol = 0
    h, kron2, _ = volcano_height_and_kron(D)
    phi2_roots = poly_roots_with_mult(phi2_poly_in_Y(j, p), p)
    tors_xs = two_torsion_xs(a, b, p)
    deg = len(tors_xs)

    if len(phi2_roots) != deg:
        viol += 1

    if h == 0:
        if deg != 1 + kron2:
            viol += 1
        role = "flat_surface_deg0" if deg == 0 else ("flat_surface_deg1" if deg == 1 else "other")
    else:
        if deg == 3:
            role = "crater_or_interior_deg3"
        elif deg == 1:
            role = "floor_deg1"
        else:
            role = "other"
            viol += 1

    velu_js = []
    for x0 in tors_xs:
        a_p, b_p, _ = velu2_curve_and_map(a, b, x0, p)
        j_p = j_invariant(a_p, b_p, p)
        velu_js.append(j_p)
        if phi2_eval(j, j_p, p) != 0:
            viol += 1
        if count_order(a_p, b_p) != order:
            viol += 1
    if sorted(velu_js) != phi2_roots:
        viol += 1
    return viol, deg, role, len(tors_xs)


def main():
    t0 = time.perf_counter()
    violations = 0

    total_curves = 0
    curves_per_prime = {}
    v2_hist = {"0": 0, "2": 0, "3": 0, "5": 0, "6": 0, "ge7": 0}
    degree_counts = {"0": 0, "1": 0, "3": 0}
    kohel_role_counts = {
        "flat_surface_deg0": 0,
        "flat_surface_deg1": 0,
        "crater_or_interior_deg3": 0,
        "floor_deg1": 0,
    }
    velu_edges_checked = 0
    phi2_root_multiset_matches = 0

    walk_curves_tested = 0
    walk_total_steps = 0
    walk_order_checks = 0
    walk_dlog_checks = 0

    for p in PRIMES:
        count_order = make_order_counter(p)
        # Realizable v_2(t^2 - 4p) strata depend strictly on p mod 8:
        #   p = 1 mod 8 -> v_2 in {0, 2, 5, 6, ...} (v_2 = 3, 4 impossible)
        #   p = 3 mod 8 -> v_2 in {0, 2, 3}         (v_2 >= 4 impossible)
        if p % 8 == 1:
            bucket_targets = {"0": 6, "2": 6, "5": 6, "6": 6}
        else:
            bucket_targets = {"0": 8, "2": 8, "3": 8}

        buckets = {k: [] for k in bucket_targets}
        seen_j = set()

        a, b = 1, 1
        while any(len(buckets[k]) < bucket_targets[k] for k in bucket_targets):
            disc = (4 * a * a * a + 27 * b * b) % p
            if disc != 0 and a % p != 0 and b % p != 0:
                j = j_invariant(a, b, p)
                if j not in (0, 1728 % p) and j not in seen_j:
                    order = count_order(a, b)
                    t_frob = p + 1 - order
                    if t_frob != 0:
                        D = t_frob * t_frob - 4 * p
                        vv = v2(D)
                        bkey = str(vv)
                        if bkey in buckets and len(buckets[bkey]) < bucket_targets[bkey]:
                            seen_j.add(j)
                            buckets[bkey].append((a, b, j, order, t_frob, D, vv))
            b += 1
            if b >= p:
                b = 1
                a += 1
                if a >= p:
                    raise RuntimeError(f"exhausted search for p={p}")

        curves_p = []
        for k in bucket_targets:
            curves_p.extend(buckets[k])
        curves_per_prime[str(p)] = len(curves_p)
        total_curves += len(curves_p)

        for a, b, j, order, t_frob, D, vv in curves_p:
            hk = "ge7" if vv >= 7 else str(vv)
            v2_hist[hk] += 1
            dv, deg, role, nedges = verify_curve_kohel_and_velu(a, b, j, order, D, p, count_order)
            violations += dv
            if str(deg) in degree_counts:
                degree_counts[str(deg)] += 1
            else:
                violations += 1
            if role in kohel_role_counts:
                kohel_role_counts[role] += 1
            else:
                violations += 1
            velu_edges_checked += nedges
            if dv == 0:
                phi2_root_multiset_matches += 1

        # (3): Multi-step 2-isogeny walks on 4 certified curves per prime with order = 2^k * r (r > 3 prime)
        walk_candidates = []
        used_ab = set()
        for a, b, j, order, t_frob, D, vv in curves_p:
            if order % 2 == 0:
                r, cof, P = find_prime_subgroup_gen(a, b, p, order)
                if r is not None:
                    walk_candidates.append((a, b, order, r, cof, P))
                    used_ab.add((a, b))
            if len(walk_candidates) >= 4:
                break
        a_s, b_s = 1, 1
        while len(walk_candidates) < 4:
            if (a_s, b_s) not in used_ab and (4 * a_s ** 3 + 27 * b_s ** 2) % p != 0:
                order = count_order(a_s, b_s)
                if order % 2 == 0 and p + 1 - order != 0:
                    r, cof, P = find_prime_subgroup_gen(a_s, b_s, p, order)
                    if r is not None:
                        walk_candidates.append((a_s, b_s, order, r, cof, P))
                        used_ab.add((a_s, b_s))
            b_s += 1
            if b_s >= p:
                b_s = 1
                a_s += 1

        for w_idx, (a0, b0, order0, r, cof, P0) in enumerate(walk_candidates):
            walk_curves_tested += 1
            cur_a, cur_b = a0, b0
            prev_j = None
            steps = []
            for _ in range(4):
                xs = two_torsion_xs(cur_a, cur_b, p)
                assert len(xs) >= 1
                chosen = None
                for x0 in xs:
                    na, nb, nt = velu2_curve_and_map(cur_a, cur_b, x0, p)
                    nj = j_invariant(na, nb, p)
                    if chosen is None or (prev_j is not None and nj != prev_j):
                        chosen = (x0, na, nb, nt, nj)
                        if prev_j is None or nj != prev_j:
                            break
                x0, na, nb, nt, nj = chosen
                if phi2_eval(j_invariant(cur_a, cur_b, p), nj, p) != 0:
                    violations += 1
                if count_order(na, nb) != order0:
                    violations += 1
                prev_j = j_invariant(cur_a, cur_b, p)
                steps.append((x0, nt, na, nb))
                cur_a, cur_b = na, nb
                walk_total_steps += 1

            def apply_walk(pt):
                Q = pt
                for x0_s, t_s, na_s, nb_s in steps:
                    Q = velu2_eval(Q, x0_s, t_s, p)
                    if not on_curve(Q, na_s, nb_s, p):
                        return "OFF_CURVE"
                return Q

            P_end = apply_walk(P0)
            if P_end == "OFF_CURVE" or P_end is None:
                violations += 1
            else:
                if ec_mul(r, P0, a0, p) is not None:
                    violations += 1
                if ec_mul(r, P_end, cur_a, p) is not None:
                    violations += 1
                walk_order_checks += 1
                for s_idx in range(1, 21):
                    n_sc = ((s_idx * 1103515245 + w_idx * 97 + p) % (r - 1)) + 1
                    lhs = apply_walk(ec_mul(n_sc, P0, a0, p))
                    rhs = ec_mul(n_sc, P_end, cur_a, p)
                    if lhs != rhs or lhs is None:
                        violations += 1
                    walk_dlog_checks += 1

    # Bonus verification on p = 1013 = 5 mod 8 demonstrating v_2(t^2 - 4p) = 4 (height h = 2)
    p_bonus = 1013
    count_bonus = make_order_counter(p_bonus)
    seen_j_b = set()
    v2_4_bonus_curves = 0
    v2_4_bonus_edges = 0
    a_b, b_b = 1, 1
    while v2_4_bonus_curves < 6:
        if (4 * a_b ** 3 + 27 * b_b ** 2) % p_bonus != 0:
            jb = j_invariant(a_b, b_b, p_bonus)
            if jb not in (0, 1728 % p_bonus) and jb not in seen_j_b:
                ob = count_bonus(a_b, b_b)
                tb = p_bonus + 1 - ob
                if tb != 0:
                    Db = tb * tb - 4 * p_bonus
                    if v2(Db) == 4:
                        seen_j_b.add(jb)
                        dv, _, _, ne = verify_curve_kohel_and_velu(a_b, b_b, jb, ob, Db, p_bonus, count_bonus)
                        violations += dv
                        v2_4_bonus_curves += 1
                        v2_4_bonus_edges += ne
        b_b += 1
        if b_b >= p_bonus:
            b_b = 1
            a_b += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9383_phi2_volcano.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9383",
        "primes_tested": PRIMES,
        "total_curves_certified": total_curves,
        "curves_per_prime_1009": curves_per_prime["1009"],
        "curves_per_prime_2003": curves_per_prime["2003"],
        "curves_per_prime_4001": curves_per_prime["4001"],
        "curves_per_prime_8009": curves_per_prime["8009"],
        "v2_0_count": v2_hist["0"],
        "v2_2_count": v2_hist["2"],
        "v2_3_count": v2_hist["3"],
        "v2_5_count": v2_hist["5"],
        "v2_6_count": v2_hist["6"],
        "p1013_v2_4_bonus_curves": v2_4_bonus_curves,
        "p1013_v2_4_bonus_edges": v2_4_bonus_edges,
        "degree_0_count": degree_counts["0"],
        "degree_1_count": degree_counts["1"],
        "degree_3_count": degree_counts["3"],
        "kohel_flat_surface_deg0": kohel_role_counts["flat_surface_deg0"],
        "kohel_flat_surface_deg1": kohel_role_counts["flat_surface_deg1"],
        "kohel_crater_or_interior_deg3": kohel_role_counts["crater_or_interior_deg3"],
        "kohel_floor_deg1": kohel_role_counts["floor_deg1"],
        "velu_edges_checked": velu_edges_checked,
        "phi2_root_multiset_matches": phi2_root_multiset_matches,
        "walk_curves_tested": walk_curves_tested,
        "walk_total_steps": walk_total_steps,
        "walk_order_checks": walk_order_checks,
        "walk_dlog_checks": walk_dlog_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
