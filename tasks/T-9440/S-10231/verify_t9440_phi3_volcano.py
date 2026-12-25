#!/usr/bin/env python3
"""
T-9440 (D-07): Classical modular polynomial Phi_3(X, Y) 3-isogeny volcano
structure, Kohel degree verification, and prime-subgroup order/dlog invariance
across explicit Velu 3-isogeny walks over p in {1009, 2003, 4001, 8009}.

Pure-stdlib, deterministic (SEED=9440), exact F_p[Y] Cantor-Zassenhaus
root-multiset extraction, strictly unreduced scalar multiplication ([r]P=O),
flat timing-free ECDLP_RESULT_JSON on final stdout line.
"""

import json
import random
import sys
import time

SEED = 9440
PRIMES = [1009, 2003, 4001, 8009]

# Exact symmetric integer coefficients of classical modular polynomial Phi_3(X, Y)
# Verified from j(q) q-expansion and Phi_3(0, Y) = Y * (Y + 12288000)^3:
#   X^4 + Y^4 - X^3 Y^3 + 2232(X^3 Y^2 + X^2 Y^3) - 1069956(X^3 Y + X Y^3)
#   + 36864000(X^3 + Y^3) + 2587918086 X^2 Y^2 + 8900222976000(X^2 Y + X Y^2)
#   + 452984832000000(X^2 + Y^2) - 770845966336000000 X Y
#   + 1855425871872000000000(X + Y)
PHI3_C33 = -1
PHI3_C32 = 2232
PHI3_C31 = -1069956
PHI3_C30 = 36864000
PHI3_C22 = 2587918086
PHI3_C21 = 8900222976000
PHI3_C20 = 452984832000000
PHI3_C11 = -770845966336000000
PHI3_C10 = 1855425871872000000000


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def largest_prime_factor_coprime_to_3(n: int) -> int:
    while n % 3 == 0:
        n //= 3
    best = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            best = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        best = n
    return best


def v3_val(n: int) -> int:
    n = abs(n)
    assert n > 0
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def precompute_legendre_table(p: int):
    """Fast O(p) Legendre symbol table leg[x] in {-1, 0, 1} for x in 0..p-1."""
    leg = [-1] * p
    leg[0] = 0
    for x in range(1, (p + 1) // 2):
        leg[(x * x) % p] = 1
    return leg


def count_order_fast(a: int, b: int, p: int, leg_tab) -> int:
    total = 1
    for x in range(p):
        total += 1 + leg_tab[(x * x * x + a * x + b) % p]
    return total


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


# ---- Polynomial arithmetic over F_p[t] (lists [c0, c1, ..., cd], trimmed) ----

def poly_trim(f, p: int):
    res = [c % p for c in f]
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_eval(f, x: int, p: int) -> int:
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc


def poly_monic(f, p: int):
    f = poly_trim(f, p)
    if not f:
        return []
    inv = pow(f[-1], -1, p)
    return [(c * inv) % p for c in f]


def poly_sub(a, b, p: int):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_mul(a, b, p: int):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_divmod(a, b, p: int):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    assert b, "division by zero polynomial"
    if len(a) < len(b):
        return [], a
    inv_lc = pow(b[-1], -1, p)
    db = len(b) - 1
    rem = list(a)
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        coeff = (rem[i + db] * inv_lc) % p
        q[i] = coeff
        if coeff:
            for j in range(db + 1):
                rem[i + j] = (rem[i + j] - coeff * b[j]) % p
    return poly_trim(q, p), poly_trim(rem, p)


def poly_gcd(a, b, p: int):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    return poly_monic(a, p)


def poly_powmod(base, exp: int, mod_poly, p: int):
    res = [1]
    cur = poly_divmod(base, mod_poly, p)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_divmod(poly_mul(res, cur, p), mod_poly, p)[1]
        cur = poly_divmod(poly_mul(cur, cur, p), mod_poly, p)[1]
        e >>= 1
    return res


def poly_roots_with_mult(f, p: int, rng: random.Random):
    """
    Exact F_p root multiset of f(t) in F_p[t] via gcd(t^p - t, f(t)),
    Cantor-Zassenhaus splitting, and exact repeated division for multiplicities.
    """
    f = poly_monic(f, p)
    if len(f) <= 1:
        return []
    tp = poly_powmod([0, 1], p, f, p)
    g = poly_gcd(poly_sub(tp, [0, 1], p), f, p)

    distinct_roots = []
    stack = [g]
    while stack:
        h = poly_monic(stack.pop(), p)
        deg = len(h) - 1
        if deg <= 0:
            continue
        if deg == 1:
            distinct_roots.append((-h[0]) % p)
            continue
        while True:
            a = rng.randrange(0, p)
            pw = poly_powmod([a, 1], (p - 1) // 2, h, p)
            d = poly_gcd(poly_sub(pw, [1], p), h, p)
            if 0 < len(d) - 1 < deg:
                q, rem = poly_divmod(h, d, p)
                assert not rem
                stack.append(d)
                stack.append(q)
                break

    roots_mult = []
    rem_f = list(f)
    for r in sorted(distinct_roots):
        lin = [(-r) % p, 1]
        while True:
            q, rem = poly_divmod(rem_f, lin, p)
            if not rem:
                roots_mult.append(r)
                rem_f = q
            else:
                break
    return sorted(roots_mult)


# ---- Phi_3(X, Y), short-Weierstrass EC arithmetic, and explicit Velu 3-isogeny ----

def phi3_poly_in_y(j: int, p: int):
    """Return Phi_3(j, Y) mod p as [c0, c1, c2, c3, c4]."""
    j %= p
    j2 = (j * j) % p
    j3 = (j2 * j) % p
    j4 = (j2 * j2) % p
    c4 = 1
    c3 = (PHI3_C33 * j3 + PHI3_C32 * j2 + PHI3_C31 * j + PHI3_C30) % p
    c2 = (PHI3_C32 * j3 + PHI3_C22 * j2 + PHI3_C21 * j + PHI3_C20) % p
    c1 = (PHI3_C31 * j3 + PHI3_C21 * j2 + PHI3_C11 * j + PHI3_C10) % p
    c0 = (j4 + PHI3_C30 * j3 + PHI3_C20 * j2 + PHI3_C10 * j) % p
    return [c0, c1, c2, c3, c4]


def phi3_eval(x: int, y: int, p: int) -> int:
    return poly_eval(phi3_poly_in_y(x, p), y % p, p)


def j_invariant(a: int, b: int, p: int) -> int:
    d4 = (4 * pow(a, 3, p) + 27 * b * b) % p
    assert d4 != 0
    return (1728 * 4 * pow(a, 3, p) * pow(d4, -1, p)) % p


def psi3_poly(a: int, b: int, p: int):
    """3-division polynomial psi_3(x) = 3 x^4 + 6 a x^2 + 12 b x - a^2 mod p."""
    return [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]


def velu3_codomain(a: int, b: int, x0: int, p: int):
    """
    Explicit Velu 3-isogeny codomain E': y^2 = x^3 + a'*x + b' for F_p-rational
    order-3 kernel K = {O, (x0, +-y0)} with psi_3(x0) = 0 mod p.
    Returns (a', b', t_Q, u_Q).
    """
    t_Q = (6 * x0 * x0 + 2 * a) % p
    u_Q = (4 * (x0 * x0 * x0 + a * x0 + b)) % p
    w_Q = (u_Q + x0 * t_Q) % p
    a_p = (a - 5 * t_Q) % p
    b_p = (b - 7 * w_Q) % p
    return a_p, b_p, t_Q, u_Q


def velu3_eval(P, x0: int, t_Q: int, u_Q: int, p: int):
    """Evaluate explicit Velu 3-isogeny phi(x, y) for kernel abscissa x0."""
    if P is None:
        return None
    x, y = P
    dx = (x - x0) % p
    if dx == 0:
        return None
    inv_dx = pow(dx, -1, p)
    inv_dx2 = (inv_dx * inv_dx) % p
    inv_dx3 = (inv_dx2 * inv_dx) % p
    X = (x + t_Q * inv_dx + u_Q * inv_dx2) % p
    Y = (y * (1 - t_Q * inv_dx2 - 2 * u_Q * inv_dx3)) % p
    return (X, Y)


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Unreduced double-and-add scalar multiplication (never k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def find_subgroup_generator(a: int, b: int, p: int, N: int, r: int):
    """Find P in E(F_p) of exact prime order r (r | N, gcd(r,3)=1) via unreduced checks."""
    cof = N // r
    for x in range(1, p):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is None or y == 0:
            continue
        G = (x, y)
        P = ec_mul_unreduced(cof, G, a, p)
        if P is not None and ec_mul_unreduced(r, P, a, p) is None:
            assert ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p)
            return P
    raise RuntimeError("no subgroup generator found")


def kohel_allowed_degrees(delta_pi: int):
    """
    Exact Kohel (1996) allowed 3-isogeny volcano degree set (roots of Phi_3(j, Y)
    counted with multiplicity, for j not in {0, 1728}) from Frobenius discriminant
    delta_pi = t^2 - 4p < 0.
    """
    v = v3_val(delta_pi)
    if v == 0:
        return {2} if (delta_pi % 3 == 1) else {0}
    if v == 1:
        return {1}
    # v >= 2 => volcano height h = floor(v/2) >= 1: floor has deg 1, above-floor has deg 4
    return {1, 4}


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 0. Verify exact Phi_3(0, Y) = Y * (Y + 12288000)^3 identity mod each prime
    for p in PRIMES:
        p0 = phi3_poly_in_y(0, p)
        c = 12288000 % p
        exp_p0 = [0, pow(c, 3, p), (3 * c * c) % p, (3 * c) % p, 1]
        if p0 != exp_p0:
            violations += 1

    # Exact algebraically-realizable strata quotas per prime (16 curves/prime -> 64 total):
    #   p = 1 (mod 3): t^2 - 4p = t^2 - 1 (mod 3) in {0, 2} => v0_inert, v1, v2, v3plus (never v0_split)
    #   p = 2 (mod 3): t^2 - 4p = t^2 + 1 (mod 3) in {1, 2} => v0_inert, v0_split (never v3 >= 1)
    stratum_counts = {"v0_inert": 0, "v0_split": 0, "v1": 0, "v2": 0, "v3plus": 0}
    mod3_law_checks = 0

    curves_certified = 0
    kohel_degree_matches = 0
    velu_multiset_exact_matches = 0
    velu_isogenies_verified = 0
    velu_phi3_zero_verified = 0
    velu_order_invariance_verified = 0

    walk_candidates = {p: [] for p in PRIMES}
    walk_seen_j = {p: set() for p in PRIMES}
    degree_hist = {0: 0, 1: 0, 2: 0, 4: 0}

    print("=== T-9440: Classical Phi_3(X, Y) 3-Isogeny Volcano Census & Velu Walks ===")
    for p in PRIMES:
        assert is_prime(p)
        leg_tab = precompute_legendre_table(p)
        if p % 3 == 1:
            need = {"v0_inert": 4, "v1": 4, "v2": 4, "v3plus": 4}
        else:
            need = {"v0_inert": 8, "v0_split": 8}
        seen_j = set()
        certified_this_p = 0

        for _ in range(4000):
            if all(v == 0 for v in need.values()) and len(walk_candidates[p]) >= 4:
                break
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                continue
            jv = j_invariant(a, b, p)
            if jv == 0 or jv == (1728 % p):
                continue

            N = count_order_fast(a, b, p, leg_tab)
            t = p + 1 - N
            if t % p == 0:
                continue  # skip supersingular
            delta_pi = t * t - 4 * p
            assert delta_pi < 0
            v = v3_val(delta_pi)

            # Verify mod-3 Frobenius discriminant law on every tested ordinary curve
            if p % 3 == 1:
                if v == 0 and (delta_pi % 3 == 1):
                    violations += 1
            else:
                if v >= 1:
                    violations += 1
            mod3_law_checks += 1

            if v == 0:
                bucket = "v0_split" if (delta_pi % 3 == 1) else "v0_inert"
            elif v == 1:
                bucket = "v1"
            elif v == 2:
                bucket = "v2"
            else:
                bucket = "v3plus"

            # Census registration (distinct j not in {0, 1728})
            deg_phi3 = None
            if jv not in seen_j and need.get(bucket, 0) > 0:
                seen_j.add(jv)
                need[bucket] -= 1
                stratum_counts[bucket] += 1
                curves_certified += 1
                certified_this_p += 1

                phi3_roots = poly_roots_with_mult(phi3_poly_in_y(jv, p), p, rng)
                deg_phi3 = len(phi3_roots)

                allowed = kohel_allowed_degrees(delta_pi)
                if deg_phi3 in allowed:
                    kohel_degree_matches += 1
                    degree_hist[deg_phi3] = degree_hist.get(deg_phi3, 0) + 1
                else:
                    violations += 1

                psi3_roots = poly_roots_with_mult(psi3_poly(a, b, p), p, rng)
                velu_js = []
                for x0 in psi3_roots:
                    a_p, b_p, t_Q, u_Q = velu3_codomain(a, b, x0, p)
                    if (4 * pow(a_p, 3, p) + 27 * b_p * b_p) % p == 0:
                        violations += 1
                        continue
                    j_p = j_invariant(a_p, b_p, p)
                    velu_js.append(j_p)
                    velu_isogenies_verified += 1

                    if phi3_eval(jv, j_p, p) == 0:
                        velu_phi3_zero_verified += 1
                    else:
                        violations += 1

                    N_p = count_order_fast(a_p, b_p, p, leg_tab)
                    if N_p == N:
                        velu_order_invariance_verified += 1
                    else:
                        violations += 1

                velu_js.sort()
                if velu_js == phi3_roots:
                    velu_multiset_exact_matches += 1
                else:
                    violations += 1

            # Walk candidate collection: 4 distinct j-invariants per prime with deg >= 2 and prime r >= 29 coprime to 3
            if len(walk_candidates[p]) < 4 and jv not in walk_seen_j[p]:
                if (p % 3 == 2 and bucket == "v0_split") or (p % 3 == 1 and v >= 2):
                    r = largest_prime_factor_coprime_to_3(N)
                    if r >= 29 and is_prime(r):
                        if deg_phi3 is None:
                            deg_phi3 = len(poly_roots_with_mult(phi3_poly_in_y(jv, p), p, rng))
                        if deg_phi3 >= 2:
                            walk_seen_j[p].add(jv)
                            walk_candidates[p].append((a, b, N, r, jv, v, deg_phi3))

        if any(v > 0 for v in need.values()) or len(walk_candidates[p]) < 4:
            violations += 1
        print(f"  p={p:4d} (mod 3 = {p % 3}): certified={certified_this_p}, walks_ready={len(walk_candidates[p])}, remaining={need}")

    # ---- Special j = 0 (Aut(E) = mu_6) sextic-twist verification on p = 1009 ----
    # E_16: y^2 = x^3 + 16 has t = -43, delta = -3^7 (v3 = 7, crater): 4 F_p-rational 3-isogenies matching Phi_3(0, Y)
    # E_1:  y^2 = x^3 + 1  has t = +62, delta = -192 (v3 = 1): 1 F_p-rational 3-isogeny (x0=0), while Phi_3(0, Y) still has 4 roots
    p_sp = 1009
    leg_1009 = precompute_legendre_table(p_sp)
    N_16 = count_order_fast(0, 16, p_sp, leg_1009)
    t_16 = p_sp + 1 - N_16
    v3_16 = v3_val(t_16 * t_16 - 4 * p_sp)
    phi3_0_roots = poly_roots_with_mult(phi3_poly_in_y(0, p_sp), p_sp, rng)
    psi3_16_roots = poly_roots_with_mult(psi3_poly(0, 16, p_sp), p_sp, rng)
    velu_16_js = []
    for x0 in psi3_16_roots:
        ap, bp, _, _ = velu3_codomain(0, 16, x0, p_sp)
        jp = j_invariant(ap, bp, p_sp)
        velu_16_js.append(jp)
        if phi3_eval(0, jp, p_sp) != 0 or count_order_fast(ap, bp, p_sp, leg_1009) != N_16:
            violations += 1
    velu_16_js.sort()
    j0_crater_verified = (v3_16 == 7 and velu_16_js == phi3_0_roots and len(velu_16_js) == 4)
    if not j0_crater_verified:
        violations += 1

    N_1 = count_order_fast(0, 1, p_sp, leg_1009)
    t_1 = p_sp + 1 - N_1
    v3_1 = v3_val(t_1 * t_1 - 4 * p_sp)
    psi3_1_roots = poly_roots_with_mult(psi3_poly(0, 1, p_sp), p_sp, rng)
    j0_twist_exception_verified = (v3_1 == 1 and len(psi3_1_roots) == 1 and len(phi3_0_roots) == 4)
    if not j0_twist_exception_verified:
        violations += 1
    print(f"  j=0 special checks (p=1009): E_16 (v3={v3_16}, N={N_16}, deg={len(velu_16_js)}==4) ok={j0_crater_verified}; "
          f"E_1 (v3={v3_1}, N={N_1}, psi3_roots={len(psi3_1_roots)} vs phi3_roots={len(phi3_0_roots)}) ok={j0_twist_exception_verified}")

    # ---- Part 2: 16 explicit 4-step Velu 3-isogeny walks (64 steps, 320 dlog checks) ----
    walks_completed = 0
    walk_steps_verified = 0
    walk_order_preserved = 0
    walk_subgroup_order_verified = 0
    walk_dlog_checks_passed = 0
    walk_dlog_checks_total = 0
    walk_nonbacktrack_steps = 0

    for p in PRIMES:
        leg_tab = precompute_legendre_table(p)
        for (a0, b0, N0, r, j0, v0, deg0) in walk_candidates[p]:
            P0 = find_subgroup_generator(a0, b0, p, N0, r)
            scalars = [rng.randrange(2, r - 1) for _ in range(5)]
            Q_list = [ec_mul_unreduced(n, P0, a0, p) for n in scalars]

            cur_a, cur_b, cur_j = a0, b0, j0
            prev_j = None
            cur_P = P0
            cur_Qs = list(Q_list)
            steps_done = 0

            for _step in range(4):
                psi3_roots = poly_roots_with_mult(psi3_poly(cur_a, cur_b, p), p, rng)
                # Prefer a non-backtracking Velu 3-isogeny landing on a node with deg >= 2
                options = []
                for x0 in psi3_roots:
                    a_p, b_p, t_Q, u_Q = velu3_codomain(cur_a, cur_b, x0, p)
                    j_p = j_invariant(a_p, b_p, p)
                    deg_next = len(poly_roots_with_mult(phi3_poly_in_y(j_p, p), p, rng))
                    is_nonback = (j_p != prev_j)
                    options.append((1 if is_nonback else 0, 1 if deg_next >= 2 else 0, x0, a_p, b_p, t_Q, u_Q, j_p))
                if not options:
                    violations += 1
                    break
                # Deterministic preference: non-backtracking first, then deg_next >= 2, then smallest x0
                options.sort(key=lambda item: (-item[0], -item[1], item[2]))
                is_nb, _, x0, a_p, b_p, t_Q, u_Q, j_p = options[0]
                if is_nb:
                    walk_nonbacktrack_steps += 1

                if phi3_eval(cur_j, j_p, p) != 0:
                    violations += 1
                if count_order_fast(a_p, b_p, p, leg_tab) == N0:
                    walk_order_preserved += 1
                else:
                    violations += 1

                next_P = velu3_eval(cur_P, x0, t_Q, u_Q, p)
                if next_P is None or not ec_on_curve(next_P, a_p, b_p, p):
                    violations += 1
                    break
                if ec_mul_unreduced(r, next_P, a_p, p) is None and ec_mul_unreduced(r - 1, next_P, a_p, p) == ec_neg(next_P, p):
                    walk_subgroup_order_verified += 1
                else:
                    violations += 1

                next_Qs = []
                for n, cur_Q in zip(scalars, cur_Qs):
                    walk_dlog_checks_total += 1
                    nQ = velu3_eval(cur_Q, x0, t_Q, u_Q, p)
                    if nQ is not None and ec_on_curve(nQ, a_p, b_p, p) and nQ == ec_mul_unreduced(n, next_P, a_p, p):
                        walk_dlog_checks_passed += 1
                    else:
                        violations += 1
                    next_Qs.append(nQ)

                prev_j = cur_j
                cur_a, cur_b, cur_j = a_p, b_p, j_p
                cur_P = next_P
                cur_Qs = next_Qs
                steps_done += 1
                walk_steps_verified += 1

            if steps_done == 4:
                walks_completed += 1

    print(f"\nCertified ordinary curves (j != 0, 1728): {curves_certified} (strata={stratum_counts}, mod3_law_checks={mod3_law_checks})")
    print(f"Kohel degree matches: {kohel_degree_matches}/{curves_certified}, exact Phi_3==Velu multiset matches: {velu_multiset_exact_matches}/{curves_certified}")
    print(f"Degree histogram: {degree_hist}")
    print(f"Census Velu 3-isogenies: {velu_isogenies_verified} (Phi_3=0: {velu_phi3_zero_verified}, #E'=#E: {velu_order_invariance_verified})")
    print(f"4-step walks: {walks_completed}/16 ({walk_steps_verified} steps, nonbacktrack={walk_nonbacktrack_steps}), "
          f"#E'=#E: {walk_order_preserved}/{walk_steps_verified}, "
          f"unreduced [r]Phi(P)=O: {walk_subgroup_order_verified}/{walk_steps_verified}, "
          f"dlog transfers Phi([n]P)=[n]Phi(P): {walk_dlog_checks_passed}/{walk_dlog_checks_total}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9440",
        "seed": SEED,
        "primes_tested": len(PRIMES),
        "curves_certified": curves_certified,
        "mod3_law_checks": mod3_law_checks,
        "stratum_v0_inert": stratum_counts["v0_inert"],
        "stratum_v0_split": stratum_counts["v0_split"],
        "stratum_v1": stratum_counts["v1"],
        "stratum_v2": stratum_counts["v2"],
        "stratum_v3plus": stratum_counts["v3plus"],
        "deg0_curves": degree_hist.get(0, 0),
        "deg1_curves": degree_hist.get(1, 0),
        "deg2_curves": degree_hist.get(2, 0),
        "deg4_curves": degree_hist.get(4, 0),
        "kohel_degree_matches": kohel_degree_matches,
        "velu_multiset_exact_matches": velu_multiset_exact_matches,
        "velu_isogenies_verified": velu_isogenies_verified,
        "velu_phi3_zero_verified": velu_phi3_zero_verified,
        "velu_order_invariance_verified": velu_order_invariance_verified,
        "j0_crater_verified": j0_crater_verified,
        "j0_twist_exception_verified": j0_twist_exception_verified,
        "walks_completed": walks_completed,
        "walk_steps_verified": walk_steps_verified,
        "walk_nonbacktrack_steps": walk_nonbacktrack_steps,
        "walk_order_preserved": walk_order_preserved,
        "walk_subgroup_order_verified": walk_subgroup_order_verified,
        "walk_dlog_checks_total": walk_dlog_checks_total,
        "walk_dlog_checks_passed": walk_dlog_checks_passed,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
