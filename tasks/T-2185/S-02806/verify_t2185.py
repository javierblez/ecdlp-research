#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2185.

Independently rechecks from shipped t2185_rows.json:
  1. Complete fresh enumeration of all prime-A cells (prime A <= 100000,
     prime p <= 2000, p not dividing A, ord_A(p) = d in {2,3,4,5,6}) via
     deterministic Miller-Rabin and Pollard-rho factorization of Phi_d(p),
     plus the two stated d=3 cells with 2000 < p <= 2897: (77023,2897)
     and (91801,2287).
  2. Rabin irreducibility certification of every shipped F_{p^d} modulus.
  3. Exhaustive fresh F_{p^d} scan of all 2,709 cells (primitive A-th root
     certification, c3/univ/extra counts, and mod-p^2 Hensel lift on every
     exception cell), confirming zero over-lift in d in {2,4,5,6} and
     exactly the 8 stated d=3 over-lift cells for p<=2000 (10 total with
     the 2 stated p>2000 cells).
  4. Deep branch/subgroup/invariance verification across all 60 over-lift
     pairs in all 10 cells (mod-p^4 Hensel lift, |T|=n=3m, T Frobenius-
     closed, T_deep=D=<p> of size 3, hist {2:3, 1:3(m-1)}, v_p=n+3,
     gcd=n, ratio (m+1)/m, single S_3 orbit, 0 failures), plus direct
     F_p[X] polynomial gcd degree verification for all A<=1500 pairs.
  5. Exact integer CRT resultants (product bound > 3^(A-1)) across all 6
     pairs for every cell with A<=1500, cross-checked against direct
     non-splitting Euclidean polynomial resultant mod (2^61 - 1); and
     modular resultant equality across all 6 pairs over 3 independent
     61-bit primes q = 1 (mod A) for every cell with 1500 < A <= 12000
     (and all 3 larger cells A > 12000), plus direct non-splitting
     Euclidean cross-check on (3169, 97).

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import time
from pathlib import Path

P_MAX = 2000
A_MAX = 100000
DEGREES = (2, 3, 4, 5, 6)
STATED_TEN_D3 = [
    (307, 17), (409, 53), (1093, 151), (3169, 97), (5419, 127),
    (10303, 101), (11317, 487), (32611, 1741), (77023, 2897), (91801, 2287),
]
EXTRA_STATED_D3 = [(77023, 2897), (91801, 2287)]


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


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 50):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    f = 5
    while f * f <= n:
        if n % f == 0:
            return f
        f += 2
    return n


def factorize_certified(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        while n % p == 0:
            fac[p] = fac.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime_mr(m):
            fac[m] = fac.get(m, 0) + 1
        else:
            d = pollard_rho(m)
            stack.append(d)
            stack.append(m // d)
    return fac


def phi_d(p: int, d: int) -> int:
    if d == 2:
        return p + 1
    if d == 3:
        return p * p + p + 1
    if d == 4:
        return p * p + 1
    if d == 5:
        return p**4 + p**3 + p**2 + p + 1
    if d == 6:
        return p * p - p + 1
    raise ValueError(d)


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
    for q in factorize_certified(d):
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


def build_mul_matrix(g: tuple[int, ...], h: list[int], mod: int, d: int) -> list[list[int]]:
    cols = []
    for j in range(d):
        ej = tuple(1 if k == j else 0 for k in range(d))
        cols.append(r_mul(g, ej, h, mod, d))
    return [[cols[j][i] for j in range(d)] for i in range(d)]


def scan_cell_with_g(A: int, p: int, d: int, h: list[int], g: tuple[int, ...]) -> tuple[int, int, int, list[tuple[int, int]]]:
    one = (1,) + (0,) * (d - 1)
    assert g != one
    M = build_mul_matrix(g, h, p, d)
    elem_to_k: dict[tuple[int, ...], int] = {}
    if d == 2:
        m00, m01 = M[0]
        m10, m11 = M[1]
        x0, x1 = g
        for k in range(1, A):
            elem_to_k[(x0, x1)] = k
            x0, x1 = (m00 * x0 + m01 * x1) % p, (m10 * x0 + m11 * x1) % p
        assert (x0, x1) == (1, 0)
    elif d == 3:
        m00, m01, m02 = M[0]
        m10, m11, m12 = M[1]
        m20, m21, m22 = M[2]
        x0, x1, x2 = g
        for k in range(1, A):
            elem_to_k[(x0, x1, x2)] = k
            x0, x1, x2 = (
                (m00 * x0 + m01 * x1 + m02 * x2) % p,
                (m10 * x0 + m11 * x1 + m12 * x2) % p,
                (m20 * x0 + m21 * x1 + m22 * x2) % p,
            )
        assert (x0, x1, x2) == (1, 0, 0)
    elif d == 4:
        m00, m01, m02, m03 = M[0]
        m10, m11, m12, m13 = M[1]
        m20, m21, m22, m23 = M[2]
        m30, m31, m32, m33 = M[3]
        x0, x1, x2, x3 = g
        for k in range(1, A):
            elem_to_k[(x0, x1, x2, x3)] = k
            x0, x1, x2, x3 = (
                (m00 * x0 + m01 * x1 + m02 * x2 + m03 * x3) % p,
                (m10 * x0 + m11 * x1 + m12 * x2 + m13 * x3) % p,
                (m20 * x0 + m21 * x1 + m22 * x2 + m23 * x3) % p,
                (m30 * x0 + m31 * x1 + m32 * x2 + m33 * x3) % p,
            )
        assert (x0, x1, x2, x3) == (1, 0, 0, 0)
    elif d == 5:
        m0, m1, m2, m3, m4 = M
        x0, x1, x2, x3, x4 = g
        for k in range(1, A):
            elem_to_k[(x0, x1, x2, x3, x4)] = k
            x0, x1, x2, x3, x4 = (
                (m0[0]*x0 + m0[1]*x1 + m0[2]*x2 + m0[3]*x3 + m0[4]*x4) % p,
                (m1[0]*x0 + m1[1]*x1 + m1[2]*x2 + m1[3]*x3 + m1[4]*x4) % p,
                (m2[0]*x0 + m2[1]*x1 + m2[2]*x2 + m2[3]*x3 + m2[4]*x4) % p,
                (m3[0]*x0 + m3[1]*x1 + m3[2]*x2 + m3[3]*x3 + m3[4]*x4) % p,
                (m4[0]*x0 + m4[1]*x1 + m4[2]*x2 + m4[3]*x3 + m4[4]*x4) % p,
            )
        assert (x0, x1, x2, x3, x4) == (1, 0, 0, 0, 0)
    elif d == 6:
        m0, m1, m2, m3, m4, m5 = M
        x0, x1, x2, x3, x4, x5 = g
        for k in range(1, A):
            elem_to_k[(x0, x1, x2, x3, x4, x5)] = k
            x0, x1, x2, x3, x4, x5 = (
                (m0[0]*x0 + m0[1]*x1 + m0[2]*x2 + m0[3]*x3 + m0[4]*x4 + m0[5]*x5) % p,
                (m1[0]*x0 + m1[1]*x1 + m1[2]*x2 + m1[3]*x3 + m1[4]*x4 + m1[5]*x5) % p,
                (m2[0]*x0 + m2[1]*x1 + m2[2]*x2 + m2[3]*x3 + m2[4]*x4 + m2[5]*x5) % p,
                (m3[0]*x0 + m3[1]*x1 + m3[2]*x2 + m3[3]*x3 + m3[4]*x4 + m3[5]*x5) % p,
                (m4[0]*x0 + m4[1]*x1 + m4[2]*x2 + m4[3]*x3 + m4[4]*x4 + m4[5]*x5) % p,
                (m5[0]*x0 + m5[1]*x1 + m5[2]*x2 + m5[3]*x3 + m5[4]*x4 + m5[5]*x5) % p,
            )
        assert (x0, x1, x2, x3, x4, x5) == (1, 0, 0, 0, 0, 0)
    assert len(elem_to_k) == A - 1

    univ = 0
    extra_pairs = []
    for elem, b in elem_to_k.items():
        tgt = ((-1 - elem[0]) % p,) + tuple((-c) % p for c in elem[1:])
        s = elem_to_k.get(tgt)
        if s is not None:
            a = (s - b) % A
            if a != 0:
                if A == 3 and ((a == 1 and b == 1) or (a == 2 and b == 2)):
                    univ += 1
                else:
                    extra_pairs.append((a, b))

    over_pairs = []
    if extra_pairs:
        g2 = hensel_lift_root(g, A, p, h, d, 2)
        p2 = p * p
        for a, b in extra_pairs:
            s = (a + b) % A
            gb = r_pow(g2, b, h, p2, d)
            gs = r_pow(g2, s, h, p2, d)
            if (1 + gb[0] + gs[0]) % p2 == 0 and all((gb[i] + gs[i]) % p2 == 0 for i in range(1, d)):
                over_pairs.append((a, b))
    over_pairs.sort()
    return univ + len(extra_pairs), univ, len(extra_pairs), over_pairs


def find_splitting_primes(A: int, count: int, start_bits: int = 61) -> list[tuple[int, int]]:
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
                if w != 1:
                    assert pow(w, A, q) == 1
                    out.append((q, w))
                    break
                g += 1
        q += step
    return out


def res_mod_splitting(A: int, a: int, b: int, q: int, w: int) -> int:
    s = (a + b) % A
    wb = pow(w, b, q)
    ws = pow(w, s, q)
    cb = wb
    cs = ws
    acc = 1
    for _ in range(A - 1):
        acc = (acc * (1 + cb + cs)) % q
        cb = (cb * wb) % q
        cs = (cs * ws) % q
    return acc


def exact_res_crt(A: int, a: int, b: int) -> tuple[int, int]:
    bits_needed = math.ceil((A - 1) * math.log2(3)) + 2
    n_primes = (bits_needed + 59) // 60 + 1
    primes = find_splitting_primes(A, n_primes, 61)
    M = 1
    R = 0
    for q, w in primes:
        rq = res_mod_splitting(A, a, b, q, w)
        t = ((rq - R) % q) * pow(M, -1, q) % q
        R += M * t
        M *= q
    assert M > 3 ** (A - 1)
    return R, len(primes)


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


def s3_orbit(a: int, b: int, A: int) -> list[tuple[int, int]]:
    return sorted({
        (a % A, b % A),
        ((-a) % A, (a + b) % A),
        ((a + b) % A, (-b) % A),
        ((-(a + b)) % A, a % A),
        (b % A, (-(a + b)) % A),
        ((-b) % A, (-a) % A),
    })


def main():
    t0 = time.time()
    data_path = Path(__file__).with_name("t2185_rows.json")
    data = json.loads(data_path.read_text())

    # 1. Independently re-enumerate all prime-A cells for p <= 2000, A <= 100000, d in {2,3,4,5,6}
    primes_p = [n for n in range(2, P_MAX + 1) if is_prime_mr(n)]
    expected_keys = []
    for p in primes_p:
        for d in DEGREES:
            fac = factorize_certified(phi_d(p, d))
            for A in fac:
                if A <= A_MAX and p % A != 0:
                    if pow(p, d, A) == 1 and all(pow(p, d // q, A) != 1 for q in factorize_certified(d)):
                        expected_keys.append((d, A, p))
    expected_keys.sort()

    main_rows = data["main_rows"]
    extra_rows = data["extra_stated_d3_rows"]
    shipped_keys = [(r[2], r[0], r[1]) for r in main_rows]
    assert shipped_keys == expected_keys, "Cell enumeration mismatch!"
    assert [(r[0], r[1]) for r in extra_rows] == sorted(EXTRA_STATED_D3)

    # 2. Rabin-certify every shipped modulus
    moduli = data["moduli"]
    rabin_ok = 0
    for key, h in moduli.items():
        p_s, d_s = key.split(",")
        p, d = int(p_s), int(d_s)
        assert is_irred_rabin(h, p, d), f"Rabin failed for {key}"
        rabin_ok += 1

    # 3. Exhaustive fresh F_{p^d} scan of ALL 2,709 cells
    counts_all = {d: {"cells": 0, "univ": 0, "extra": 0, "exc_cells": 0, "over_cells": 0, "over_pairs": 0} for d in DEGREES}
    counts_p5 = {d: {"cells": 0, "univ": 0, "extra": 0, "exc_cells": 0, "over_cells": 0, "over_pairs": 0} for d in DEGREES}
    found_over_main: dict[tuple[int, int], list[tuple[int, int]]] = {}
    found_over_extra: dict[tuple[int, int], list[tuple[int, int]]] = {}

    for row in main_rows:
        A, p, d, g_list, c3_s, univ_s, extra_s, over_s = row
        h = moduli[f"{p},{d}"]
        c3, univ, extra, opairs = scan_cell_with_g(A, p, d, h, tuple(g_list))
        assert (c3, univ, extra, len(opairs)) == (c3_s, univ_s, extra_s, over_s), f"Row mismatch at {(A, p, d)}"
        st = counts_all[d]
        st["cells"] += 1
        st["univ"] += univ
        st["extra"] += extra
        if extra > 0:
            st["exc_cells"] += 1
        if opairs:
            st["over_cells"] += 1
            st["over_pairs"] += len(opairs)
            found_over_main[(A, p)] = opairs
        if p >= 5:
            st5 = counts_p5[d]
            st5["cells"] += 1
            st5["univ"] += univ
            st5["extra"] += extra
            if extra > 0:
                st5["exc_cells"] += 1
            if opairs:
                st5["over_cells"] += 1
                st5["over_pairs"] += len(opairs)

    for row in extra_rows:
        A, p, d, g_list, c3_s, univ_s, extra_s, over_s = row
        h = moduli[f"{p},{d}"]
        c3, univ, extra, opairs = scan_cell_with_g(A, p, d, h, tuple(g_list))
        assert (c3, univ, extra, len(opairs)) == (c3_s, univ_s, extra_s, over_s)
        found_over_extra[(A, p)] = opairs

    all_found_over = {**found_over_main, **found_over_extra}
    assert sorted(found_over_main.keys()) == sorted([(A, p) for A, p in STATED_TEN_D3 if p <= 2000])
    assert sorted(all_found_over.keys()) == sorted(STATED_TEN_D3)

    # 4 & 5. Deep verification of all 10 over-lift cells + exact CRT (A<=1500) + 3-prime 61-bit mod (A>1500)
    row_by_ap = {(r[0], r[1]): r for r in main_rows + extra_rows if r[2] == 3}
    over_details = data["over_details"]
    assert len(over_details) == 10

    branch_failures = 0
    subgroup_failures = 0
    invariance_failures = 0
    exact_crt_cells = 0
    exact_euclid_checks = 0
    mod_prime_cells_le12k = 0
    mod_prime_cells_gt12k = 0
    fp_gcd_pairs_checked = 0
    q_nonsplit = (1 << 61) - 1
    assert is_prime_mr(q_nonsplit)

    m_spectrum = []
    for det in over_details:
        A, p = det["A"], det["p"]
        assert is_prime_mr(A) and is_prime_mr(p) and A % 3 == 1 and (p * p + p + 1) % A == 0
        h = moduli[f"{p},3"]
        g = tuple(row_by_ap[(A, p)][3])
        opairs = all_found_over[(A, p)]
        assert opairs == [tuple(x) for x in det["over_pairs"]]
        if len(opairs) != 6 or opairs != s3_orbit(opairs[0][0], opairs[0][1], A):
            subgroup_failures += 1

        # Hensel lift mod p^4 and check all 6 pairs
        g4 = hensel_lift_root(g, A, p, h, 3, 4)
        p4 = p ** 4
        p3 = p ** 3
        p2 = p * p
        M4 = build_mul_matrix(g4, h, p4, 3)
        m00, m01, m02 = M4[0]
        m10, m11, m12 = M4[1]
        m20, m21, m22 = M4[2]
        pows4 = [(1, 0, 0)]
        x0, x1, x2 = g4
        for _ in range(1, A):
            pows4.append((x0, x1, x2))
            x0, x1, x2 = (
                (m00 * x0 + m01 * x1 + m02 * x2) % p4,
                (m10 * x0 + m11 * x1 + m12 * x2) % p4,
                (m20 * x0 + m21 * x1 + m22 * x2) % p4,
            )
        assert (x0, x1, x2) == (1, 0, 0)

        p_sub = sorted({1, p % A, (p * p) % A})
        assert len(p_sub) == 3

        pair_sigs = set()
        for a, b in opairs:
            s = (a + b) % A
            T = []
            D = []
            hist: dict[str, int] = {}
            vsum = 0
            for k in range(1, A):
                kb = (k * b) % A
                ks = (k * s) % A
                pb = pows4[kb]
                ps = pows4[ks]
                c0 = (1 + pb[0] + ps[0]) % p4
                if c0 % p != 0:
                    continue
                c1 = (pb[1] + ps[1]) % p4
                if c1 % p != 0:
                    continue
                c2 = (pb[2] + ps[2]) % p4
                if c2 % p != 0:
                    continue
                if c0 % p2 == 0 and c1 % p2 == 0 and c2 % p2 == 0:
                    if c0 % p3 == 0 and c1 % p3 == 0 and c2 % p3 == 0:
                        val = 4 if (c0 == 0 and c1 == 0 and c2 == 0) else 3
                    else:
                        val = 2
                    D.append(k)
                else:
                    val = 1
                T.append(k)
                hist[str(val)] = hist.get(str(val), 0) + 1
                vsum += val
            T_set = set(T)
            if not all((k * p) % A in T_set for k in T):
                subgroup_failures += 1
            if D != p_sub:
                subgroup_failures += 1
            n = len(T)
            m = n // 3
            expected_hist = {"1": 3 * (m - 1), "2": 3}
            if n % 3 != 0 or hist != expected_hist or vsum != n + 3:
                branch_failures += 1
            pair_sigs.add((n, tuple(D), tuple(sorted(hist.items())), vsum))

        assert len(pair_sigs) == 1
        n_v, D_v, _, v_v = next(iter(pair_sigs))
        m_v = n_v // 3
        assert m_v == det["m"] and n_v == det["n"] and list(D_v) == det["D"] and v_v == det["v_p"]
        m_spectrum.append(m_v)

        if A <= 1500:
            # Direct F_p[X] gcd degree across all 6 pairs
            phi_p = [1] * A
            for a, b in opairs:
                s = (a + b) % A
                fab = [0] * (max(b, s) + 1)
                fab[0] = 1
                fab[b] = 1
                fab[s] = 1
                gpoly = fp_poly_gcd(phi_p, fab, p)
                assert len(gpoly) - 1 == n_v
                fp_gcd_pairs_checked += 1

            # Exact CRT resultant across all 6 pairs
            Rs = []
            for a, b in opairs:
                R, n_crt = exact_res_crt(A, a, b)
                assert n_crt == det["crt_primes_count"]
                Rs.append(R)
            if len(set(Rs)) != 1:
                invariance_failures += 1
            R0 = Rs[0]
            assert str(R0) == det["exact_resultant"]
            cof = R0
            vp = 0
            while cof % p == 0:
                cof //= p
                vp += 1
            assert vp == v_v and str(cof) == det["exact_cofactor"]
            # Cross-check stated exact cofactors explicitly
            if A == 307:
                assert cof == 474911 ** 3
            elif A == 409:
                assert cof == 19958936719974167062948561055569
            elif A == 1093:
                assert len(str(cof)) == 114
            # Non-splitting Euclidean polynomial resultant cross-check mod 2^61 - 1
            a0, b0 = opairs[0]
            s0 = (a0 + b0) % A
            fab0 = [0] * (max(b0, s0) + 1)
            fab0[0] = 1
            fab0[b0] = 1
            fab0[s0] = 1
            assert (q_nonsplit - 1) % A != 0
            assert R0 % q_nonsplit == poly_res_euclid_mod([1] * A, fab0, q_nonsplit)
            exact_euclid_checks += 1
            exact_crt_cells += 1
        else:
            # 3 independent 61-bit splitting primes q = 1 (mod A), checked across ALL 6 pairs
            mrecs = det["mod_resultants"]
            assert len(mrecs) == 3
            seen_q = set()
            for mr in mrecs:
                q, w, expected_r = mr["q"], mr["w"], mr["res"]
                assert q not in seen_q and q.bit_length() == 61 and is_prime_mr(q)
                assert (q - 1) % A == 0 and w != 1 and pow(w, A, q) == 1
                seen_q.add(q)
                vals = [res_mod_splitting(A, a, b, q, w) for a, b in opairs]
                if len(set(vals)) != 1 or vals[0] != expected_r or vals[0] == 0:
                    invariance_failures += 1
            if A <= 12000:
                mod_prime_cells_le12k += 1
            else:
                mod_prime_cells_gt12k += 1
            # Extra independent non-splitting Euclidean cross-check on (3169, 97) across first 2 pairs
            if A == 3169:
                vals_ns = []
                for a, b in opairs[:2]:
                    s = (a + b) % A
                    fab = [0] * (max(b, s) + 1)
                    fab[0] = 1
                    fab[b] = 1
                    fab[s] = 1
                    vals_ns.append(poly_res_euclid_mod([1] * A, fab, q_nonsplit))
                assert len(set(vals_ns)) == 1 and vals_ns[0] != 0
                exact_euclid_checks += 1

    # Also independently verify stated p in [5, 5000], A <= 100000 background counts for d=3, 4
    d3_5k = 0
    d4_5k = 0
    for p in range(5, 5001):
        if not is_prime_mr(p):
            continue
        for A in factorize_certified(p * p + p + 1):
            if A <= 100000 and A != 3:
                d3_5k += 1
        for A in factorize_certified(p * p + 1):
            if A <= 100000 and A != 2:
                d4_5k += 1
    assert d3_5k == 1195 and d4_5k == 1338

    assert branch_failures == 0 and subgroup_failures == 0 and invariance_failures == 0

    out = {
        "task": "T-2185",
        "verdict": "supports",
        "total_main_cells_all_p": len(main_rows),
        "total_main_cells_p_ge_5": sum(v["cells"] for v in counts_p5.values()),
        "extra_stated_d3_cells": len(extra_rows),
        "rabin_moduli_certified": rabin_ok,
        "d2_cells_p5": counts_p5[2]["cells"],
        "d2_extra_p5": counts_p5[2]["extra"],
        "d2_over_cells": counts_all[2]["over_cells"],
        "d3_cells_p5": counts_p5[3]["cells"],
        "d3_extra_p5": counts_p5[3]["extra"],
        "d3_exc_cells_p5": counts_p5[3]["exc_cells"],
        "d3_over_cells_p2000": counts_all[3]["over_cells"],
        "d4_cells_p5": counts_p5[4]["cells"],
        "d4_extra_p5": counts_p5[4]["extra"],
        "d4_over_cells": counts_all[4]["over_cells"],
        "d5_cells_p5": counts_p5[5]["cells"],
        "d5_extra_p5": counts_p5[5]["extra"],
        "d5_exc_cells_p5": counts_p5[5]["exc_cells"],
        "d5_over_cells": counts_all[5]["over_cells"],
        "d6_cells_p5": counts_p5[6]["cells"],
        "d6_extra_p5": counts_p5[6]["extra"],
        "d6_over_cells": counts_all[6]["over_cells"],
        "d3_p5000_a100k_cells": d3_5k,
        "d4_p5000_a100k_cells": d4_5k,
        "total_over_lift_cells_verified": len(over_details),
        "total_over_lift_pairs_verified": sum(len(d["over_pairs"]) for d in over_details),
        "m_spectrum_sorted": sorted(m_spectrum),
        "exact_crt_cells_le1500": exact_crt_cells,
        "exact_euclid_crosschecks": exact_euclid_checks,
        "fp_gcd_pairs_checked": fp_gcd_pairs_checked,
        "mod_3prime_cells_1500_12000": mod_prime_cells_le12k,
        "mod_3prime_cells_gt12000": mod_prime_cells_gt12k,
        "branch_failures": branch_failures,
        "subgroup_failures": subgroup_failures,
        "invariance_failures": invariance_failures,
        "all_checks_passed": True,
        "elapsed_s": round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
