#!/usr/bin/env python3
"""
Deterministic pure-Python verification of:
  Unconditional Multiplicative-Character & Boolean-Legendre Bit-Extraction
  Degree Barriers for General Prime-Field ECDLP (T-0001).

Covers:
  - Theorem 1: Exact negation-parity vanishing (x-only & y-odd predictors)
  - Theorem 2: m-descent dichotomy (B_m=0 constancy on <P>) and Weil-Prym
               shift-autocorrelation bound |A_f^(m)([d]P)| <= 4*D*sqrt(p)
  - Theorem 3: Uniform subgroup Fourier bound sqrt(h/r + 4*D*sqrt(p)/r),
               direct van der Corput k=1 LSB bound, and k-query Boolean
               Legendre combiner bounds against LSB and MSB predicates
  - Theorem 4: Sharpness contrast at k_MOV=1 (r | p-1, m=r) via exact
               Miller-function Tate pairing achieving Fourier peak (r-1)/r

Zero external dependencies; deterministic; prints a single-line JSON summary
on stdout and detailed diagnostic tables on stderr.
"""

import cmath
import json
import math
import sys
import time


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


def legendre(val: int, p: int) -> int:
    v = val % p
    if v == 0:
        return 0
    r = pow(v, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def primitive_root(p: int) -> int:
    phi = p - 1
    factors = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in factors):
            return g
    raise RuntimeError(f"No primitive root found for p={p}")


def build_dlog_table(p: int, g: int) -> dict:
    tbl = {}
    cur = 1
    for e in range(p - 1):
        tbl[cur] = e
        cur = (cur * g) % p
    return tbl


def mult_char_factory(p: int, m: int, dlog_tbl: dict):
    """Return chi_p^(m) : F_p -> {0} U mu_m of exact order m (m | p-1)."""
    assert (p - 1) % m == 0
    roots = [cmath.exp(2j * math.pi * k / m) for k in range(m)]

    def chi(val):
        if val is None:
            return 0j
        v = val % p
        if v == 0:
            return 0j
        return roots[dlog_tbl[v] % m]

    return chi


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


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_curve(p: int, a: int, b: int):
    """Exhaustively enumerate E(F_p) : y^2 = x^3 + a*x + b."""
    assert is_prime(p) and p >= 5
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert disc != 0, f"Singular curve p={p}, a={a}, b={b}"
    sq_roots = {}
    for y in range(p):
        sq_roots.setdefault((y * y) % p, []).append(y)
    pts = [None]
    two_torsion = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs in sq_roots:
            for y in sq_roots[rhs]:
                pts.append((x, y))
                if y == 0:
                    two_torsion.append((x, 0))
    return pts, two_torsion


def largest_prime_factor(n: int) -> int:
    best = 1
    tmp = n
    d = 2
    while d * d <= tmp:
        while tmp % d == 0:
            best = d
            tmp //= d
        d += 1
    if tmp > 1:
        best = tmp
    return best


def find_generator_of_order(pts, a: int, p: int, r: int):
    """Find deterministic point P in E(F_p) of exact prime order r."""
    N = len(pts)
    assert N % r == 0
    h = N // r
    for pt in pts:
        if pt is None:
            continue
        cand = ec_mul(h, pt, a, p)
        if cand is not None and ec_mul(r, cand, a, p) is None:
            return cand
    raise RuntimeError(f"No point of order {r} found on curve p={p}")


def build_subgroup_and_cosets(pts, P, a: int, p: int, r: int):
    """Build exact [n]P table (n=0..r-1) and coset decomposition of E(F_p)."""
    sub = [None] * r
    cur = None
    for n in range(r):
        sub[n] = cur
        cur = ec_add(cur, P, a, p)
    assert cur is None, "Generator P does not have order r"
    assert len(set(sub)) == r

    seen = set(sub)
    cosets = [sub]
    for pt in pts:
        if pt not in seen:
            coset = [ec_add(pt, s, a, p) for s in sub]
            cosets.append(coset)
            seen.update(coset)
    assert len(seen) == len(pts)
    return sub, cosets


def find_curve(p: int, cond, a_start=1, b_start=1):
    """Deterministically find (a, b, pts, two_torsion, r, h) satisfying cond."""
    for a in range(a_start, p):
        for b in range(b_start, p):
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            pts, two_tor = enumerate_curve(p, a, b)
            N = len(pts)
            r = largest_prime_factor(N)
            h = N // r
            if r >= 5 and cond(p, a, b, N, r, h, two_tor):
                return a, b, pts, two_tor, r, h
    raise RuntimeError(f"No curve found for p={p}")


def find_special_curve(p: int, a_fixed: int, cond):
    for b in range(1, p):
        if (4 * pow(a_fixed, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        pts, two_tor = enumerate_curve(p, a_fixed, b)
        N = len(pts)
        r = largest_prime_factor(N)
        h = N // r
        if r >= 5 and cond(p, a_fixed, b, N, r, h, two_tor):
            return a_fixed, b, pts, two_tor, r, h
    raise RuntimeError(f"No special curve found for p={p}, a={a_fixed}")


def make_test_functions(p: int, two_tor):
    """
    Construct rational functions f in F_p(E)* with exact known curve degree D:
      deg_E(x) = 2, deg_E(y) = 3, deg_E(u(x)+y*v(x)) = max(2*deg u, 2*deg v + 3).
      deg_E((x - c1)/(x - c2)) = 2 for c1 != c2.
    Ensure shift constants avoid x-coordinates of rational 2-torsion points
    so ramified test functions have strictly positive B_m(f) > 0.
    """
    tor_x = {pt[0] for pt in two_tor}
    non_tor = [c for c in range(1, p) if c not in tor_x]
    c1, c2, c3, c4 = non_tor[0], non_tor[1], non_tor[2], non_tor[3]

    funcs = [
        ("x-c1", 2, "even", lambda pt, c=c1: None if pt is None else (pt[0] - c) % p),
        ("y-c1", 3, "mixed", lambda pt, c=c1: None if pt is None else (pt[1] - c) % p),
        ("y", 3, "odd", lambda pt: None if pt is None else pt[1] % p),
        ("x+y+c2", 3, "mixed", lambda pt, c=c2: None if pt is None else (pt[0] + pt[1] + c) % p),
        (
            "(x-c1)/(x-c2)",
            2,
            "even",
            lambda pt, u=c1, v=c2: (
                None
                if (pt is None or (pt[0] - v) % p == 0)
                else ((pt[0] - u) * pow((pt[0] - v) % p, -1, p)) % p
            ),
        ),
        (
            "x^2+c1*x+c3",
            4,
            "even",
            lambda pt, u=c1, v=c3: None if pt is None else (pt[0] * pt[0] + u * pt[0] + v) % p,
        ),
        (
            "y+x^2+c4",
            4,
            "mixed",
            lambda pt, u=c4: None if pt is None else (pt[1] + pt[0] * pt[0] + u) % p,
        ),
        (
            "y*(x-c2)",
            5,
            "odd",
            lambda pt, u=c2: None if pt is None else (pt[1] * (pt[0] - u)) % p,
        ),
    ]
    return funcs


def dft_magnitudes(seq):
    """Exact O(r^2) DFT magnitudes |hat(seq)(xi)| for xi = 0..r-1."""
    r = len(seq)
    # Precompute roots of unity
    w_base = [cmath.exp(2j * math.pi * k / r) for k in range(r)]
    out = []
    for xi in range(r):
        s = 0j
        idx = 0
        for val in seq:
            if val != 0:
                s += val * w_base[idx]
            idx += xi
            if idx >= r:
                idx -= r
        out.append(abs(s))
    return out


def wiener_norm_centered(pi_vals):
    """Exact centered Wiener norm (1/r) * sum_{xi=1}^{r-1} |hat(pi)(xi)|."""
    r = len(pi_vals)
    mags = dft_magnitudes(pi_vals)
    return sum(mags[1:]) / r


def miller_line_eval(T, R, Q, a: int, p: int):
    """Evaluate line through T and R (tangent if T == R) at Q."""
    if T is None or R is None or Q is None:
        return 1
    x1, y1 = T
    x2, y2 = R
    xq, yq = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return (xq - x1) % p
    if T == R:
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    return (yq - y1 - lam * (xq - x1)) % p


def miller_vertical_eval(T, Q, p: int):
    if T is None or Q is None:
        return 1
    return (Q[0] - T[0]) % p


def miller_function_eval(r: int, P, Q, a: int, p: int):
    """
    Evaluate Miller function f_{r, P}(Q) with div(f_{r,P}) = r(P) - r(O).
    Returns None if Q is in support {O, P}.
    """
    if Q is None or Q == P:
        return None
    f_num = 1
    f_den = 1
    T = P
    bits = bin(r)[3:]  # skip '0b1'
    for bit in bits:
        # Doubling step: T -> 2T
        l_val = miller_line_eval(T, T, Q, a, p)
        T2 = ec_add(T, T, a, p)
        v_val = miller_vertical_eval(T2, Q, p)
        f_num = (f_num * f_num * l_val) % p
        f_den = (f_den * f_den * v_val) % p
        T = T2
        if bit == "1":
            l_val = miller_line_eval(T, P, Q, a, p)
            T3 = ec_add(T, P, a, p)
            v_val = miller_vertical_eval(T3, Q, p)
            f_num = (f_num * l_val) % p
            f_den = (f_den * v_val) % p
            T = T3
    assert T is None, "Miller loop did not end at O"
    if f_den == 0 or f_num == 0:
        return 0
    return (f_num * pow(f_den, -1, p)) % p


def build_curve_suite():
    """Construct a diverse deterministic suite of curves spanning all classes."""
    suite = []

    # 1. General non-anomalous prime-order curves (h=1, r != p, j not in {0, 1728}), growing sizes,
    #    covering both p = 1 mod 4 and p = 3 mod 4.
    for p in [67, 101, 199, 307, 509]:
        a, b, pts, two_tor, r, h = find_curve(
            p,
            lambda pp, aa, bb, N, rr, hh, tt: hh == 1 and rr != pp and aa != 0 and bb != 0,
        )
        suite.append(("prime_general", p, a, b, pts, two_tor, r, h))

    # 2. Larger prime-order curve for scaling check (r ~ 1000)
    p = 1009
    a, b, pts, two_tor, r, h = find_curve(
        p,
        lambda pp, aa, bb, N, rr, hh, tt: hh == 1 and rr != pp and aa != 0 and bb != 0,
    )
    suite.append(("prime_general_large", p, a, b, pts, two_tor, r, h))

    # 3. Even-cofactor curves with rational 2-torsion (2 | h, |E[2]| >= 2)
    for p in [103, 197, 311]:
        a, b, pts, two_tor, r, h = find_curve(
            p,
            lambda pp, aa, bb, N, rr, hh, tt: hh in (2, 4, 6) and len(tt) >= 1 and rr >= 47,
        )
        suite.append(("even_cofactor_2tor", p, a, b, pts, two_tor, r, h))

    # 4. Odd-cofactor curves (h >= 3 odd)
    for p in [139, 251]:
        a, b, pts, two_tor, r, h = find_curve(
            p,
            lambda pp, aa, bb, N, rr, hh, tt: hh in (3, 5, 7) and rr >= 37,
        )
        suite.append(("odd_cofactor", p, a, b, pts, two_tor, r, h))

    # 5. Anomalous curves (r = p, h = 1, trace t = 1)
    for p in [109, 229]:
        a, b, pts, two_tor, r, h = find_curve(
            p,
            lambda pp, aa, bb, N, rr, hh, tt: N == pp and rr == pp and hh == 1,
        )
        suite.append(("anomalous", p, a, b, pts, two_tor, r, h))

    # 6. CM j=0 curves (a=0, p = 1 mod 3) and j=1728 curves (b=0, p = 1 mod 4)
    found_j0 = None
    for pj0 in [199, 211, 223, 229, 241]:
        try:
            res = find_special_curve(
                pj0, 0, lambda pp, aa, bb, N, rr, hh, tt: hh == 1
            )
            found_j0 = (pj0, *res)
            break
        except RuntimeError:
            continue
    assert found_j0 is not None
    suite.append(("cm_j0", *found_j0))

    # j=1728 has b=0, so (0,0) is always 2-torsion => h is even (typically h=2 or 4)
    p1728 = 233
    found = None
    for a_cand in range(1, p1728):
        pts, two_tor = enumerate_curve(p1728, a_cand, 0)
        N = len(pts)
        r = largest_prime_factor(N)
        h = N // r
        if h in (2, 4) and r >= 53:
            found = (a_cand, 0, pts, two_tor, r, h)
            break
    assert found is not None
    suite.append(("cm_j1728", p1728, *found))

    return suite


def build_mov_k1_suite():
    """Find curves with k_MOV = 1: r | (p-1) and r^2 does not divide #E(F_p)."""
    mov_suite = []
    for p in [103, 149, 191, 233]:
        a, b, pts, two_tor, r, h = find_curve(
            p,
            lambda pp, aa, bb, N, rr, hh, tt: rr >= 17 and (pp - 1) % rr == 0 and N % (rr * rr) != 0,
        )
        mov_suite.append((p, a, b, pts, two_tor, r, h))
    return mov_suite


def main():
    t0 = time.perf_counter()
    suite = build_curve_suite()
    mov_suite = build_mov_k1_suite()

    # Global counters
    thm1_checks = 0
    thm1_violations = 0
    thm2_descent_checks = 0
    thm2_descent_violations = 0
    thm2_autocorr_checks = 0
    thm2_autocorr_violations = 0
    thm2_max_ratio = 0.0
    thm3_fourier_checks = 0
    thm3_fourier_violations = 0
    thm3_max_ratio = 0.0
    thm3_vdc_checks = 0
    thm3_vdc_violations = 0
    thm3_bool_checks = 0
    thm3_bool_violations = 0
    thm3_bool_max_ratio = 0.0
    thm4_mov_checks = 0
    thm4_mov_violations = 0

    scaling_rows = []
    descent_rows = []
    mov_rows = []

    print("=== General Prime-Field ECDLP Character & Boolean-Legendre Barrier Verification ===", file=sys.stderr)
    print(f"Curves in main suite: {len(suite)} | MOV k=1 sharpness controls: {len(mov_suite)}", file=sys.stderr)
    for label, p, a, b, pts, two_tor, r, h in suite:
        print(f"  [curve] {label:20s} p={p:4d} a={a:3d} b={b:3d} N={len(pts):4d} r={r:4d} h={h} |E[2]|={1+len(two_tor)}", file=sys.stderr)
    for p, a, b, pts, two_tor, r, h in mov_suite:
        print(f"  [mov1 ] {'mov_k1':20s} p={p:4d} a={a:3d} b={b:3d} N={len(pts):4d} r={r:4d} h={h} (p-1)/r={(p-1)//r}", file=sys.stderr)

    for label, p, a, b, pts, two_tor, r, h in suite:
        N = len(pts)
        assert N == h * r
        P = find_generator_of_order(pts, a, p, r)
        sub, cosets = build_subgroup_and_cosets(pts, P, a, p, r)
        g = primitive_root(p)
        dlog_tbl = build_dlog_table(p, g)
        funcs = make_test_functions(p, two_tor)

        # Predicates on Z/rZ (n = 0..r-1):
        # LSB parity on {1..r-1}: (-1)^n for n>=1, 0 at n=0 (exact antisymmetric pi(r-n)=-pi(n))
        pi_lsb = [0] + [1 if n % 2 == 0 else -1 for n in range(1, r)]
        # MSB half-range on {1..r-1}: +1 for 1 <= n <= (r-1)//2, -1 for n > (r-1)//2 (antisymmetric)
        half = (r - 1) // 2
        pi_msb = [0] + [1 if n <= half else -1 for n in range(1, r)]
        # Symmetric predicate pi(r-n) = +pi(n): +1 for r/4 <= n <= 3r/4, -1 otherwise (on n>=1)
        lo_q, hi_q = r // 4, r - (r // 4)
        pi_sym = [0] + [1 if lo_q <= n <= hi_q else -1 for n in range(1, r)]

        # Compute exact Wiener norms for non-large curves (or all curves since r<=1009 is fast)
        wiener_lsb = wiener_norm_centered(pi_lsb)
        wiener_msb = wiener_norm_centered(pi_msb)
        assert wiener_lsb <= math.log(r) + 3.0 + 1e-9
        assert wiener_msb <= math.log(r) + 2.0 + 1e-9

        # --- Theorem 2(a): Rational 2-torsion m-descent constancy on <P> ---
        for x0, _ in two_tor:
            vals_sub = [legendre((pt[0] - x0) % p, p) for pt in sub[1:]]
            # Must be identically +1 on all of <P>\{O}
            thm2_descent_checks += 1
            if not all(v == 1 for v in vals_sub):
                thm2_descent_violations += 1
            # Also check full-group autocorrelation A_f(P) = N - O(1) vs 4*D*sqrt(p)
            # For f = x - x0 (D=2), full-group sum over E(F_p) of chi(x(R)-x0)*chi(x(R+P)-x0)
            a_full = 0
            for coset in cosets:
                cvals = [0 if pt is None else legendre((pt[0] - x0) % p, p) for pt in coset]
                for n in range(r):
                    a_full += cvals[n] * cvals[(n + 1) % r]
            weil_d2 = 4 * 2 * math.sqrt(p)
            descent_rows.append(
                {
                    "curve": f"{label}_p{p}",
                    "x0": x0,
                    "r": r,
                    "h": h,
                    "all_plus_one_on_P": all(v == 1 for v in vals_sub),
                    "full_group_A_f_P": a_full,
                    "4D_sqrt_p": round(weil_d2, 2),
                    "exceeds_ramified_bound": a_full > weil_d2,
                }
            )

        # Character orders to test on this curve: m=2 always, plus m=3,4 if m|(p-1) and gcd(m,r)=1
        char_orders = [2]
        if label != "prime_general_large":
            for m_cand in (3, 4):
                if (p - 1) % m_cand == 0 and math.gcd(m_cand, r) == 1:
                    char_orders.append(m_cand)

        curve_max_f_norm = 0.0
        curve_d2_max_f = 0.0

        for m in char_orders:
            chi = mult_char_factory(p, m, dlog_tbl)
            for fname, D, parity_type, fn in funcs:
                if 2 * D >= r:
                    continue
                # Evaluate chi(f(R)) across all cosets
                coset_seqs = []
                for coset in cosets:
                    if m == 2:
                        seq = [0 if (v := fn(pt)) is None else legendre(v, p) for pt in coset]
                    else:
                        seq = [chi(fn(pt)) for pt in coset]
                    coset_seqs.append(seq)
                sub_seq = coset_seqs[0]

                # --- Theorem 1: Exact negation-parity vanishing (m=2 exact int sums) ---
                if m == 2:
                    if parity_type == "even":
                        s_lsb = sum(pi_lsb[n] * sub_seq[n] for n in range(1, r))
                        s_msb = sum(pi_msb[n] * sub_seq[n] for n in range(1, r))
                        thm1_checks += 2
                        if s_lsb != 0 or s_msb != 0:
                            thm1_violations += 1
                    elif parity_type == "odd":
                        if p % 4 == 1:
                            s_lsb = sum(pi_lsb[n] * sub_seq[n] for n in range(1, r))
                            s_msb = sum(pi_msb[n] * sub_seq[n] for n in range(1, r))
                            thm1_checks += 2
                            if s_lsb != 0 or s_msb != 0:
                                thm1_violations += 1
                        else:
                            s_sym = sum(pi_sym[n] * sub_seq[n] for n in range(1, r))
                            thm1_checks += 1
                            if s_sym != 0:
                                thm1_violations += 1

                # --- Theorem 2(b): Exact Weil-Prym shift-autocorrelation bound ---
                # Check all shifts d=1..r-1 for r <= 350, and deterministic sample of 32 shifts for larger r
                if r <= 350:
                    shifts = range(1, r)
                else:
                    shifts = sorted({1, 2, 3, r // 2, r - 1} | {((k * 37) % (r - 1)) + 1 for k in range(1, 30)})
                bound_auto = 4.0 * D * math.sqrt(p)
                for d in shifts:
                    acc = 0j
                    for cseq in coset_seqs:
                        if m == 2:
                            s_int = 0
                            for n in range(r):
                                s_int += cseq[n] * cseq[(n + d) % r]
                            acc += s_int
                        else:
                            for n in range(r):
                                acc += cseq[n] * cseq[(n + d) % r].conjugate()
                    mag = abs(acc)
                    thm2_autocorr_checks += 1
                    ratio = mag / bound_auto
                    if ratio > thm2_max_ratio:
                        thm2_max_ratio = ratio
                    if mag > bound_auto + 1e-9:
                        thm2_autocorr_violations += 1

                # --- Theorem 3(a): Uniform subgroup Fourier bound ---
                mags = dft_magnitudes(sub_seq)
                max_f = max(mags[1:]) / r
                bound_f = math.sqrt(h / r + (4.0 * D * math.sqrt(p)) / r)
                thm3_fourier_checks += 1
                ratio_f = max_f / bound_f
                if ratio_f > thm3_max_ratio:
                    thm3_max_ratio = ratio_f
                if max_f > bound_f + 1e-9:
                    thm3_fourier_violations += 1

                if m == 2:
                    if max_f * math.sqrt(r) > curve_max_f_norm:
                        curve_max_f_norm = max_f * math.sqrt(r)
                    if fname == "x+y+c2":
                        curve_d2_max_f = max_f

                # --- Direct van der Corput k=1 LSB bound on h=1 curves ---
                if m == 2 and h == 1:
                    corr_lsb = abs(sum(pi_lsb[n] * sub_seq[n] for n in range(1, r))) / r
                    # Optimal integer L in [1, (r-1)//2]
                    L_opt = max(1, min((r - 1) // 2, round(r / (4.0 * D * math.sqrt(p)))))
                    vdc_bound = math.sqrt(1.0 / L_opt + (4.0 * D * math.sqrt(p)) / r) + (L_opt - 1) / r
                    thm3_vdc_checks += 1
                    if corr_lsb > vdc_bound + 1e-9:
                        thm3_vdc_violations += 1

        if label.startswith("prime_general"):
            scaling_rows.append(
                {
                    "p": p,
                    "r": r,
                    "h": h,
                    "max_fourier_x_y_c2": round(curve_d2_max_f, 5),
                    "bound_D3": round(math.sqrt(h / r + (12.0 * math.sqrt(p)) / r), 5),
                    "empirical_max_sqrt_r_norm": round(curve_max_f_norm, 3),
                }
            )

        # --- Theorem 3(b)-(c): Multi-probe Boolean Legendre combiners (k=2, k=3) ---
        # Skip only on r=1009 to keep runtime brisk? No, r=1009 takes <0.1s! Run on ALL curves!
        probe_defs = [funcs[0], funcs[1], funcs[3]]  # x-c1 (D=2), y-c1 (D=3), x+y+c2 (D=3)
        D_max_bool = 3
        for k_probes in (2, 3):
            if k_probes * D_max_bool * 2 >= r:
                continue
            selected = probe_defs[:k_probes]
            # Evaluate probe vectors on <P>
            probe_vecs = []
            for n in range(r):
                pt = sub[n]
                vec = []
                for _, _, _, fn in selected:
                    val = fn(pt)
                    vec.append(0 if val is None else legendre(val, p))
                probe_vecs.append(tuple(vec))

            # Construct Boolean combiners: XOR, AND, and globally optimal truth table for LSB & MSB
            combiners = []
            # 1. Parity / XOR on {-1,+1}^k
            def make_xor(k):
                return lambda v: 0 if 0 in v else math.prod(v)

            combiners.append(("XOR", make_xor(k_probes)))

            # 2. Adversarially fitted optimal truth table B* for LSB and MSB
            for pname, pi_target in (("OPT_LSB", pi_lsb), ("OPT_MSB", pi_msb)):
                cell_sums = {}
                for n in range(1, r):
                    v = probe_vecs[n]
                    if 0 in v:
                        continue
                    cell_sums[v] = cell_sums.get(v, 0) + pi_target[n]
                table = {cell: (1 if s >= 0 else -1) for cell, s in cell_sums.items()}
                combiners.append((pname, lambda v, t=table: t.get(v, 0)))

            fourier_bound_bool = (
                math.sqrt(2**k_probes - 1) * math.sqrt(h / r + (4.0 * k_probes * D_max_bool * math.sqrt(p)) / r)
                + ((2 ** (k_probes / 2.0) + 1.0) * (2 * k_probes * D_max_bool + 1)) / r
            )

            for cname, comb in combiners:
                b_seq = [comb(probe_vecs[n]) for n in range(r)]
                mags_b = dft_magnitudes(b_seq)
                max_fb = max(mags_b[1:]) / r
                thm3_bool_checks += 1
                ratio_b = max_fb / fourier_bound_bool
                if ratio_b > thm3_bool_max_ratio:
                    thm3_bool_max_ratio = ratio_b
                if max_fb > fourier_bound_bool + 1e-9:
                    thm3_bool_violations += 1

                # Also verify direct LSB and MSB correlation against Wiener * fourier_bound_bool
                for pi_target, w_norm in ((pi_lsb, wiener_lsb), (pi_msb, wiener_msb)):
                    corr_b = abs(sum(pi_target[n] * b_seq[n] for n in range(1, r))) / r
                    pred_bound = w_norm * fourier_bound_bool
                    thm3_bool_checks += 1
                    if corr_b > pred_bound + 1e-9:
                        thm3_bool_violations += 1

    # --- Theorem 4: Sharpness contrast at k_MOV = 1 (r | p-1, m = r) via Tate pairing ---
    for p, a, b, pts, two_tor, r, h in mov_suite:
        P = find_generator_of_order(pts, a, p, r)
        sub, cosets = build_subgroup_and_cosets(pts, P, a, p, r)
        assert len(cosets) >= 2, "MOV k=1 curve must have cofactor h >= 2 for coset shift S"
        S = cosets[1][0]  # Deterministic shift S in E(F_p) \ <P>; avoids all intermediate Miller zeros
        g = primitive_root(p)
        dlog_tbl = build_dlog_table(p, g)
        chi_r = mult_char_factory(p, r, dlog_tbl)

        # Evaluate shifted Miller function f_{r,P,S}(Q) = f_{r,P}(Q + S) / f_{r,P}(S)
        # Divisor is r(P - S) - r(-S), disjoint from <P>, so defined & nonzero on ALL of <P>!
        exp_tate = (p - 1) // r
        f_S = miller_function_eval(r, P, S, a, p)
        assert f_S is not None and f_S != 0
        f_S_inv = pow(f_S, -1, p)

        tate_vals = [0j] * r
        raw_tate = [0] * r
        for n in range(r):
            Q_shift = ec_add(sub[n], S, a, p)
            f_QS = miller_function_eval(r, P, Q_shift, a, p)
            assert f_QS is not None and f_QS != 0
            fval = (f_QS * f_S_inv) % p
            raw_tate[n] = pow(fval, exp_tate, p)
            tate_vals[n] = chi_r(fval)

        # Verify raw_tate[n] == e_r(P, P)^n for ALL n = 0..r-1 with e_r(P, P) != 1
        base_tate = raw_tate[1]
        thm4_mov_checks += 1
        hom_ok = base_tate != 1 and pow(base_tate, r, p) == 1
        for n in range(r):
            if raw_tate[n] != pow(base_tate, n, p):
                hom_ok = False
        # Exact Fourier peak of chi_r(f_{r,P,S}([n]P)) over n=0..r-1 must equal 1.0 exactly
        mags_mov = dft_magnitudes(tate_vals)
        peak_mov = max(mags_mov[1:]) / r
        expected_peak = 1.0
        peak_ok = abs(peak_mov - expected_peak) < 1e-9
        if not (hom_ok and peak_ok):
            thm4_mov_violations += 1
        mov_rows.append(
            {
                "p": p,
                "r": r,
                "h": h,
                "e_r_P_P_nontrivial": base_tate != 1,
                "homomorphism_exact": hom_ok,
                "fourier_peak": round(peak_mov, 6),
                "expected_peak": expected_peak,
            }
        )

    elapsed = time.perf_counter() - t0

    print("\n--- Scaling on General Prime-Order Curves (h=1, f=x+y+c2, D=3, m=2) ---", file=sys.stderr)
    for row in scaling_rows:
        print(f"  p={row['p']:4d} r={row['r']:4d} max|hat|/r={row['max_fourier_x_y_c2']:.5f} bound={row['bound_D3']:.5f} max_norm*sqrt(r)={row['empirical_max_sqrt_r_norm']:.3f}", file=sys.stderr)

    print("\n--- Rational 2-Torsion m-Descent Dichotomy (Branch 1: B_2(x-x0)=0) ---", file=sys.stderr)
    for row in descent_rows:
        print(f"  {row['curve']:24s} x0={row['x0']:3d} r={row['r']:3d} h={row['h']} const_+1_on_P={row['all_plus_one_on_P']} A_full(P)={row['full_group_A_f_P']:3d} vs 4D*sqrt(p)={row['4D_sqrt_p']:6.2f} exceeds={row['exceeds_ramified_bound']}", file=sys.stderr)

    print("\n--- MOV k=1 Sharpness Control (r | p-1, m=r, shifted Miller function f_{r,P,S}) ---", file=sys.stderr)
    for row in mov_rows:
        print(f"  p={row['p']:3d} r={row['r']:2d} h={row['h']} hom_exact={row['homomorphism_exact']} peak={row['fourier_peak']:.6f} expected={row['expected_peak']:.6f}", file=sys.stderr)

    total_violations = (
        thm1_violations
        + thm2_descent_violations
        + thm2_autocorr_violations
        + thm3_fourier_violations
        + thm3_vdc_violations
        + thm3_bool_violations
        + thm4_mov_violations
    )
    ok = total_violations == 0

    summary = {
        "ok": ok,
        "curves_tested": len(suite),
        "mov_controls_tested": len(mov_suite),
        "thm1_negation_checks": thm1_checks,
        "thm1_violations": thm1_violations,
        "thm2_descent_checks": thm2_descent_checks,
        "thm2_descent_violations": thm2_descent_violations,
        "thm2_autocorr_checks": thm2_autocorr_checks,
        "thm2_autocorr_violations": thm2_autocorr_violations,
        "thm2_max_bound_ratio": round(thm2_max_ratio, 4),
        "thm3_fourier_checks": thm3_fourier_checks,
        "thm3_fourier_violations": thm3_fourier_violations,
        "thm3_max_bound_ratio": round(thm3_max_ratio, 4),
        "thm3_vdc_checks": thm3_vdc_checks,
        "thm3_vdc_violations": thm3_vdc_violations,
        "thm3_bool_checks": thm3_bool_checks,
        "thm3_bool_violations": thm3_bool_violations,
        "thm3_bool_max_ratio": round(thm3_bool_max_ratio, 4),
        "thm4_mov_checks": thm4_mov_checks,
        "thm4_mov_violations": thm4_mov_violations,
        "total_violations": total_violations,
        "elapsed_sec": round(elapsed, 3),
    }
    print(json.dumps(summary, sort_keys=True))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
