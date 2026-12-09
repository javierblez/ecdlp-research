#!/usr/bin/env python3
"""
T-0520: Exact rational conic-intersection splitting census on smooth j = 0
plane cubics E_b: y^2 = x^3 + b over F_q.

Derives and exhaustively verifies (0 mismatches across 24 smooth toy j = 0 models)
exact closed-form counts for:
  1. Residual degree-4 conics (v_O(C) = 2, P^5 hyperplane c2=c1=0, c0=1, total q^3 conics):
     - M_4^*(E_b): all completely split degree-4 affine intersections
     - S_4^*(E_b): squarefree (4 distinct rational points) intersections
     - Smooth (c4 != 0) completely split and squarefree conic intersections
  2. Residual degree-5 conics (v_O(C) = 1, c2=0, c1=1, total q^4 conics):
     - M_5^*(E_b): all completely split degree-5 affine intersections
     - S_5^*(E_b): squarefree (5 distinct rational points) intersections
  3. Relation-harvesting rate comparison against order-6 Pollard rho O(sqrt(r/6)).

Stdlib-only, deterministic, prints compact single-line JSON on final stdout line.
"""

from fractions import Fraction
import json
import math
import time


# ---------- Exact group-theoretic closed-form formulas ----------

def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def exact_M_k(N: int, k: int, tors: dict) -> int:
    """
    Exact count M_k(G) of multisets of size k in finite abelian group G (|G| = N)
    summing to 0, via character-sum identity:
      M_k(G) = (1/N) * sum_{d | gcd(k, N)} phi_G(d) * C(N/d + k/d - 1, k/d)
    where tors[d] = |G[d]|.
    """
    total = comb(N + k - 1, k)
    if k == 2 and N % 2 == 0:
        total += (tors[2] - 1) * (N // 2)
    elif k == 3 and N % 3 == 0:
        total += (tors[3] - 1) * (N // 3)
    elif k == 4:
        if N % 2 == 0:
            total += (tors[2] - 1) * comb(N // 2 + 1, 2)
        if N % 4 == 0:
            total += (tors[4] - tors[2]) * (N // 4)
    elif k == 5:
        if N % 5 == 0:
            total += (tors[5] - 1) * (N // 5)
    assert total % N == 0
    return total // N


def exact_S_k(N: int, k: int, tors: dict) -> int:
    """
    Exact count S_k(G) of squarefree k-subsets of G (|G| = N) summing to 0:
      S_k(G) = (1/N) * sum_{d | gcd(k, N)} phi_G(d) * (-1)^{k - k/d} * C(N/d, k/d).
    """
    if k == 0 or k == 1:
        return 1
    total = comb(N, k)
    if k == 2 and N % 2 == 0:
        total += (tors[2] - 1) * (-(N // 2))
    elif k == 3 and N % 3 == 0:
        total += (tors[3] - 1) * (N // 3)
    elif k == 4:
        if N % 2 == 0:
            total += (tors[2] - 1) * comb(N // 2, 2)
        if N % 4 == 0:
            total += (tors[4] - tors[2]) * (-(N // 4))
    elif k == 5:
        if N % 5 == 0:
            total += (tors[5] - 1) * (N // 5)
    assert total % N == 0
    return total // N


def exact_conic_counts(N: int, tors: dict):
    """
    Return exact closed-form counts for residual degree-4 (v_O = 2) and degree-5 (v_O = 1)
    completely split conic intersections on E_b(F_q) of order N.
    """
    M3 = exact_M_k(N, 3, tors)
    M4 = exact_M_k(N, 4, tors)
    M5 = exact_M_k(N, 5, tors)
    M4_star = M4 - M3
    M5_star = M5 - M4

    S0 = 1
    S1 = 1
    S2 = exact_S_k(N, 2, tors)
    S3 = exact_S_k(N, 3, tors)
    S4 = exact_S_k(N, 4, tors)
    S5 = exact_S_k(N, 5, tors)
    S4_star = S4 - S3 + S2 - S1 + S0
    S5_star = S5 - S4 + S3 - S2 + S1 - S0

    # Reducible v_O(C) = 2 conics (c4 = 0): x^2 + c3*x + c5 = 0 (two vertical lines)
    t2 = tors[2]
    v2 = (N - t2) // 2  # x-coords with 2 distinct rational points (x, +-y)
    r2 = t2 - 1         # x-coords with 1 rational 2-torsion point (x, 0)
    red_M4_star = comb(v2 + r2 + 1, 2)
    red_S4_star = comb(v2, 2)

    smooth_M4_star = M4_star - red_M4_star
    smooth_S4_star = S4_star - red_S4_star

    return {
        "M4_star": M4_star,
        "S4_star": S4_star,
        "smooth_M4_star": smooth_M4_star,
        "smooth_S4_star": smooth_S4_star,
        "M5_star": M5_star,
        "S5_star": S5_star,
    }


# ---------- Elliptic curve arithmetic & exhaustive conic enumeration ----------

def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def enumerate_ec_group(q: int, b: int):
    """Return all affine points of E_b: y^2 = x^3 + b over F_q, order N, and torsion sizes."""
    # Precompute square roots mod q
    sq = {}
    for y in range(q):
        sq.setdefault((y * y) % q, []).append(y)
    pts = []
    for x in range(q):
        rhs = (x * x * x + b) % q
        if rhs in sq:
            for y in sq[rhs]:
                pts.append((x, y))
    N = len(pts) + 1
    tors = {d: 1 for d in (2, 3, 4, 5)}
    for P in pts:
        for d in (2, 3, 4, 5):
            if ec_mul(d, P, q) is None:
                tors[d] += 1
    return pts, N, tors


def poly_gcd_deg(a, b, q: int) -> int:
    """Degree of gcd(a, b) in F_q[x]; polynomials are lists [c0, c1, ..., cd]."""
    def trim(p):
        while p and p[-1] % q == 0:
            p.pop()
        return p

    a = trim([c % q for c in a])
    b = trim([c % q for c in b])
    while b:
        # Polynomial remainder a % b
        inv_lc = pow(b[-1], -1, q)
        db = len(b) - 1
        while len(a) - 1 >= db and a:
            shift = len(a) - 1 - db
            coef = (a[-1] * inv_lc) % q
            for i in range(len(b)):
                a[shift + i] = (a[shift + i] - coef * b[i]) % q
            trim(a)
        a, b = b, a
    return len(a) - 1


def poly_roots_with_mult(f, q: int):
    """
    For a monic or nonzero polynomial f in F_q[x] of degree d <= 5,
    return (total_rational_roots_with_mult, distinct_rational_roots).
    """
    # Trim leading zeros
    f = [c % q for c in f]
    while f and f[-1] == 0:
        f.pop()
    deg = len(f) - 1
    if deg <= 0:
        return 0, 0
    rem = f[:]
    total_mult = 0
    distinct = 0
    for r in range(q):
        # Evaluate rem(r) via Horner
        val = 0
        for c in reversed(rem):
            val = (val * r + c) % q
        if val == 0:
            distinct += 1
            # Divide out (x - r) repeatedly to get exact multiplicity
            while True:
                # Synthetic division by (x - r)
                new_rem = [0] * (len(rem) - 1)
                acc = 0
                for i in range(len(rem) - 1, 0, -1):
                    acc = (acc * r + rem[i]) % q
                    new_rem[i - 1] = acc
                check = (acc * r + rem[0]) % q
                if check != 0:
                    break
                total_mult += 1
                rem = new_rem
                if len(rem) <= 1:
                    return total_mult, distinct
    return total_mult, distinct


def exhaustive_vO2_conics(q: int, b: int, pts):
    """
    Exhaustively enumerate all q^3 rational conics with v_O(C) = 2:
      C: x^2 + c3*x + c4*y + c5 = 0.
    For c4 != 0 (smooth): y = -(x^2 + c3*x + c5)/c4, so the intersection on E_b
    is governed bijectively (with exact multiplicity!) by the degree-4 polynomial:
      F(x) = (x^2 + c3*x + c5)^2 - c4^2 * (x^3 + b) in F_q[x].
    For c4 == 0 (reducible): x^2 + c3*x + c5 = 0 gives two vertical lines.
    """
    pt_set = set(pts)
    x_mult = {}
    for x, y in pts:
        x_mult[x] = x_mult.get(x, 0) + 1

    m4_all = 0
    s4_all = 0
    m4_smooth = 0
    s4_smooth = 0

    for c3 in range(q):
        for c5 in range(q):
            # Case c4 == 0: x^2 + c3*x + c5 = 0
            f_quad = [c5, c3, 1]
            # Check roots of f_quad in F_q
            roots = []
            for x in range(q):
                if (x * x + c3 * x + c5) % q == 0:
                    roots.append(x)
            if len(roots) == 2:
                # Two distinct roots r1, r2
                if roots[0] in x_mult and roots[1] in x_mult:
                    m4_all += 1
                    if x_mult[roots[0]] == 2 and x_mult[roots[1]] == 2:
                        s4_all += 1
            elif len(roots) == 1:
                # Double root (x - r)^2 = 0 iff c3^2 - 4*c5 == 0
                if (c3 * c3 - 4 * c5) % q == 0 and roots[0] in x_mult:
                    m4_all += 1

            # Case c4 != 0 (smooth conics):
            # F(x) = x^4 + (2*c3 - c4^2)*x^3 + (c3^2 + 2*c5)*x^2 + 2*c3*c5*x + (c5^2 - c4^2*b)
            # Notice F(x) depends ONLY on c4^2, so each nonzero square s = c4^2 occurs twice (+c4, -c4)!
            # Wait: let's iterate over all c4 in 1..q-1 directly (still tiny for q <= 19: 19^3 = 6859!)
            a2 = (c3 * c3 + 2 * c5) % q
            a1 = (2 * c3 * c5) % q
            c5_sq = (c5 * c5) % q
            two_c3 = (2 * c3) % q
            for c4 in range(1, q):
                s = (c4 * c4) % q
                F = [(c5_sq - s * b) % q, a1, a2, (two_c3 - s) % q, 1]
                tot_m, dist = poly_roots_with_mult(F, q)
                if tot_m == 4:
                    m4_all += 1
                    m4_smooth += 1
                    if dist == 4:
                        s4_all += 1
                        s4_smooth += 1

    return m4_all, s4_all, m4_smooth, s4_smooth


def exhaustive_vO1_conics(q: int, b: int, pts):
    """
    Exhaustively enumerate all q^4 rational conics with v_O(C) = 1:
      C: x*y + c0*x^2 + c3*x + c4*y + c5 = 0  <=>  (x + c4)*y = -(c0*x^2 + c3*x + c5).
    Intersection with y^2 = x^3 + b:
      - If x != -c4: y is uniquely determined by x, and x satisfies the degree-5 polynomial
        G(x) = (x + c4)^2 * (x^3 + b) - (c0*x^2 + c3*x + c5)^2 = 0 (monic of degree 5!).
      - Special vertical-line factor when (x + c4) divides (c0*x^2 + c3*x + c5):
        at x0 = -c4, BOTH points (x0, +-y0) lie on C if x0^3 + b is a square (or (x0, 0) with mult 2),
        and G(x) has a factor (x - x0)^2 corresponding precisely to those 2 points on x = x0!
        Wait: when x0^3 + b is a NON-square, G(x) has a double root at x0 even though (x0, +-y0) are
        conjugate over F_{q^2} (NOT F_q-rational)! So we must check whether x0^3 + b is a square!
    """
    # Precompute quadratic character of x^3 + b for each x in F_q
    x_mult = {}
    for x, y in pts:
        x_mult[x] = x_mult.get(x, 0) + 1

    m5_all = 0
    s5_all = 0

    for c4 in range(q):
        x0 = (-c4) % q
        # (x + c4)^2 * (x^3 + b) = x^5 + 2*c4*x^4 + c4^2*x^3 + b*x^2 + 2*c4*b*x + c4^2*b
        g0 = (c4 * c4 * b) % q
        g1 = (2 * c4 * b) % q
        g2 = b % q
        g3 = (c4 * c4) % q
        g4 = (2 * c4) % q
        for c0 in range(q):
            c0_sq = (c0 * c0) % q
            for c3 in range(q):
                two_c0c3 = (2 * c0 * c3) % q
                c3_sq = (c3 * c3) % q
                for c5 in range(q):
                    # Q(x) = c0*x^2 + c3*x + c5
                    # Q(x)^2 = c0^2 x^4 + 2*c0*c3 x^3 + (c3^2 + 2*c0*c5) x^2 + 2*c3*c5 x + c5^2
                    G = [
                        (g0 - c5 * c5) % q,
                        (g1 - 2 * c3 * c5) % q,
                        (g2 - c3_sq - 2 * c0 * c5) % q,
                        (g3 - two_c0c3) % q,
                        (g4 - c0_sq) % q,
                        1,
                    ]
                    # Check if x + c4 divides Q(x), i.e., Q(x0) == 0
                    q_x0 = (c0 * x0 * x0 + c3 * x0 + c5) % q
                    if q_x0 == 0:
                        # Conic factors as (x + c4)*(y + c0*x + (c3 - c0*c4)) = 0!
                        # The vertical line x = x0 gives 2 F_q-rational points iff x0 in x_mult.
                        if x0 not in x_mult:
                            continue
                        # Remaining cubic is (x^3 + b) - (c0*x + d)^2 = 0 where d = (c3 - c0*c4) mod q
                        d = (c3 - c0 * c4) % q
                        H = [(b - d * d) % q, (-2 * c0 * d) % q, (-c0_sq) % q, 1]
                        tm, dist = poly_roots_with_mult(H, q)
                        if tm == 3:
                            m5_all += 1
                            # Squarefree iff x_mult[x0] == 2, dist == 3, and H(x0) != 0
                            h_x0 = (x0 * x0 * x0 + b - (c0 * x0 + d) ** 2) % q
                            if x_mult[x0] == 2 and dist == 3 and h_x0 != 0:
                                s5_all += 1
                    else:
                        # No point on x = x0 lies on C (since Q(x0) != 0 => 0 = Q(x0) impossible).
                        # Every root x of G(x) has unique y = -Q(x)/(x + c4) in F_q!
                        tm, dist = poly_roots_with_mult(G, q)
                        if tm == 5:
                            m5_all += 1
                            if dist == 5:
                                s5_all += 1
    return m5_all, s5_all


def main():
    t0 = time.perf_counter()

    # 24 smooth toy j = 0 models across q in {5, 7, 11, 13, 17, 19} (4 b-values each)
    models_vO2 = []
    for q in (5, 7, 11, 13, 17, 19):
        for b in (1, 2, 3, 4):
            models_vO2.append((q, b))
    assert len(models_vO2) == 24

    vO2_mismatches = 0
    vO1_mismatches = 0
    vO1_models_checked = 0
    sample_rows = []

    for q, b in models_vO2:
        pts, N, tors = enumerate_ec_group(q, b)
        pred = exact_conic_counts(N, tors)
        m4, s4, sm4, ss4 = exhaustive_vO2_conics(q, b, pts)
        if (m4, s4, sm4, ss4) != (pred["M4_star"], pred["S4_star"], pred["smooth_M4_star"], pred["smooth_S4_star"]):
            vO2_mismatches += 1

        # Exhaustively verify all q^4 residual degree-5 conics for q in {5, 7, 11} (12 models)
        m5_ok = None
        if q in (5, 7, 11):
            m5, s5 = exhaustive_vO1_conics(q, b, pts)
            if (m5, s5) != (pred["M5_star"], pred["S5_star"]):
                vO1_mismatches += 1
            vO1_models_checked += 1
            m5_ok = (m5, s5)

        if b == 1:
            sample_rows.append((q, b, N, tors[2], tors[3], m4, s4, sm4, ss4, m5_ok))

    assert vO2_mismatches == 0
    assert vO1_mismatches == 0

    # Asymptotic conic splitting densities (proved):
    # - Degree-4 completely split fraction among q^3 conics: M4^*/q^3 -> 1/4! = 1/24 (~= 0.04167)
    # - Degree-5 completely split fraction among q^4 conics: M5^*/q^4 -> 1/5! = 1/120 (~= 0.00833)
    # - Factor-base harvesting rate for FB size B = r^alpha:
    #   Degree-4 conic yield per trial: (B/r)^4 / 4! = r^{4*alpha - 4} / 24
    #   Expected cost to collect B relations: O(B * (r/B)^4) = O(r^{4 - 3*alpha})
    #   Balanced with linear algebra O(B^2) = O(r^{2*alpha}): 4 - 3*alpha = 2*alpha => alpha = 4/5 => O(r^{8/5}) >> O(sqrt(r/6))!
    #   (Even with factor-base-guided sampling fixing 3 FB points to solve for 1 point via conic/secant:
    #    residual probability is B/r = r^{alpha-1}, so collecting B relations costs O(r), balanced with B^2 -> O(r^{2/3}) >> O(sqrt(r/6)).)
    elapsed_s = round(time.perf_counter() - t0, 3)

    print(f"T-0520 Exact Rational Conic-Intersection Splitting Census on j = 0 Cubics ({elapsed_s}s)")
    print(f"  v_O(C)=2 (degree-4 residual) verified across {len(models_vO2)} smooth j=0 models: {vO2_mismatches} mismatches")
    print(f"  v_O(C)=1 (degree-5 residual) verified across {vO1_models_checked} smooth j=0 models: {vO1_mismatches} mismatches")
    print("  Representative models (b = 1):")
    for q, b, N, t2, t3, m4, s4, sm4, ss4, m5_ok in sample_rows:
        m5_str = f"M5*={m5_ok[0]} S5*={m5_ok[1]}" if m5_ok is not None else "(q^4 > 20k)"
        print(f"    q={q:2d} N={N:2d} t2={t2} t3={t3} | M4*={m4:3d} S4*={s4:3d} smooth_M4*={sm4:3d} smooth_S4*={ss4:3d} | {m5_str}")

    out = {
        "ok": True,
        "vO2_models_verified": len(models_vO2),
        "vO2_mismatches": vO2_mismatches,
        "vO1_models_verified": vO1_models_checked,
        "vO1_mismatches": vO1_mismatches,
        "asymp_deg4_split_density": round(1.0 / 24.0, 6),
        "asymp_deg5_split_density": round(1.0 / 120.0, 6),
        "naive_conic_ic_exponent": 1.6,
        "guided_conic_ic_exponent": round(2.0 / 3.0, 4),
        "rho6_exponent": 0.5,
        "elapsed_s": elapsed_s,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
