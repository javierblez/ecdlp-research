#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9243 (ECDLP.R400.H1):
  - Verifies exact Z identities for Phi_2(X, Y): symmetry, j=0 and j=1728
    factorizations, and CM diagonal factorization.
  - Traverses the 2-isogeny graph Phi_2(j, j') = 0 (mod p) over p = 10007
    starting from j = 0 and j = 1728 (both F_p-rational and full F_{p^2}
    supersingular components), verifying that EVERY neighbor multiset matches
    explicit Velu 2-isogeny codomain j-invariants (including exact 3-element
    multiset agreement over F_{p^2} for every node).
  - Verifies explicit Velu 2-isogenies (and point-map homomorphisms
    phi(P + Q) = phi(P) + phi(Q), phi(T) = O) on j = 0, j = 1728, and
    20 deterministic random curves over F_{10007} with rational 2-torsion.
"""

from collections import Counter, deque
import json
import random
import sys
import time

SEED = 9243
P = 10007  # prime, P = 11 mod 12 => both j=0 and j=1728 are supersingular


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


# ---------------------------------------------------------------------------
# Modular polynomial Phi_2(X, Y) over Z, F_p, and F_{p^2} = F_p[i]/(i^2 + 1)
# (valid since P = 10007 = 3 mod 4 => -1 is a quadratic non-residue mod P)
# ---------------------------------------------------------------------------

def phi2_int(x: int, y: int) -> int:
    return (
        x ** 3
        + y ** 3
        - (x * y) ** 2
        + 1488 * (x * x * y + x * y * y)
        - 162000 * (x * x + y * y)
        + 40773375 * x * y
        + 8748000000 * (x + y)
        - 157464000000000
    )


def fp_inv(a: int) -> int:
    a %= P
    if a == 0:
        raise ZeroDivisionError("inverse of 0 in F_p")
    return pow(a, P - 2, P)


def fp_sqrt(a: int):
    """Return square root in F_p (P = 3 mod 4), or None if non-square."""
    a %= P
    if a == 0:
        return 0
    r = pow(a, (P + 1) // 4, P)
    if (r * r) % P == a:
        return min(r, P - r)
    return None


class Fp2:
    """Element a + b*i in F_{p^2} = F_p[i]/(i^2 + 1), P = 3 mod 4."""
    __slots__ = ("a", "b")

    def __init__(self, a: int, b: int = 0):
        self.a = a % P
        self.b = b % P

    def __eq__(self, other) -> bool:
        if isinstance(other, int):
            return self.a == other % P and self.b == 0
        return isinstance(other, Fp2) and self.a == other.a and self.b == other.b

    def __hash__(self) -> int:
        return hash((self.a, self.b))

    def __lt__(self, other: "Fp2") -> bool:
        return (self.b, self.a) < (other.b, other.a)

    def __repr__(self) -> str:
        return f"({self.a}+{self.b}i)"

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def is_fp(self) -> bool:
        return self.b == 0

    def __neg__(self) -> "Fp2":
        return Fp2(-self.a, -self.b)

    def __add__(self, other) -> "Fp2":
        if isinstance(other, int):
            return Fp2(self.a + other, self.b)
        return Fp2(self.a + other.a, self.b + other.b)

    def __radd__(self, other: int) -> "Fp2":
        return Fp2(self.a + other, self.b)

    def __sub__(self, other) -> "Fp2":
        if isinstance(other, int):
            return Fp2(self.a - other, self.b)
        return Fp2(self.a - other.a, self.b - other.b)

    def __rsub__(self, other: int) -> "Fp2":
        return Fp2(other - self.a, -self.b)

    def __mul__(self, other) -> "Fp2":
        if isinstance(other, int):
            return Fp2(self.a * other, self.b * other)
        return Fp2(
            self.a * other.a - self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __rmul__(self, other: int) -> "Fp2":
        return Fp2(self.a * other, self.b * other)

    def inv(self) -> "Fp2":
        norm = (self.a * self.a + self.b * self.b) % P
        if norm == 0:
            raise ZeroDivisionError("inverse of 0 in F_{p^2}")
        inorm = fp_inv(norm)
        return Fp2(self.a * inorm, -self.b * inorm)

    def __truediv__(self, other) -> "Fp2":
        if isinstance(other, int):
            return self * fp_inv(other)
        return self * other.inv()

    def __pow__(self, e: int) -> "Fp2":
        if e < 0:
            return self.inv() ** (-e)
        res = Fp2(1, 0)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res


ZERO2 = Fp2(0, 0)
ONE2 = Fp2(1, 0)


def fp2_sqrt(z: Fp2):
    """Return a square root of z in F_{p^2}, or None if non-square."""
    if z.is_zero():
        return ZERO2
    if z.b == 0:
        r = fp_sqrt(z.a)
        if r is not None:
            return Fp2(r, 0)
        r = fp_sqrt(-z.a)
        return Fp2(0, r)
    # Solve (u + v i)^2 = a + b i => u^2 - v^2 = a, 2uv = b, (u^2+v^2)^2 = a^2+b^2
    norm = (z.a * z.a + z.b * z.b) % P
    sn = fp_sqrt(norm)
    if sn is None:
        return None
    inv2 = (P + 1) // 2
    for cand in (sn, (P - sn) % P):
        u2 = ((z.a + cand) * inv2) % P
        u = fp_sqrt(u2)
        if u is not None and u != 0:
            v = (z.b * fp_inv((2 * u) % P)) % P
            res = Fp2(u, v)
            if res * res == z:
                return res
    return None


def poly_mul_fp2(f, g):
    res = [ZERO2] * (len(f) + len(g) - 1)
    for i, ci in enumerate(f):
        if not ci.is_zero():
            for j, cj in enumerate(g):
                res[i + j] = res[i + j] + ci * cj
    while len(res) > 1 and res[-1].is_zero():
        res.pop()
    return res


def poly_mod_fp2(f, g):
    f = list(f)
    while len(f) > 1 and f[-1].is_zero():
        f.pop()
    deg_g = len(g) - 1
    lc_inv = g[-1].inv()
    while len(f) - 1 >= deg_g and not (len(f) == 1 and f[0].is_zero()):
        shift = len(f) - 1 - deg_g
        coef = f[-1] * lc_inv
        for i in range(deg_g + 1):
            f[shift + i] = f[shift + i] - coef * g[i]
        while len(f) > 1 and f[-1].is_zero():
            f.pop()
    return f


def poly_gcd_fp2(a, b):
    while not (len(b) == 1 and b[0].is_zero()):
        a, b = b, poly_mod_fp2(a, b)
    lc_inv = a[-1].inv()
    return [c * lc_inv for c in a]


def poly_powmod_fp2(base, exp: int, mod_poly):
    res = [ONE2]
    b = poly_mod_fp2(base, mod_poly)
    while exp > 0:
        if exp & 1:
            res = poly_mod_fp2(poly_mul_fp2(res, b), mod_poly)
        b = poly_mod_fp2(poly_mul_fp2(b, b), mod_poly)
        exp >>= 1
    return res


def poly_eval_fp2(f, x: Fp2) -> Fp2:
    acc = ZERO2
    for c in reversed(f):
        acc = acc * x + c
    return acc


def poly_div_linear_fp2(f, r: Fp2):
    """Exact synthetic division of f(t) by (t - r)."""
    n = len(f) - 1
    q = [ZERO2] * n
    acc = f[-1]
    q[-1] = acc
    for i in range(n - 2, -1, -1):
        acc = f[i + 1] + acc * r
        q[i] = acc
    rem = f[0] + acc * r
    assert rem.is_zero(), f"Non-zero remainder {rem}"
    return q


def roots_monic_deg_le3_fp2(f, rng: random.Random):
    """Return sorted list of all roots of monic polynomial f (deg <= 3) in F_{p^2}, with multiplicity."""
    f = list(f)
    while len(f) > 1 and f[-1].is_zero():
        f.pop()
    deg = len(f) - 1
    if deg == 0:
        return []
    lc_inv = f[-1].inv()
    f = [c * lc_inv for c in f]
    if deg == 1:
        return [-f[0]]
    if deg == 2:
        # t^2 + b t + c = 0
        b, c = f[1], f[0]
        disc = b * b - 4 * c
        sd = fp2_sqrt(disc)
        if sd is None:
            return []
        inv2 = Fp2((P + 1) // 2, 0)
        r1 = (-b + sd) * inv2
        r2 = (-b - sd) * inv2
        return sorted([r1, r2])
    # deg == 3: extract roots in F_{p^2} using gcd(f, t^{p^2} - t) and Cantor-Zassenhaus
    q_size = P * P
    t_poly = [ZERO2, ONE2]
    tp2 = poly_powmod_fp2(t_poly, q_size, f)
    # tp2 - t
    diff = list(tp2)
    if len(diff) < 2:
        diff.append(ZERO2)
    diff[1] = diff[1] - ONE2
    while len(diff) > 1 and diff[-1].is_zero():
        diff.pop()
    g = poly_gcd_fp2(f, diff)
    dg = len(g) - 1
    if dg == 0:
        return []
    if dg == 1:
        r = -g[0]
        q_poly = poly_div_linear_fp2(f, r)
        return sorted([r] + roots_monic_deg_le3_fp2(q_poly, rng))
    if dg == 2:
        rs = roots_monic_deg_le3_fp2(g, rng)
        r = rs[0]
        q_poly = poly_div_linear_fp2(f, r)
        return sorted([r] + roots_monic_deg_le3_fp2(q_poly, rng))
    # dg == 3: g = f splits into 3 distinct linear factors in F_{p^2}
    # Deterministic Cantor-Zassenhaus split of degree-3 squarefree poly
    half = (q_size - 1) // 2
    for attempt in range(200):
        a0 = Fp2(rng.randrange(P), rng.randrange(P))
        lin = [a0, ONE2]
        h = poly_powmod_fp2(lin, half, g)
        h[0] = h[0] - ONE2
        while len(h) > 1 and h[-1].is_zero():
            h.pop()
        fac = poly_gcd_fp2(g, h)
        df = len(fac) - 1
        if 1 <= df <= 2:
            if df == 1:
                r = -fac[0]
                q_poly = poly_div_linear_fp2(f, r)
                return sorted([r] + roots_monic_deg_le3_fp2(q_poly, rng))
            else:
                rs = roots_monic_deg_le3_fp2(fac, rng)
                q_poly = poly_div_linear_fp2(f, rs[0])
                return sorted([rs[0]] + roots_monic_deg_le3_fp2(q_poly, rng))
    raise RuntimeError("Failed to split degree-3 polynomial in F_{p^2}")


def phi2_fp2(x: Fp2, y: Fp2) -> Fp2:
    x2 = x * x
    y2 = y * y
    return (
        x2 * x
        + y2 * y
        - x2 * y2
        + 1488 * (x2 * y + x * y2)
        - 162000 * (x2 + y2)
        + 40773375 * x * y
        + 8748000000 * (x + y)
        - 157464000000000
    )


def phi2_poly_in_y_fp2(x: Fp2):
    """Return coefficients [c0, c1, c2, c3] of Phi_2(x, Y) as a monic cubic in Y over F_{p^2}."""
    x2 = x * x
    x3 = x2 * x
    c3 = ONE2
    c2 = -x2 + 1488 * x - 162000
    c1 = 1488 * x2 + 40773375 * x + 8748000000
    c0 = x3 - 162000 * x2 + 8748000000 * x - 157464000000000
    return [c0, c1, c2, c3]


# ---------------------------------------------------------------------------
# Short Weierstrass curves, j-invariant, group law, and explicit Velu 2-isogeny
# ---------------------------------------------------------------------------

def j_invariant_fp2(a: Fp2, b: Fp2) -> Fp2:
    four_a3 = 4 * (a ** 3)
    denom = four_a3 + 27 * (b * b)
    if denom.is_zero():
        raise ValueError("Singular curve")
    return (1728 * four_a3) / denom


def curve_from_j_fp2(j: Fp2):
    """Return a short Weierstrass curve (a, b) over F_{p^2} with j(E) = j."""
    if j == ZERO2:
        return ZERO2, ONE2  # y^2 = x^3 + 1
    if j == Fp2(1728, 0):
        return Fp2(-1, 0), ZERO2  # y^2 = x^3 - x (all 3 2-torsion points in F_p)
    k = j / (Fp2(1728, 0) - j)
    return 3 * k, 2 * k


def velu_2_isogeny_fp2(a: Fp2, b: Fp2, x0: Fp2):
    """
    Explicit Velu 2-isogeny for E: y^2 = x^3 + a*x + b with kernel {O, (x0, 0)}.
    Returns (a', b', v) where:
      v = 3*x0^2 + a
      a' = a - 5*v
      b' = b - 7*x0*v
      phi(x, y) = (x + v/(x - x0), y*(1 - v/(x - x0)^2)).
    """
    check = x0 ** 3 + a * x0 + b
    assert check.is_zero(), f"x0={x0} is not a 2-torsion abscissa on ({a}, {b})"
    v = 3 * x0 * x0 + a
    w = x0 * v
    a_p = a - 5 * v
    b_p = b - 7 * w
    return a_p, b_p, v


def velu_2_map_fp2(x0: Fp2, v: Fp2, pt):
    """Evaluate Velu 2-isogeny phi at pt = (x, y) or None (infinity)."""
    if pt is None:
        return None
    x, y = pt
    if x == x0 and y.is_zero():
        return None
    dx = x - x0
    inv_dx = dx.inv()
    x_new = x + v * inv_dx
    y_new = y * (ONE2 - v * inv_dx * inv_dx)
    return (x_new, y_new)


def ec_on_curve_fp2(a: Fp2, b: Fp2, pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return y * y == x ** 3 + a * x + b


def ec_add_fp2(a: Fp2, P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if y1 + y2 == ZERO2:
            return None
        lam = (3 * x1 * x1 + a) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def random_point_fp(a: Fp2, b: Fp2, rng: random.Random):
    """Sample a random non-identity F_p-point on y^2 = x^3 + a*x + b (a, b in F_p)."""
    assert a.is_fp() and b.is_fp()
    ai, bi = a.a, b.a
    for _ in range(500):
        x = rng.randrange(P)
        rhs = (x * x * x + ai * x + bi) % P
        y = fp_sqrt(rhs)
        if y is not None and y != 0:
            if rng.randrange(2):
                y = (P - y) % P
            return (Fp2(x, 0), Fp2(y, 0))
    raise RuntimeError("Could not sample F_p point on curve")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    assert is_prime(P) and P % 12 == 11

    # 1. Exact integer polynomial checks for ECDLP.R400.H1
    z_checks = 50
    for _ in range(z_checks):
        X = rng.randint(-100000, 100000)
        Y = rng.randint(-100000, 100000)
        if phi2_int(X, Y) != phi2_int(Y, X):
            violations += 1
        if phi2_int(0, Y) != (Y - 54000) ** 3:
            violations += 1
        if phi2_int(1728, Y) != (Y - 1728) * (Y - 287496) ** 2:
            violations += 1
        if phi2_int(X, X) != -(X - 1728) * (X - 8000) * (X + 3375) ** 2:
            violations += 1

    # 2. Traverse full supersingular 2-isogeny graph over F_{p^2} starting from j=0 and j=1728
    #    (and track the F_p-rational subgraph as well)
    j0 = ZERO2
    j1728 = Fp2(1728, 0)
    visited = set()
    queue = deque([j0, j1728])
    visited.add(j0)
    visited.add(j1728)

    ss_nodes = 0
    ss_fp_nodes = 0
    ss_edges_checked = 0
    ss_fp_edges_checked = 0
    ss_multiset_matches = 0
    j0_neighbors_mod_p = None
    j1728_neighbors_mod_p = None

    while queue:
        j_cur = queue.popleft()
        ss_nodes += 1
        if j_cur.is_fp():
            ss_fp_nodes += 1

        # Roots of Phi_2(j_cur, Y) = 0 in F_{p^2} (with multiplicity)
        poly_y = phi2_poly_in_y_fp2(j_cur)
        phi2_roots = roots_monic_deg_le3_fp2(poly_y, rng)
        if len(phi2_roots) != 3:
            violations += 1
        for r in phi2_roots:
            if not phi2_fp2(j_cur, r).is_zero():
                violations += 1

        # Explicit curve E with j(E) = j_cur and all 3 2-torsion roots in F_{p^2}
        a, b = curve_from_j_fp2(j_cur)
        if j_invariant_fp2(a, b) != j_cur:
            violations += 1
        tors2_poly = [b, a, ZERO2, ONE2]
        x0_roots = roots_monic_deg_le3_fp2(tors2_poly, rng)
        if len(x0_roots) != 3:
            violations += 1

        velu_js = []
        for x0 in x0_roots:
            a_p, b_p, _ = velu_2_isogeny_fp2(a, b, x0)
            j_p = j_invariant_fp2(a_p, b_p)
            velu_js.append(j_p)
            if not phi2_fp2(j_cur, j_p).is_zero():
                violations += 1
            if not phi2_fp2(j_p, j_cur).is_zero():
                violations += 1
            ss_edges_checked += 1
            if j_cur.is_fp() and j_p.is_fp():
                ss_fp_edges_checked += 1

        velu_js_sorted = sorted(velu_js)
        if velu_js_sorted == phi2_roots:
            ss_multiset_matches += 1
        else:
            violations += 1

        if j_cur == j0:
            j0_neighbors_mod_p = [r.a for r in velu_js_sorted]
            if j0_neighbors_mod_p != [54000 % P] * 3:
                violations += 1
        if j_cur == j1728:
            j1728_neighbors_mod_p = [r.a for r in velu_js_sorted]
            if j1728_neighbors_mod_p != sorted([1728 % P, 287496 % P, 287496 % P]):
                violations += 1

        for nbr in phi2_roots:
            if nbr not in visited:
                visited.add(nbr)
                queue.append(nbr)

    # Also verify F_p-rational subgraph BFS starting from j=0 and j=1728 independently
    fp_only_visited = set([j0, j1728])
    fp_queue = deque([j0, j1728])
    fp_only_edges = 0
    while fp_queue:
        jc = fp_queue.popleft()
        roots_y = roots_monic_deg_le3_fp2(phi2_poly_in_y_fp2(jc), rng)
        fp_roots = [r for r in roots_y if r.is_fp()]
        for r in fp_roots:
            fp_only_edges += 1
            if r not in fp_only_visited:
                fp_only_visited.add(r)
                fp_queue.append(r)

    # Verify explicit homomorphism phi(P+Q) = phi(P)+phi(Q) on j=0 (y^2=x^3+1) and j=1728 (y^2=x^3-x)
    special_hom_checks = 0
    for (a_s, b_s, x0_s) in [
        (ZERO2, ONE2, Fp2(-1, 0)),      # j=0, unique F_p 2-torsion (-1, 0)
        (Fp2(-1, 0), ZERO2, ZERO2),     # j=1728, (0, 0) -> j'=1728
        (Fp2(-1, 0), ZERO2, ONE2),      # j=1728, (1, 0) -> j'=287496 mod p
        (Fp2(-1, 0), ZERO2, Fp2(-1, 0)),  # j=1728, (-1, 0) -> j'=287496 mod p
    ]:
        a_p, b_p, v = velu_2_isogeny_fp2(a_s, b_s, x0_s)
        if velu_2_map_fp2(x0_s, v, (x0_s, ZERO2)) is not None:
            violations += 1
        for _ in range(10):
            P1 = random_point_fp(a_s, b_s, rng)
            P2 = random_point_fp(a_s, b_s, rng)
            P12 = ec_add_fp2(a_s, P1, P2)
            Q1 = velu_2_map_fp2(x0_s, v, P1)
            Q2 = velu_2_map_fp2(x0_s, v, P2)
            Q12 = velu_2_map_fp2(x0_s, v, P12)
            if not (ec_on_curve_fp2(a_p, b_p, Q1) and ec_on_curve_fp2(a_p, b_p, Q2) and ec_on_curve_fp2(a_p, b_p, Q12)):
                violations += 1
            if ec_add_fp2(a_p, Q1, Q2) != Q12:
                violations += 1
            special_hom_checks += 1

    # 3. 20 deterministic random curves over F_{10007} with rational 2-torsion (j not in {0, 1728})
    random_curves_target = 20
    seen_random_j = set()
    random_curves_checked = 0
    random_rational_isogenies_checked = 0
    random_full_3_multiset_matches = 0
    random_hom_checks = 0
    random_full_torsion_curves = 0

    while random_curves_checked < random_curves_target:
        a_int = rng.randrange(1, P)
        x0_int = rng.randrange(P)
        b_int = (-(x0_int ** 3 + a_int * x0_int)) % P
        disc = (4 * pow(a_int, 3, P) + 27 * pow(b_int, 2, P)) % P
        if disc == 0:
            continue
        a_f, b_f = Fp2(a_int, 0), Fp2(b_int, 0)
        j_val = j_invariant_fp2(a_f, b_f)
        if j_val in (j0, j1728) or j_val.a in seen_random_j:
            continue
        seen_random_j.add(j_val.a)

        # Find all 3 roots of x^3 + a*x + b in F_{p^2} (since x0 in F_p, the remaining quadratic splits in F_{p^2})
        tors_roots = roots_monic_deg_le3_fp2([b_f, a_f, ZERO2, ONE2], rng)
        if len(tors_roots) != 3:
            violations += 1
        fp_tors_roots = [r for r in tors_roots if r.is_fp()]
        if len(fp_tors_roots) == 3:
            random_full_torsion_curves += 1
        assert Fp2(x0_int, 0) in fp_tors_roots

        # Compare full 3-element multiset of Velu codomain j-invariants vs Phi_2(j, Y) roots in F_{p^2}
        phi2_roots = roots_monic_deg_le3_fp2(phi2_poly_in_y_fp2(j_val), rng)
        velu_all = []
        for r in tors_roots:
            a_p, b_p, v = velu_2_isogeny_fp2(a_f, b_f, r)
            j_p = j_invariant_fp2(a_p, b_p)
            velu_all.append(j_p)
            if not phi2_fp2(j_val, j_p).is_zero():
                violations += 1
            if r.is_fp():
                random_rational_isogenies_checked += 1
                # Homomorphism verification on 5 pairs per rational 2-isogeny
                if velu_2_map_fp2(r, v, (r, ZERO2)) is not None:
                    violations += 1
                for _ in range(5):
                    P1 = random_point_fp(a_f, b_f, rng)
                    P2 = random_point_fp(a_f, b_f, rng)
                    Q1 = velu_2_map_fp2(r, v, P1)
                    Q2 = velu_2_map_fp2(r, v, P2)
                    Q12 = velu_2_map_fp2(r, v, ec_add_fp2(a_f, P1, P2))
                    if not (ec_on_curve_fp2(a_p, b_p, Q1) and ec_on_curve_fp2(a_p, b_p, Q2) and ec_on_curve_fp2(a_p, b_p, Q12)):
                        violations += 1
                    if ec_add_fp2(a_p, Q1, Q2) != Q12:
                        violations += 1
                    random_hom_checks += 1

        if sorted(velu_all) == phi2_roots:
            random_full_3_multiset_matches += 1
        else:
            violations += 1

        random_curves_checked += 1

    # Also verify supersingular node count matches Eichler-Deuring mass formula floor(p/12) + e
    # For p = 10007 = 11 mod 12: #SS(F_{p^2}) = (p - 11)/12 + 2 = 833 + 2 = 835!
    expected_ss_count = (P - 11) // 12 + 2
    ss_count_matches_deuring = (ss_nodes == expected_ss_count)
    if not ss_count_matches_deuring:
        violations += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9243 elapsed_s={elapsed:.4f}\n")

    result = {
        "seed": SEED,
        "p": P,
        "p_mod_12": P % 12,
        "z_identity_checks": z_checks,
        "j0_mod_p_neighbors": j0_neighbors_mod_p,
        "j1728_mod_p_neighbors": j1728_neighbors_mod_p,
        "j0_expected_54000_mod_p": 54000 % P,
        "j1728_expected_287496_mod_p": 287496 % P,
        "ss_graph_nodes_fp2": ss_nodes,
        "ss_graph_expected_deuring": expected_ss_count,
        "ss_count_matches_deuring": ss_count_matches_deuring,
        "ss_graph_nodes_fp": ss_fp_nodes,
        "ss_fp_bfs_reachable_from_0_1728": len(fp_only_visited),
        "ss_fp_bfs_directed_edges": fp_only_edges,
        "ss_graph_directed_edges_checked": ss_edges_checked,
        "ss_graph_fp_edges_checked": ss_fp_edges_checked,
        "ss_graph_velu_multiset_matches": ss_multiset_matches,
        "special_j_hom_checks": special_hom_checks,
        "random_curves_checked": random_curves_checked,
        "random_full_2torsion_curves": random_full_torsion_curves,
        "random_rational_isogenies_checked": random_rational_isogenies_checked,
        "random_full_3_multiset_matches": random_full_3_multiset_matches,
        "random_hom_checks": random_hom_checks,
        "violations": violations,
        "all_checks_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
