"""
Exact pure-Python verification of the Translation-Equivariance Dichotomy,
PGL_2(F_{p^e}) Embedding-Degree Obstruction, and Approximate Algebraic
Homomorphism Degree Barrier for general prime-field ECDLP (Task T-0001).

Pure Python standard library only. Deterministic, zero external dependencies.
Prints a single JSON object to stdout for automated reproduction checking.
"""

import json
import math
import random
import time


# =============================================================================
# 1. Exact F_p and F_{p^2} arithmetic
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod_p(a: int, p: int):
    """Tonelli-Shanks square root mod odd prime p, or None if non-residue."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_non_square(p: int) -> int:
    for u in range(2, p):
        if legendre(u, p) == -1:
            return u
    raise RuntimeError("No non-square found")


class Fp2:
    """Quadratic extension F_{p^2} = F_p[w]/(w^2 - nu) where nu is non-square."""
    __slots__ = ("p", "nu")

    def __init__(self, p: int, nu: int):
        self.p = p
        self.nu = nu

    def add(self, a, b):
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def sub(self, a, b):
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def neg(self, a):
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p)

    def mul(self, a, b):
        p = self.p
        return (
            (a[0] * b[0] + self.nu * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p,
        )

    def inv(self, a):
        p = self.p
        norm = (a[0] * a[0] - self.nu * a[1] * a[1]) % p
        if norm == 0:
            raise ZeroDivisionError("Zero in Fp2")
        inv_n = pow(norm, p - 2, p)
        return ((a[0] * inv_n) % p, (-a[1] * inv_n) % p)

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def pow(self, a, e: int):
        res = (1, 0)
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def is_zero(self, a) -> bool:
        return a[0] == 0 and a[1] == 0

    def sqrt(self, a):
        """Square root in F_{p^2}, or None if non-square."""
        p = self.p
        if a == (0, 0):
            return (0, 0)
        if a[1] == 0:
            r = sqrt_mod_p(a[0], p)
            if r is not None:
                return (r, 0)
            # a[0] = nu * c^2 => sqrt = c*w
            c = sqrt_mod_p((a[0] * pow(self.nu, p - 2, p)) % p, p)
            return (0, c) if c is not None else None
        # Solve (u + v w)^2 = a0 + a1 w => u^2 + nu v^2 = a0, 2uv = a1
        # Norm: (u^2 - nu v^2)^2 = a0^2 - nu a1^2
        norm = (a[0] * a[0] - self.nu * a[1] * a[1]) % p
        s = sqrt_mod_p(norm, p)
        if s is None:
            return None
        inv2 = (p + 1) // 2
        for sign in (s, (-s) % p):
            u2 = ((a[0] + sign) * inv2) % p
            u = sqrt_mod_p(u2, p)
            if u is not None and u != 0:
                v = (a[1] * pow((2 * u) % p, p - 2, p)) % p
                if self.mul((u, v), (u, v)) == a:
                    return (u, v)
        return None


# =============================================================================
# 2. Exact Elliptic Curve arithmetic over F_p and F_{p^2}
# =============================================================================

class CurveFp:
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        disc = (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p
        if disc == 0:
            raise ValueError("Singular curve")
        self.nu = find_non_square(p)
        self.fp2 = Fp2(p, self.nu)

    def j_invariant(self) -> int:
        p = self.p
        num = (1728 * 4 * pow(self.a, 3, p)) % p
        den = (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p
        return (num * pow(den, p - 2, p)) % p

    def is_on_curve(self, P) -> bool:
        if P is None:
            return True
        x, y = P
        p = self.p
        return (y * y - (x * x * x + self.a * x + self.b)) % p == 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P):
        if k == 0 or P is None:
            return None
        if k < 0:
            P = self.neg(P)
            k = -k
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R

    def all_points_fp(self):
        pts = [None]
        p = self.p
        for x in range(p):
            rhs = (x * x * x + self.a * x + self.b) % p
            if rhs == 0:
                pts.append((x, 0))
            else:
                y = sqrt_mod_p(rhs, p)
                if y is not None:
                    pts.append((x, y))
                    pts.append((x, (p - y) % p))
        return pts

    def add_fp2(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        F = self.fp2
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if F.is_zero(F.add(y1, y2)):
                return None
            num = F.add(F.mul((3 % self.p, 0), F.mul(x1, x1)), (self.a, 0))
            den = F.mul((2 % self.p, 0), y1)
            lam = F.div(num, den)
        else:
            lam = F.div(F.sub(y2, y1), F.sub(x2, x1))
        x3 = F.sub(F.sub(F.mul(lam, lam), x1), x2)
        y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
        return (x3, y3)

    def sample_fp2_points_outside(self, excluded_x_fp, count: int, seed: int):
        """Deterministically sample points in E(F_{p^2}) with x not in F_p."""
        F = self.fp2
        p = self.p
        rng = random.Random(seed)
        pts = []
        seen = set()
        # First scan structured non-Fp x-values (x0, x1) with x1 != 0
        for x1 in range(1, p):
            for x0 in range(p):
                x = (x0, x1)
                if x in seen:
                    continue
                rhs = F.add(
                    F.add(F.mul(F.mul(x, x), x), F.mul((self.a, 0), x)),
                    (self.b, 0),
                )
                y = F.sqrt(rhs)
                if y is not None:
                    seen.add(x)
                    pts.append((x, y))
                    if len(pts) >= count:
                        return pts
                    if not F.is_zero(y):
                        pts.append((x, F.neg(y)))
                        if len(pts) >= count:
                            return pts
        return pts


def factor_int(n: int):
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def point_order(E: CurveFp, P, group_order: int) -> int:
    if P is None:
        return 1
    ord_p = group_order
    for q in factor_int(group_order):
        while ord_p % q == 0 and E.mul(ord_p // q, P) is None:
            ord_p //= q
    return ord_p


def embedding_degree(p: int, r: int):
    if p % r == 0:
        return 0  # anomalous
    k = 1
    cur = p % r
    while cur != 1:
        cur = (cur * p) % r
        k += 1
    return k


# =============================================================================
# 3. Exact Linear Algebra & Polynomial Arithmetic over F_p
# =============================================================================

def mat_mul_mod(A, B, p: int):
    n = len(A)
    m = len(B[0])
    k = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            v = Ai[t]
            if v:
                Bt = B[t]
                for j in range(m):
                    Ci[j] = (Ci[j] + v * Bt[j]) % p
    return C


def mat_pow_mod(A, e: int, p: int):
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in A]
    while e > 0:
        if e & 1:
            res = mat_mul_mod(res, base, p)
        base = mat_mul_mod(base, base, p)
        e >>= 1
    return res


def rref_mod(M, p: int):
    """Return (RREF matrix, pivot columns)."""
    A = [row[:] for row in M]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    pivots = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = None
        for i in range(r, rows):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_v = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv_v) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(cols)]
        pivots.append(c)
        r += 1
    return A, pivots


def nullspace_mod(M, p: int):
    """Basis vectors of {v : M v = 0} over F_p."""
    R, pivots = rref_mod(M, p)
    cols = len(M[0]) if M else 0
    piv_set = set(pivots)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * cols
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            vec[pc] = (-R[row_idx][fc]) % p
        basis.append(vec)
    return basis


def solve_linear_mod(A, b, p: int):
    """Solve A x = b over F_p. Returns a solution vector or None."""
    rows = len(A)
    cols = len(A[0])
    aug = [A[i][:] + [b[i] % p] for i in range(rows)]
    R, pivots = rref_mod(aug, p)
    if cols in pivots:
        return None
    x = [0] * cols
    for row_idx, pc in enumerate(pivots):
        x[pc] = R[row_idx][cols]
    return x


def poly_trim(f, p: int):
    f = [c % p for c in f]
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_mul(a, b, p: int):
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                res[i + j] = (res[i + j] + ca * cb) % p
    return poly_trim(res, p)


def poly_divmod(a, b, p: int):
    a = poly_trim(a[:], p)
    b = poly_trim(b[:], p)
    if b == [0]:
        raise ZeroDivisionError
    deg_b = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    q = [0] * max(1, len(a) - deg_b)
    while len(a) - 1 >= deg_b and a != [0]:
        shift = len(a) - 1 - deg_b
        coef = (a[-1] * inv_lc) % p
        q[shift] = coef
        for i in range(deg_b + 1):
            a[shift + i] = (a[shift + i] - coef * b[i]) % p
        a = poly_trim(a, p)
    return poly_trim(q, p), a


def poly_gcd(a, b, p: int):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b != [0]:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    inv_lc = pow(a[-1], p - 2, p)
    return [(c * inv_lc) % p for c in a]


def poly_powmod(base, e: int, mod, p: int):
    res = [1]
    b = poly_divmod(base, mod, p)[1]
    while e > 0:
        if e & 1:
            res = poly_divmod(poly_mul(res, b, p), mod, p)[1]
        b = poly_divmod(poly_mul(b, b, p), mod, p)[1]
        e >>= 1
    return res


def has_factor_of_degree_le2(poly, p: int):
    """Check if monic squarefree poly over F_p has any factor of degree 1 or 2."""
    # gcd(poly, t^p - t) detects degree-1 factors
    tp = poly_powmod([0, 1], p, poly, p)
    g1 = poly_gcd(poly, [(tp[i] if i < len(tp) else 0) - (1 if i == 1 else 0) for i in range(max(len(tp), 2))], p)
    deg1 = len(g1) - 1
    # gcd(poly, t^{p^2} - t) detects degree-1 and degree-2 factors
    tp2 = poly_powmod([0, 1], p * p, poly, p)
    g2 = poly_gcd(poly, [(tp2[i] if i < len(tp2) else 0) - (1 if i == 1 else 0) for i in range(max(len(tp2), 2))], p)
    deg2 = len(g2) - 1
    return deg1, deg2


def find_quadratic_factor_cyclotomic(r: int, p: int):
    """
    When r | (p + 1) (k=2), (t^r - 1)/(t - 1) splits into (r-1)/2 irreducible
    quadratics t^2 - s*t + 1 over F_p. Find one deterministically via zeta in F_{p^2}.
    """
    nu = find_non_square(p)
    F = Fp2(p, nu)
    # Find an element of order r in F_{p^2}^* (since r | p^2 - 1)
    exp = (p * p - 1) // r
    for a0 in range(1, p):
        for a1 in range(1, p):
            z = F.pow((a0, a1), exp)
            if z != (1, 0):
                # trace = z + z^p = 2 * z[0] mod p, norm = z^{p+1} = 1
                s = (2 * z[0]) % p
                # Verify z^2 - s*z + 1 = 0
                chk = F.add(F.sub(F.mul(z, z), F.mul((s, 0), z)), (1, 0))
                if chk == (0, 0):
                    return [1, (-s) % p, 1]  # 1 - s*t + t^2
    raise RuntimeError("No quadratic factor found for k=2")


# =============================================================================
# 4. Riemann-Roch Basis L(D*O), Translation Operator on V = L(sum jT), Velu
# =============================================================================

def rr_basis_specs(D: int):
    """
    Standard pole-order basis of L(D*O) of dimension D (for D >= 1):
    pole orders 0, 2, 3, 4, ..., D:
      order 0 -> (0, 0) [1]
      order 2m -> (m, 0) [x^m]
      order 2m+3 -> (m, 1) [x^m y]
    """
    specs = [(0, 0)]
    for pole in range(2, D + 1):
        if pole % 2 == 0:
            specs.append((pole // 2, 0))
        else:
            specs.append(((pole - 3) // 2, 1))
    return specs


def eval_rr_basis_fp(specs, P, p: int):
    x, y = P
    out = []
    for deg_x, deg_y in specs:
        v = pow(x, deg_x, p)
        if deg_y:
            v = (v * y) % p
        out.append(v)
    return out


def eval_rr_basis_fp2(specs, P, F: Fp2):
    x, y = P
    out = []
    for deg_x, deg_y in specs:
        v = F.pow(x, deg_x)
        if deg_y:
            v = F.mul(v, y)
        out.append(v)
    return out


def eval_H_fp2(x_orbit, x, F: Fp2):
    """Evaluate H(x) = prod_{x_j in x_orbit} (x - x_j) in F_{p^2}."""
    val = (1, 0)
    for xj in x_orbit:
        val = F.mul(val, F.sub(x, (xj, 0)))
    return val


def eval_H_fp(x_orbit, x: int, p: int) -> int:
    val = 1
    for xj in x_orbit:
        val = (val * (x - xj)) % p
    return val


def build_translation_matrix_on_V(E: CurveFp, T, r: int):
    """
    Build the exact r x r matrix A_T over F_p of the translation operator
    (tau_T f)(R) = f(R + T) acting on the r-dimensional F_p-vector space
    V = L(sum_{j=0}^{r-1} (jT)) = { g / H(x) : g in L(r*O) },
    using exact F_p-linear constraints from F_{p^2}-point evaluations.

    Convention: for basis e_0, ..., e_{r-1} of V,
      (tau_T e_j)(R) = sum_{i=0}^{r-1} A_T[i][j] * e_i(R),
    so if f = sum c_j e_j has coordinate vector c, then tau_T(f) has coordinates A_T * c.
    """
    p = E.p
    F = E.fp2
    specs = rr_basis_specs(r)
    assert len(specs) == r

    # Orbit x-coordinates {x(jT) : 1 <= j <= (r-1)/2}
    orbit_pts = []
    cur = T
    for _ in range(r - 1):
        orbit_pts.append(cur)
        cur = E.add(cur, T)
    assert cur is None
    x_orbit = sorted({pt[0] for pt in orbit_pts})
    assert len(x_orbit) == (r - 1) // 2

    # Lift T to F_{p^2}
    T_fp2 = ((T[0], 0), (T[1], 0))

    # Sample enough points in E(F_{p^2}) \ E(F_p) to uniquely determine A_T over F_p
    sample_pts = E.sample_fp2_points_outside(set(x_orbit), count=r + 12, seed=1000 + p * 31 + r)
    assert len(sample_pts) >= r + 4

    # Build M_eval (2*m x r over F_p) for e_i(R) and RHS for e_j(R + T)
    rows_lhs = []
    rhs_cols = [[] for _ in range(r)]
    for R in sample_pts[: r + 4]:
        RT = E.add_fp2(R, T_fp2)
        hR = eval_H_fp2(x_orbit, R[0], F)
        hRT = eval_H_fp2(x_orbit, RT[0], F)
        bR = eval_rr_basis_fp2(specs, R, F)
        bRT = eval_rr_basis_fp2(specs, RT, F)
        eR = [F.div(v, hR) for v in bR]
        eRT = [F.div(v, hRT) for v in bRT]
        # Real (coord 0) and imag (coord 1) parts over F_p
        rows_lhs.append([v[0] for v in eR])
        rows_lhs.append([v[1] for v in eR])
        for j in range(r):
            rhs_cols[j].append(eRT[j][0])
            rhs_cols[j].append(eRT[j][1])

    # Solve rows_lhs * col_j = rhs_cols[j] for each j = 0..r-1
    A_T = [[0] * r for _ in range(r)]
    for j in range(r):
        col = solve_linear_mod(rows_lhs, rhs_cols[j], p)
        if col is None:
            raise RuntimeError("Translation matrix solve failed")
        for i in range(r):
            A_T[i][j] = col[i]
    return A_T, specs, x_orbit, orbit_pts


def eval_V_func_fp2(coeffs, specs, x_orbit, R, F: Fp2):
    bR = eval_rr_basis_fp2(specs, R, F)
    num = (0, 0)
    for c, v in zip(coeffs, bR):
        if c:
            num = F.add(num, F.mul((c, 0), v))
    den = eval_H_fp2(x_orbit, R[0], F)
    return F.div(num, den)


def eval_poly_L_fp(coeffs, specs, P, p: int) -> int:
    bP = eval_rr_basis_fp(specs, P, p)
    s = 0
    for c, v in zip(coeffs, bP):
        s = (s + c * v) % p
    return s


def velu_x_isogeny_fp2(E: CurveFp, orbit_pts, R, F: Fp2):
    """
    Exact Velu formula for x-coordinate of the quotient r-isogeny
    pi : E -> E / <T> (r odd), evaluated at R in E(F_{p^2}) \ <T>.
    Formula: x(pi(R)) = x(R) + sum_{Q in S_+} ( t_Q / (x(R) - x(Q)) + u_Q / (x(R) - x(Q))^2 )
    where S_+ contains one representative from each {Q, -Q} in <T>\{O},
    t_Q = 2*(3 x_Q^2 + a), u_Q = 4 y_Q^2.
    """
    p = E.p
    # Deduplicate {Q, -Q} by x-coordinate
    reps = {}
    for Q in orbit_pts:
        if Q[0] not in reps:
            reps[Q[0]] = Q
    xR = R[0]
    acc = xR
    for xQ, Q in reps.items():
        yQ = Q[1]
        tQ = (2 * (3 * xQ * xQ + E.a)) % p
        uQ = (4 * yQ * yQ) % p
        dx = F.sub(xR, (xQ, 0))
        inv_dx = F.inv(dx)
        inv_dx2 = F.mul(inv_dx, inv_dx)
        term = F.add(F.mul((tQ, 0), inv_dx), F.mul((uQ, 0), inv_dx2))
        acc = F.add(acc, term)
    return acc


def verify_spectral_and_tightness_suite():
    """
    Construct deterministic curves spanning all 5 structural regimes:
      A: general prime-order h=1, k>=3 (both r<p and r>p)
      B: general composite cofactor h>1, k>=3
      C: k=1 (r | p-1) -> exact degree-r multiplicative eigenfunction over F_p
      D: k=2 (r | p+1, ordinary) -> exact degree-r PGL_2(F_p) Mobius function
      E: anomalous r=p -> exact degree-p Artin-Schreier additive function
    """
    suite = []

    def find_curve(label, p_candidates, predicate):
        for p in p_candidates:
            for a in range(1, min(p, 25)):
                for b in range(1, min(p, 25)):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    E = CurveFp(p, a, b)
                    pts = E.all_points_fp()
                    N = len(pts)
                    facs = factor_int(N)
                    for r in sorted(facs.keys(), reverse=True):
                        if r < 5:
                            continue
                        h = N // r
                        k = embedding_degree(p, r)
                        j = E.j_invariant()
                        if predicate(p, a, b, N, r, h, k, j):
                            # Find a generator P of order r
                            for Q in pts[1:]:
                                P = E.mul(h, Q)
                                if P is not None and point_order(E, P, N) == r:
                                    return (label, E, P, N, r, h, k, j)
        raise RuntimeError(f"Curve not found for {label}")

    primes = [p for p in range(7, 130) if is_prime(p)]

    # Regime A1: general h=1, r<p, k>=3, j not in {0, 1728}
    suite.append(find_curve(
        "A1_general_h1_r_lt_p", [p for p in primes if p >= 17],
        lambda p, a, b, N, r, h, k, j: h == 1 and r < p and k >= 3 and j not in (0, 1728 % p)
    ))
    # Regime A2: general h=1, r>p, k>=3, j not in {0, 1728}
    suite.append(find_curve(
        "A2_general_h1_r_gt_p", [p for p in primes if p >= 19],
        lambda p, a, b, N, r, h, k, j: h == 1 and r > p and k >= 3 and j not in (0, 1728 % p)
    ))
    # Regime A3: larger general h=1, k>=3
    suite.append(find_curve(
        "A3_general_h1_larger", [p for p in primes if p >= 37],
        lambda p, a, b, N, r, h, k, j: h == 1 and r >= 31 and k >= 6 and j not in (0, 1728 % p)
    ))
    # Regime B1: cofactor h>1, k>=3
    suite.append(find_curve(
        "B1_cofactor_h_gt_1", [p for p in primes if p >= 29],
        lambda p, a, b, N, r, h, k, j: h >= 3 and r >= 11 and k >= 3 and j not in (0, 1728 % p)
    ))
    # Regime C1 & C2: k=1 (r | p-1)
    suite.append(find_curve(
        "C1_mov_k1", [p for p in primes if p >= 19],
        lambda p, a, b, N, r, h, k, j: k == 1 and r >= 7
    ))
    suite.append(find_curve(
        "C2_mov_k1_larger", [p for p in primes if p >= 29],
        lambda p, a, b, N, r, h, k, j: k == 1 and r >= 11
    ))
    # Regime D1 & D2: k=2 (r | p+1), ordinary (t != 0, i.e., N != p+1)
    suite.append(find_curve(
        "D1_mov_k2_ordinary", [p for p in primes if p >= 13],
        lambda p, a, b, N, r, h, k, j: k == 2 and r >= 7 and N != p + 1
    ))
    suite.append(find_curve(
        "D2_mov_k2_ordinary_larger", [p for p in primes if p >= 23],
        lambda p, a, b, N, r, h, k, j: k == 2 and r >= 11 and N != p + 1
    ))
    # Regime E1 & E2: anomalous r=p (#E = p)
    suite.append(find_curve(
        "E1_anomalous_r_eq_p", [p for p in primes if p >= 7],
        lambda p, a, b, N, r, h, k, j: r == p and h == 1
    ))
    suite.append(find_curve(
        "E2_anomalous_r_eq_p_larger", [p for p in primes if p >= 13],
        lambda p, a, b, N, r, h, k, j: r == p and h == 1
    ))

    results = []
    total_fp2_checks = 0

    for label, E, P, N, r, h, k, j in suite:
        p = E.p
        F = E.fp2
        A_T, specs, x_orbit, orbit_pts = build_translation_matrix_on_V(E, P, r)

        # 1. Verify A_T^r == I_r
        Ar = mat_pow_mod(A_T, r, p)
        id_r = [[1 if i == idx else 0 for idx in range(r)] for i in range(r)]
        assert Ar == id_r, f"A_T^r != I on {label}"

        # 2. Verify dim ker(A_T - I) == 1 (only constants are tau_T-invariant in degree <= r)
        A_minus_I = [[(A_T[i][col] - (1 if i == col else 0)) % p for col in range(r)] for i in range(r)]
        ker1 = nullspace_mod(A_minus_I, p)
        assert len(ker1) == 1, f"Expected 1D invariant subspace, got {len(ker1)} on {label}"

        # 3. Verify factorization structure of (t^r - 1)/(t - 1) over F_p
        cyclotomic = [1] * r  # 1 + t + ... + t^{r-1}
        if r != p:
            deg1_fac, deg2_fac = has_factor_of_degree_le2(cyclotomic, p)
            if k == 1:
                assert deg1_fac == r - 1
            elif k == 2:
                assert deg1_fac == 0 and deg2_fac == r - 1
            else:
                assert deg1_fac == 0 and deg2_fac == 0
        else:
            deg1_fac, deg2_fac = r - 1, r - 1  # (t-1)^{p-1}

        # Sample verification points in E(F_{p^2}) \ E(F_p) (> 2r points proves rational identity!)
        check_count = 2 * r + 15
        ver_pts = E.sample_fp2_points_outside(set(x_orbit), count=check_count, seed=9000 + p * 17 + r)
        assert len(ver_pts) >= 2 * r + 1
        P_fp2 = ((P[0], 0), (P[1], 0))

        # 4. Regime-specific exact tightness construction & verification
        tightness = {}

        # Always verify Velu exact degree-2r trivial equivariance (M = id)
        velu_matches = 0
        for R in ver_pts:
            RT = E.add_fp2(R, P_fp2)
            v1 = velu_x_isogeny_fp2(E, orbit_pts, R, F)
            v2 = velu_x_isogeny_fp2(E, orbit_pts, RT, F)
            assert v1 == v2, f"Velu invariance failed on {label}"
            velu_matches += 1
        total_fp2_checks += velu_matches
        tightness["velu_deg_2r_verified_pts"] = velu_matches

        if k == 1:
            # Find primitive r-th root zeta in F_p^*
            zeta = None
            for g in range(2, p):
                z = pow(g, (p - 1) // r, p)
                if z != 1:
                    zeta = z
                    break
            assert zeta is not None
            M_mat = [[(A_T[i][col] - (zeta if i == col else 0)) % p for col in range(r)] for i in range(r)]
            eig_basis = nullspace_mod(M_mat, p)
            assert len(eig_basis) == 1
            vec = eig_basis[0]
            # Confirm genuine degree r: numerator does not vanish at any orbit point jT
            pole_nonzeros = sum(1 for Q in orbit_pts if eval_poly_L_fp(vec, specs, Q, p) != 0)
            assert pole_nonzeros == r - 1
            assert vec[-1] != 0  # pole at O is order r - (r-1) = 1
            # Verify f(R + P) = zeta * f(R) at all ver_pts (> 2r points => algebraic identity!)
            for R in ver_pts:
                RT = E.add_fp2(R, P_fp2)
                fR = eval_V_func_fp2(vec, specs, x_orbit, R, F)
                fRT = eval_V_func_fp2(vec, specs, x_orbit, RT, F)
                assert fRT == F.mul((zeta, 0), fR)
            total_fp2_checks += len(ver_pts)
            tightness["exact_deg_r_type"] = "k1_multiplicative_eigenfunction"
            tightness["zeta"] = zeta
            tightness["verified_fp2_pts"] = len(ver_pts)
            tightness["verified_degree"] = r

        elif k == 2:
            # Find irreducible quadratic factor q(t) = 1 - s*t + t^2 of (t^r-1)/(t-1)
            q_poly = find_quadratic_factor_cyclotomic(r, p)
            s_val = (-q_poly[1]) % p
            # Compute q(A_T) = A_T^2 - s*A_T + I
            A2 = mat_mul_mod(A_T, A_T, p)
            Qmat = [
                [(A2[i][col] - s_val * A_T[i][col] + (1 if i == col else 0)) % p for col in range(r)]
                for i in range(r)
            ]
            W_basis = nullspace_mod(Qmat, p)
            assert len(W_basis) == 2
            # u = W_basis[0], v = A_T * u (since q(t) is irreducible, u and A_T u span W!)
            u = W_basis[0]
            v = [sum(A_T[i][col] * u[col] for col in range(r)) % p for i in range(r)]
            # Then tau_T(u) = v and tau_T(v) = A_T^2 u = s*v - u
            # So for f = u / v: f(R + P) = v / (s*v - u) = 1 / (s - f(R)) = M(f(R))
            # with M = [[0, 1], [-1, s]] in PGL_2(F_p)
            M_pgl = [[0, 1], [(-1) % p, s_val]]
            # Verify projective order of M_pgl is r
            Mr = mat_pow_mod(M_pgl, r, p)
            assert Mr[0][1] == 0 and Mr[1][0] == 0 and Mr[0][0] == Mr[1][1] and Mr[0][0] != 0
            # Verify f(R + P) = M(f(R)) on all non-pole ver_pts (> 2r points => exact algebraic identity!)
            k2_checked = 0
            for R in ver_pts:
                RT = E.add_fp2(R, P_fp2)
                uR = eval_V_func_fp2(u, specs, x_orbit, R, F)
                vR = eval_V_func_fp2(v, specs, x_orbit, R, F)
                uRT = eval_V_func_fp2(u, specs, x_orbit, RT, F)
                vRT = eval_V_func_fp2(v, specs, x_orbit, RT, F)
                if F.is_zero(vR) or F.is_zero(vRT):
                    continue
                fR = F.div(uR, vR)
                fRT = F.div(uRT, vRT)
                MfR = F.div((1, 0), F.sub((s_val, 0), fR))
                assert fRT == MfR
                k2_checked += 1
            assert k2_checked >= 2 * r + 1
            total_fp2_checks += k2_checked
            tightness["exact_deg_r_type"] = "k2_Fp_rational_Mobius_equivariant"
            tightness["mobius_trace_s"] = s_val
            tightness["verified_fp2_pts"] = k2_checked
            tightness["verified_degree"] = r

        elif r == p:
            # Anomalous: solve (A_T - I) f = 1 (the constant function is basis vector e_0?
            # Wait: e_0(R) = 1/H(x(R)), NOT 1! Express constant 1 in basis V:
            # 1 = H(x) / H(x), so expand H(x) in L(r*O)!)
            # Compute coefficients of H(x) = prod (x - x_j) in powers of x
            H_poly = [1]
            for xj in x_orbit:
                H_poly = poly_mul(H_poly, [(-xj) % p, 1], p)
            # Map H_poly into specs of L(r*O)
            spec_to_idx = {sp: idx for idx, sp in enumerate(specs)}
            const_vec = [0] * r
            for deg_x, coef in enumerate(H_poly):
                const_vec[spec_to_idx[(deg_x, 0)]] = coef % p
            # Verify const_vec is in ker(A_T - I)
            chk_const = [sum(A_minus_I[i][col] * const_vec[col] for col in range(r)) % p for i in range(r)]
            assert all(v == 0 for v in chk_const)
            # Verify single Jordan block: (A_T - I)^{p-1} != 0
            Ap1 = mat_pow_mod(A_minus_I, p - 1, p)
            assert any(Ap1[i][col] != 0 for i in range(r) for col in range(r))
            # Solve (A_T - I) f = const_vec
            f_vec = solve_linear_mod(A_minus_I, const_vec, p)
            assert f_vec is not None
            # Confirm exact degree p: numerator non-zero at all p-1 affine poles and deg_O = p
            pole_nonzeros = sum(1 for Q in orbit_pts if eval_poly_L_fp(f_vec, specs, Q, p) != 0)
            assert pole_nonzeros == p - 1
            assert f_vec[-1] != 0
            # Verify f(R + P) = f(R) + 1 at all ver_pts (> 2p points => algebraic identity!)
            for R in ver_pts:
                RT = E.add_fp2(R, P_fp2)
                fR = eval_V_func_fp2(f_vec, specs, x_orbit, R, F)
                fRT = eval_V_func_fp2(f_vec, specs, x_orbit, RT, F)
                assert fRT == F.add(fR, (1, 0))
            total_fp2_checks += len(ver_pts)
            tightness["exact_deg_r_type"] = "anomalous_Artin_Schreier_additive"
            tightness["verified_fp2_pts"] = len(ver_pts)
            tightness["verified_degree"] = p

        else:
            # General k >= 3: no 1D or 2D nontrivial invariant F_p-subspace
            tightness["exact_deg_r_type"] = "blocked_by_PGL2_Lagrange_k_ge_3"
            tightness["cyclotomic_deg_le2_factor_deg"] = deg2_fac

        results.append({
            "label": label,
            "p": p,
            "a": E.a,
            "b": E.b,
            "j": j,
            "group_order": N,
            "r": r,
            "cofactor_h": h,
            "embedding_degree_k": k,
            "dim_ker_tau_minus_I": len(ker1),
            "tightness": tightness,
        })

    return results, total_fp2_checks


# =============================================================================
# 5. Partial-Support Bounds, Sharpness Witness, Binary Homomorphisms,
#    and Exact Affine-Polynomial Interpolation Minimum Degrees
# =============================================================================

def verify_partial_and_binary_barriers(seed: int = 20261211):
    rng = random.Random(seed)
    primes = [p for p in range(13, 120) if is_prime(p)]

    # Build a growing-order curve family spanning r in [11, 107] (including h=1, h>1, k=1, k=2, r=p)
    test_curves = []
    targets = [
        ("r11_h1", 11, 1, None),
        ("r13_anom", 13, 1, 0),
        ("r17_h1", 17, 1, None),
        ("r23_h2", 23, 2, None),
        ("r29_k1", 29, None, 1),
        ("r41_h1", 41, 1, None),
        ("r67_h1", 67, 1, None),
        ("r101_h1", 101, 1, None),
    ]
    for tag, target_r, req_h, req_k in targets:
        found = None
        for p in primes:
            if req_k == 0 and p != target_r:
                continue
            if req_k == 1 and (p - 1) % target_r != 0:
                continue
            if p < target_r - 2 * int(math.isqrt(target_r)) - 2:
                continue
            for a in range(1, min(p, 20)):
                for b in range(1, min(p, 20)):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    E = CurveFp(p, a, b)
                    pts = E.all_points_fp()
                    N = len(pts)
                    if N % target_r != 0:
                        continue
                    h = N // target_r
                    k = embedding_degree(p, target_r)
                    if req_h is not None and h != req_h:
                        continue
                    if req_k is not None and k != req_k:
                        continue
                    if req_k is None and k < 3:
                        continue
                    for Q in pts[1:]:
                        P = E.mul(h, Q)
                        if P is not None and point_order(E, P, N) == target_r:
                            found = (tag, E, P, N, target_r, h, k)
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if found is None:
            raise RuntimeError(f"Could not find curve for {tag}")
        test_curves.append(found)

    # 5A. Single-shift partial-support check: |A(f, T, M) cap <P>| <= (d+1)*D
    single_shift_tests = 0
    single_shift_violations = 0
    sharpness_witness = None

    for tag, E, P, N, r, h, k in test_curves:
        p = E.p
        # Build subgroup list [O, P, 2P, ..., (r-1)P]
        sub = [None]
        cur = P
        for _ in range(r - 1):
            sub.append(cur)
            cur = E.add(cur, P)

        # Check sharpness witness on f(R) = x(R) (D = 2), d = 1:
        # Search for 3 distinct indices i1, i2, i3 in 1..r-2 whose points (x(R), x(R+P))
        # lie on a line y = lam*x + c => guaranteed 4th root in <P> by Abel-Jacobi!
        if sharpness_witness is None and r >= 17:
            T_idx = 1
            xs = [sub[i][0] for i in range(1, r)]
            # pairs (x(iP), x((i+1)P)) for i in 1..r-2
            pairs = [(sub[i][0], sub[i + 1][0], i) for i in range(1, r - 1)]
            for idx1 in range(len(pairs)):
                x1, y1, _ = pairs[idx1]
                for idx2 in range(idx1 + 1, len(pairs)):
                    x2, y2, _ = pairs[idx2]
                    if x1 == x2:
                        continue
                    lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
                    if lam == 0:
                        continue
                    c = (y1 - lam * x1) % p
                    hits = [i for x, y, i in pairs if (lam * x + c - y) % p == 0]
                    if len(hits) == 4:
                        sharpness_witness = {
                            "curve_tag": tag,
                            "p": p,
                            "a": E.a,
                            "b": E.b,
                            "r": r,
                            "D": 2,
                            "d": 1,
                            "bound_2D": 4,
                            "achieved_hits": len(hits),
                            "lambda": lam,
                            "c": c,
                            "hit_scalars": hits,
                        }
                        break
                if sharpness_witness is not None:
                    break

        # Random rational functions f of degrees D in {2, 3, 4, 5, 6}
        # Both affine polynomials f in L(D*O) and rational ratios g1 / g2 (poles outside O)
        for D in (2, 3, 4, 5, 6):
            specs_D = rr_basis_specs(D)
            for trial in range(6):
                if trial < 3:
                    # Affine polynomial in L(D*O) with nonzero leading term => exact degree D
                    coefs = [rng.randrange(p) for _ in range(D - 1)] + [rng.randrange(1, p)]
                    vals = [None] * r  # None denotes infinity
                    for i in range(1, r):
                        vals[i] = eval_poly_L_fp(coefs, specs_D, sub[i], p)
                    exact_D = D
                else:
                    # Rational function g1 / g2 with g1, g2 in L(D*O), degree <= D
                    c1 = [rng.randrange(p) for _ in range(D - 1)] + [rng.randrange(1, p)]
                    c2 = [rng.randrange(p) for _ in range(D - 1)] + [rng.randrange(1, p)]
                    vals = [None] * r
                    # At O, ratio of leading terms of same pole order D is finite: c1[-1]/c2[-1]
                    vals[0] = (c1[-1] * pow(c2[-1], p - 2, p)) % p
                    for i in range(1, r):
                        n_i = eval_poly_L_fp(c1, specs_D, sub[i], p)
                        d_i = eval_poly_L_fp(c2, specs_D, sub[i], p)
                        vals[i] = None if d_i == 0 else (n_i * pow(d_i, p - 2, p)) % p
                    # Ensure non-constant
                    finite_set = {v for v in vals if v is not None}
                    if len(finite_set) < 2:
                        continue
                    exact_D = D

                shift = rng.randrange(1, r)
                # Test 4 maps M: additive (d=1), multiplicative (d=1), Mobius (d=1), quadratic (d=2)
                c_add = rng.randrange(1, p)
                lam_mul = rng.randrange(1, p)
                ma, mb, mc, md = rng.randrange(1, p), rng.randrange(p), rng.randrange(1, p), rng.randrange(p)
                while (ma * md - mb * mc) % p == 0:
                    md = (md + 1) % p
                qa, qb, qc = rng.randrange(1, p), rng.randrange(p), rng.randrange(p)

                maps = [
                    (1, lambda z, c=c_add: None if z is None else (z + c) % p),
                    (1, lambda z, l=lam_mul: None if z is None else (l * z) % p),
                    (1, lambda z, a=ma, b=mb, c=mc, d=md: (
                        (a * pow(c, p - 2, p)) % p if z is None else (
                            None if (c * z + d) % p == 0 else ((a * z + b) * pow((c * z + d) % p, p - 2, p)) % p
                        )
                    )),
                    (2, lambda z, a=qa, b=qb, c=qc: None if z is None else (a * z * z + b * z + c) % p),
                ]
                for d_map, Mfn in maps:
                    hits = 0
                    for i in range(r):
                        v1 = vals[(i + shift) % r]
                        v2 = Mfn(vals[i])
                        if v1 == v2:
                            hits += 1
                    single_shift_tests += 1
                    if hits > (d_map + 1) * exact_D:
                        single_shift_violations += 1

    # 5B. Binary approximate algebraic homomorphism barrier across growing r
    binary_tests = 0
    binary_violations = 0
    binary_scaling = []

    binary_ops = [
        ("additive_u_plus_v", 1, lambda u, v, p: (u + v) % p),
        ("multiplicative_uv", 1, lambda u, v, p: (u * v) % p),
        ("mobius_formal_group", 1, lambda u, v, p: None if (1 + u * v) % p == 0 else ((u + v) * pow((1 + u * v) % p, p - 2, p)) % p),
        ("quadratic_u2_uv_v2", 2, lambda u, v, p: (u * u + u * v + v * v) % p),
    ]

    for tag, E, P, N, r, h, k in test_curves:
        p = E.p
        sub = [None]
        cur = P
        for _ in range(r - 1):
            sub.append(cur)
            cur = E.add(cur, P)
        row_stats = {"tag": tag, "p": p, "r": r, "cofactor_h": h, "k": k}
        for D in (2, 3, 4):
            specs_D = rr_basis_specs(D)
            # Deterministic non-constant polynomial f in L(D*O) of exact degree D
            coefs = [rng.randrange(p) for _ in range(D - 1)] + [1]
            vals = [None] + [eval_poly_L_fp(coefs, specs_D, sub[i], p) for i in range(1, r)]
            max_rho = 0.0
            for op_name, d1, op_fn in binary_ops:
                agree = 0
                for i in range(1, r):
                    vi = vals[i]
                    for j in range(1, r):
                        ij = (i + j) % r
                        if ij == 0:
                            continue
                        out = op_fn(vi, vals[j], p)
                        if out is not None and out == vals[ij]:
                            agree += 1
                bound = (d1 + 1) * D * (r - 1)
                binary_tests += 1
                if agree > bound:
                    binary_violations += 1
                if d1 == 1:
                    rho = agree / ((r - 1) * (r - 1))
                    if rho > max_rho:
                        max_rho = rho
            row_stats[f"D{D}_max_rho_d1"] = round(max_rho, 5)
            row_stats[f"D{D}_bound_2D_over_rm1"] = round((2 * D) / (r - 1), 5)
        binary_scaling.append(row_stats)

    # 5C. Exact affine-polynomial minimum degree D_min(S) for f(R + P) = f(R) + 1
    # on contiguous subsets S = {P, 2P, ..., mP} across curves (including anomalous & k=1!)
    interp_checks = 0
    interp_violations = 0
    interp_summary = []
    for tag, E, P, N, r, h, k in test_curves[:5]:  # r in {11, 13(anom), 17, 23(h=2), 31(k=1)}
        p = E.p
        sub = [None]
        cur = P
        for _ in range(r - 1):
            sub.append(cur)
            cur = E.add(cur, P)
        # Test m in [2, r - 2] (step 1 for small r, or representative values)
        m_values = list(range(2, r - 1)) if r <= 23 else sorted({m for m in (2, 4, 8, 12, 16, 20, 24, r - 2) if m <= r - 2})
        dmin_pairs = []
        for m in m_values:
            # Find smallest D >= 2 such that some f in L(D*O) satisfies f((i+1)P) - f(iP) = 1 for i=1..m
            found_D = None
            for D in range(2, 2 * r):
                specs_D = rr_basis_specs(D)
                # Non-constant basis is specs_D[1:] (dimension D - 1)
                A_mat = []
                b_vec = []
                for i in range(1, m + 1):
                    b1 = eval_rr_basis_fp(specs_D[1:], sub[i], p)
                    b2 = eval_rr_basis_fp(specs_D[1:], sub[i + 1], p)
                    A_mat.append([(b2[col] - b1[col]) % p for col in range(D - 1)])
                    b_vec.append(1)
                sol = solve_linear_mod(A_mat, b_vec, p)
                if sol is not None:
                    found_D = D
                    break
            assert found_D is not None
            lb = (m + 1) // 2  # ceil(m / 2)
            interp_checks += 1
            if found_D < lb:
                interp_violations += 1
            dmin_pairs.append((m, found_D, lb))
        interp_summary.append({
            "tag": tag,
            "p": p,
            "r": r,
            "k": k,
            "max_m": m_values[-1],
            "D_min_at_max_m": dmin_pairs[-1][1],
            "theorem_lb_at_max_m": dmin_pairs[-1][2],
            "all_m_satisfied": all(d >= lb for _, d, lb in dmin_pairs),
        })

    return {
        "single_shift_tests": single_shift_tests,
        "single_shift_violations": single_shift_violations,
        "sharpness_witness_D2_d1": sharpness_witness,
        "binary_tests": binary_tests,
        "binary_violations": binary_violations,
        "binary_scaling": binary_scaling,
        "affine_interp_checks": interp_checks,
        "affine_interp_violations": interp_violations,
        "affine_interp_summary": interp_summary,
    }


def main():
    t0 = time.perf_counter()
    spectral_results, total_fp2_checks = verify_spectral_and_tightness_suite()
    partial_results = verify_partial_and_binary_barriers(seed=20261211)
    elapsed_s = round(time.perf_counter() - t0, 3)

    ok = (
        len(spectral_results) == 10
        and partial_results["single_shift_violations"] == 0
        and partial_results["binary_violations"] == 0
        and partial_results["affine_interp_violations"] == 0
        and partial_results["sharpness_witness_D2_d1"] is not None
        and partial_results["sharpness_witness_D2_d1"]["achieved_hits"] == 4
    )

    output = {
        "ok": ok,
        "elapsed_seconds": elapsed_s,
        "spectral_curves_tested": len(spectral_results),
        "total_fp2_identity_checks": total_fp2_checks,
        "single_shift_tests": partial_results["single_shift_tests"],
        "single_shift_violations": partial_results["single_shift_violations"],
        "binary_tests": partial_results["binary_tests"],
        "binary_violations": partial_results["binary_violations"],
        "affine_interp_checks": partial_results["affine_interp_checks"],
        "affine_interp_violations": partial_results["affine_interp_violations"],
        "sharpness_witness_achieved": partial_results["sharpness_witness_D2_d1"]["achieved_hits"],
        "spectral_suite": spectral_results,
        "sharpness_witness": partial_results["sharpness_witness_D2_d1"],
        "binary_scaling": partial_results["binary_scaling"],
        "affine_interp_summary": partial_results["affine_interp_summary"],
    }
    print(json.dumps(output))


if __name__ == "__main__":
    main()
