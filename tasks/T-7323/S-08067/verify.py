#!/usr/bin/env python3
"""
End-to-end degree-3 cyclotomic norm-one torus Cheon auxiliary-input solver
and deterministic benchmark on prime-order elliptic curves.

Conditional model: the points Q_k = [n^k]P (k = 1..3d, with Q_0 = P public
and Q_1 = Q the target) are auxiliary input.  This is NOT a plain ECDLP
algorithm and no sub-sqrt(r) speedup is claimed.
"""

import json
import math
import time


# ---------------------------------------------------------------------------
# F_{r^3} = F_r[theta]/(theta^3 + A*theta + B), basis (1, theta, theta^2)
# ---------------------------------------------------------------------------
class F3:
    __slots__ = ("r", "A", "B", "one", "zero", "theta")

    def __init__(self, r, A, B):
        self.r = r
        self.A = A % r
        self.B = B % r
        self.one = (1, 0, 0)
        self.zero = (0, 0, 0)
        self.theta = (0, 1, 0)

    def add(self, x, y):
        r = self.r
        return ((x[0] + y[0]) % r, (x[1] + y[1]) % r, (x[2] + y[2]) % r)

    def sub(self, x, y):
        r = self.r
        return ((x[0] - y[0]) % r, (x[1] - y[1]) % r, (x[2] - y[2]) % r)

    def scale(self, x, c):
        r = self.r
        c %= r
        return (x[0] * c % r, x[1] * c % r, x[2] * c % r)

    def mul(self, x, y):
        r = self.r
        A = self.A
        B = self.B
        a0, a1, a2 = x
        b0, b1, b2 = y
        r0 = a0 * b0
        r1 = a0 * b1 + a1 * b0
        r2 = a0 * b2 + a1 * b1 + a2 * b0
        r3 = a1 * b2 + a2 * b1
        r4 = a2 * b2
        # theta^3 = -A*theta - B, theta^4 = -A*theta^2 - B*theta
        return (
            (r0 - B * r3) % r,
            (r1 - A * r3 - B * r4) % r,
            (r2 - A * r4) % r,
        )

    def pow(self, x, n):
        res = self.one
        base = x
        while n:
            if n & 1:
                res = self.mul(res, base)
            n >>= 1
            if n:
                base = self.mul(base, base)
        return res

    def inv(self, x):
        # F_{r^3}^* has order r^3 - 1.
        return self.pow(x, self.r ** 3 - 2)

    def is_scalar(self, x):
        r = self.r
        return x[1] % r == 0 and x[2] % r == 0


def choose_irreducible_cubic(r):
    """Deterministically return the first A,B (lexicographic) with
    f(t)=t^3+A*t+B irreducible over F_r.  A cubic is irreducible iff it
    has no root in F_r."""
    cap = min(r, 80)
    for A in range(cap):
        for B in range(cap):
            has_root = False
            for x in range(r):
                if (x * x * x + A * x + B) % r == 0:
                    has_root = True
                    break
            if not has_root:
                return A, B
    for A in range(r):
        for B in range(r):
            if all((x * x * x + A * x + B) % r for x in range(r)):
                return A, B
    raise RuntimeError("no irreducible cubic found")


def factor_int(n):
    f = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            f[d] = e
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors_from_factor(f):
    ds = [1]
    for q, e in f.items():
        ds = [d * (q ** i) for d in ds for i in range(e + 1)]
    return sorted(ds)


def is_prime_trial(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def exact_order_ok(F, x, N, facN):
    if F.pow(x, N) != F.one:
        return False
    for q in facN:
        if F.pow(x, N // q) == F.one:
            return False
    return True


def find_zeta(F, r, N, facN):
    """Find zeta in T_3 of exact order N=r^2+r+1.
    For h in F_{r^3}^*, zeta=h^(r-1) lies in the norm-one group T_3."""
    t = 1
    r3 = r * r * r
    while t < r3:
        h = (t % r, (t // r) % r, (t // (r * r)) % r)
        t += 1
        if h == F.zero:
            continue
        z = F.pow(h, r - 1)
        if F.pow(z, N) == F.one and exact_order_ok(F, z, N, facN):
            return z, h
    raise RuntimeError("no exact-order torus generator found")


# ---------------------------------------------------------------------------
# Short Weierstrass elliptic curve over F_p with prime group order r
# ---------------------------------------------------------------------------
class EC:
    def __init__(self, p, a, b, r):
        self.p = p
        self.a = a % p
        self.b = b % p
        self.r = r
        self.smul_calls = 0
        self.outer_adds = 0

    def reset_counts(self):
        self.smul_calls = 0
        self.outer_adds = 0

    def add_raw(self, P, Q):
        p = self.p
        a = self.a
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def add(self, P, Q):
        self.outer_adds += 1
        return self.add_raw(P, Q)

    def mul(self, P, k):
        k %= self.r
        if k == 0 or P is None:
            return None
        self.smul_calls += 1
        R = None
        Q = P
        while k:
            if k & 1:
                R = self.add_raw(R, Q)
            k >>= 1
            if k:
                Q = self.add_raw(Q, Q)
        return R


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    rr = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        rr = rr * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return rr


def exact_curve_order(p, a, b):
    """Exact #E(F_p) by Legendre-symbol sum over all x in F_p."""
    leg = [-1] * p
    leg[0] = 0
    for x in range(1, p):
        leg[(x * x) % p] = 1
    s = 0
    for x in range(p):
        s += leg[(x * x * x + a * x + b) % p]
    return p + 1 + s


def find_point(ec):
    p = ec.p
    for x in range(p):
        rhs = (x * x * x + ec.a * x + ec.b) % p
        if rhs == 0:
            return (x, 0)
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = tonelli_shanks(rhs, p)
            return (x, y)
    return None


def on_curve(ec, P):
    if P is None:
        return True
    p = ec.p
    x, y = P
    return (y * y - (x * x * x + ec.a * x + ec.b)) % p == 0


# ---------------------------------------------------------------------------
# Polynomials over F_{r^3}: coefficient list low degree first
# ---------------------------------------------------------------------------
def poly_mul(F, a, b):
    if not a or not b:
        return []
    out = [F.zero] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == F.zero:
            continue
        for j, y in enumerate(b):
            if y == F.zero:
                continue
            out[i + j] = F.add(out[i + j], F.mul(x, y))
    while out and out[-1] == F.zero:
        out.pop()
    return out


def poly_pow(F, a, d):
    res = [F.one]
    base = a[:]
    e = d
    while e:
        if e & 1:
            res = poly_mul(F, res, base)
        e >>= 1
        if e:
            base = poly_mul(F, base, base)
    return res


def poly_eval(F, coeffs, n):
    v = F.zero
    nv = (n % F.r, 0, 0)
    for c in reversed(coeffs):
        v = F.add(F.mul(v, nv), c)
    return v


# ---------------------------------------------------------------------------
# Degree-3 torus Cheon auxiliary-input solver
# ---------------------------------------------------------------------------
def solve_torus_cheon(ec, F, r, N, d, zeta, beta, beta_r, beta_r2, P, Q, Qs):
    """Recover n with [n]P=Q using only public P,Q and auxiliary Q_k=[n^k]P.

    The secret n is NOT an argument to this function.
    """
    m = N // d
    B = math.isqrt(m)
    if B * B < m:
        B += 1
    G = (m + B - 1) // B

    one = F.one
    # A(n) = (n+beta)^2 (n+beta^{r^2}) has degree 3; alpha(n)=A(n)/C(n).
    beta2 = F.mul(beta, beta)
    Acoef = [
        F.mul(beta2, beta_r2),
        F.add(beta2, F.scale(F.mul(beta, beta_r2), 2)),
        F.add(beta_r2, F.scale(beta, 2)),
        one,
    ]
    # C(n) = Norm_{F_{r^3}/F_r}(n+beta) = n^3 + A n - B for theta^3+A theta+B=0.
    Ccoef = [((-F.B) % r, 0, 0), (F.A % r, 0, 0), F.zero, one]

    # Self-checks of the polynomial identities at n=0,1,2,3.
    for nt in (0, 1, 2, 3):
        nv = (nt % r, 0, 0)
        bv = F.add(nv, beta)
        brv = F.add(nv, beta_r)
        br2v = F.add(nv, beta_r2)
        if poly_eval(F, Acoef, nt) != F.mul(F.mul(bv, bv), br2v):
            raise AssertionError(("A polynomial identity failed", r, d, nt))
        if poly_eval(F, Ccoef, nt) != F.mul(F.mul(bv, brv), br2v):
            raise AssertionError(("C polynomial identity failed", r, d, nt))

    Ad = poly_pow(F, Acoef, d)
    Cd = poly_pow(F, Ccoef, d)
    if len(Ad) > 3 * d + 1 or len(Cd) > 3 * d + 1:
        raise AssertionError("degree bound 3d exceeded")

    Ad += [F.zero] * (3 * d + 1 - len(Ad))
    Cd += [F.zero] * (3 * d + 1 - len(Cd))
    for k in range(3 * d + 1):
        if not F.is_scalar(Cd[k]):
            raise AssertionError(("C(n)^d coefficient is not in F_r", r, d, k))

    # Assemble [A_l(n)]P for l=0,1,2 and [C(n)^d]P from Q_k.
    ec.reset_counts()
    Rp = [None, None, None]
    for l in range(3):
        R = None
        for k in range(3 * d + 1):
            c = Ad[k][l] % r
            if c:
                R = ec.add(R, ec.mul(Qs[k], c))
        Rp[l] = R
    RC = None
    for k in range(3 * d + 1):
        c = Cd[k][0] % r
        if c:
            RC = ec.add(RC, ec.mul(Qs[k], c))
    assembly_sm = ec.smul_calls
    adds_assembly = ec.outer_adds
    if RC is None:
        raise AssertionError("assembled denominator point is infinity")

    g = F.pow(zeta, d)
    # g has order N/gcd(N,d)=N/d=m because d|N.
    if F.pow(g, m) != one:
        raise AssertionError("g has wrong order")

    # Baby table: fixed nonzero linear functional mu(x0,x1,x2)=x0.
    # Store point [mu(g^j)] RC keyed by affine point for j=0..B.
    ec.reset_counts()
    baby_map = {}
    gpow = [None] * (B + 1)
    cur = one
    for j in range(B + 1):
        gpow[j] = cur
        s = cur[0] % r
        Bj = ec.mul(RC, s)
        baby_map.setdefault(Bj, []).append(j)
        cur = F.mul(cur, g)
    baby_sm = ec.smul_calls
    adds_baby = ec.outer_adds

    # Giant steps: h = g^{-iB}.  For a collision, verify full field equality
    # using the other two coordinate functionals, then recover n in stage 2.
    step = F.pow(g, (m - (B % m)) % m)
    h = one
    theta2 = F.mul(F.theta, F.theta)
    recovered = None
    found_e = None
    giant_steps_executed = 0
    stage2_iters = 0
    collisions = 0
    rejected_by_full_field = 0
    full_field_matches = 0

    giant_target_sm = 0
    full_verify_sm = 0
    stage2_verify_sm = 0
    giant_target_adds = 0
    full_verify_adds = 0
    stage2_verify_adds = 0

    ec.reset_counts()
    for i in range(G):
        giant_steps_executed = i + 1
        # Matrix of F_r-linear multiplication by h in basis (1, theta, theta^2).
        cols = [h, F.mul(h, F.theta), F.mul(h, theta2)]
        rows = [[cols[t][l] % r for t in range(3)] for l in range(3)]

        before_sm = ec.smul_calls
        before_add = ec.outer_adds
        T = None
        for t in range(3):
            c = rows[0][t]
            if c:
                T = ec.add(T, ec.mul(Rp[t], c))
        giant_target_sm += ec.smul_calls - before_sm
        giant_target_adds += ec.outer_adds - before_add

        matches = baby_map.get(T, ())
        for j in matches:
            collisions += 1
            e = (i * B + j) % m

            # Verify full F_{r^3} equality with coordinate functionals 1 and 2.
            before_sm = ec.smul_calls
            before_add = ec.outer_adds
            full_ok = True
            for l in (1, 2):
                s = gpow[j][l] % r
                Bj_l = ec.mul(RC, s)
                T_l = None
                for t in range(3):
                    c = rows[l][t]
                    if c:
                        T_l = ec.add(T_l, ec.mul(Rp[t], c))
                if Bj_l != T_l:
                    full_ok = False
                    break
            full_verify_sm += ec.smul_calls - before_sm
            full_verify_adds += ec.outer_adds - before_add

            if not full_ok:
                rejected_by_full_field += 1
                continue
            full_field_matches += 1

            # Stage 2: enumerate the d preimages under alpha -> alpha^d.
            for k in range(d):
                stage2_iters += 1
                u = (e + k * m) % N
                alpha = F.pow(zeta, u)
                denom = F.sub(alpha, one)
                if denom == F.zero:
                    continue
                numer = F.sub(beta, F.mul(alpha, beta_r))
                nfield = F.mul(numer, F.inv(denom))
                if F.is_scalar(nfield):
                    ncand = nfield[0] % r
                    before_sm = ec.smul_calls
                    before_add = ec.outer_adds
                    chk = ec.mul(P, ncand)
                    stage2_verify_sm += ec.smul_calls - before_sm
                    stage2_verify_adds += ec.outer_adds - before_add
                    if chk == Q:
                        recovered = ncand
                        found_e = e
                        break
            if recovered is not None:
                break
        if recovered is not None:
            break
        h = F.mul(h, step)

    if recovered is None:
        raise AssertionError(("failed to recover n", r, d, m, B, G))

    bitlen = r.bit_length()
    total_outer_adds = (
        adds_assembly
        + adds_baby
        + giant_target_adds
        + full_verify_adds
        + stage2_verify_adds
    )
    total_smul = (
        assembly_sm
        + baby_sm
        + giant_target_sm
        + full_verify_sm
        + stage2_verify_sm
    )
    # One F_r scalar multiplication is the work unit.  One outer point addition
    # is weighted as 1/bit_length(r) scalar multiplications; each stage-2 field
    # inversion/check is conservatively counted as one unit.
    total_sm_equiv = total_smul + stage2_iters + total_outer_adds / bitlen
    W_core = d + math.sqrt(m)
    lower_bound = (27.0 * N / 4.0) ** (1.0 / 3.0)

    return {
        "d": d,
        "m": m,
        "auxiliary_count": 3 * d,
        "B": B,
        "baby_entries": B + 1,
        "giant_steps": giant_steps_executed,
        "giant_steps_worst_case": G,
        "stage2_iterations": stage2_iters,
        "assembly_sm": assembly_sm,
        "baby_sm": baby_sm,
        "giant_target_sm": giant_target_sm,
        "full_field_verify_sm": full_verify_sm,
        "stage2_verify_sm": stage2_verify_sm,
        "total_smul": total_smul,
        "outer_point_adds": total_outer_adds,
        "total_sm_equiv": total_sm_equiv,
        "W_core": W_core,
        "lower_bound_cbrt": lower_bound,
        "ratio_to_sqrt_r": total_sm_equiv / math.sqrt(r),
        "collisions": collisions,
        "rejected_by_full_field": rejected_by_full_field,
        "full_field_matches": full_field_matches,
        "found_e": found_e,
        "recovered_n": recovered,
    }


# ---------------------------------------------------------------------------
# Deterministic prime-order curves (p, a, b, group order r)
# ---------------------------------------------------------------------------
CURVES = [
    (17, 3, 5, 23),
    (23, 1, 4, 29),
    (47, 2, 15, 61),
    (59, 1, 13, 67),
    (67, 0, 7, 79),
    (73, 1, 13, 83),
    (103, 3, 18, 109),
    (131, 1, 9, 137),
    (127, 3, 2, 139),
    (137, 3, 10, 149),
    (149, 1, 15, 151),
    (139, 0, 2, 163),
    (1009, 0, 11, 967),
    (2503, 0, 3, 2551),
    (2521, 1, 5, 2557),
]


def choose_sampled_divisors(r, N, ds):
    """Choose a small deterministic set of proper nontrivial divisors that
    always contains a divisor nearest to N^(1/3), the minimizer of the
    theoretical core cost d+sqrt(N/d), a small estimated-work optimum, and
    adjacent divisors around each."""
    target = N ** (1.0 / 3.0)
    proper = [d for d in ds if 1 < d < N]
    if not proper:
        raise RuntimeError("N has no proper nontrivial divisor")
    d_near = min(proper, key=lambda d: (abs(math.log(d / target)), d))
    d_theory = min(proper, key=lambda d: d + math.sqrt(N / d))
    d_est = min(proper, key=lambda d: 12.0 * d + 4.0 * math.sqrt(N / d))
    S = set()
    centers = {d_near, d_theory, d_est, proper[0]}
    for center in (d_near, d_theory, d_est, proper[0]):
        idx = proper.index(center)
        for j in (idx - 1, idx, idx + 1):
            if 0 <= j < len(proper):
                dd = proper[j]
                # Keep sampled polynomial degrees modest; always retain centers.
                if dd <= 4.0 * target or dd in centers or (r <= 200 and dd <= 400):
                    S.add(dd)
    return sorted(S), d_near, d_theory


def main():
    t0 = time.time()
    summary_rows = []
    failures = []
    lower_bound_checks = []

    print("AUXILIARY INPUT MODEL: Q_k = [n^k]P for k=1..3d (Q_1=Q target, Q_2..Q_{3d} extra auxiliary points, Q_0=P public).")
    print("This is a conditional degree-3 torus Cheon auxiliary-input benchmark, not a plain-ECDLP speedup claim.")

    seen_r = set()
    for (p, a, b, r) in CURVES:
        if r in seen_r:
            raise AssertionError("duplicate prime order in CURVES")
        seen_r.add(r)
        if not is_prime_trial(p) or p <= 3:
            raise AssertionError(("base prime is not prime > 3", p))
        if not is_prime_trial(r) or not (13 <= r <= 4093):
            raise AssertionError(("group order r is not prime in [13,4093]", r))
        if (4 * a * a * a + 27 * b * b) % p == 0:
            raise AssertionError(("singular curve", p, a, b))

        # Certify exact prime group order.
        cnt = exact_curve_order(p, a, b)
        if cnt != r:
            raise AssertionError(("curve order mismatch", p, a, b, r, cnt))

        ec = EC(p, a, b, r)
        P = find_point(ec)
        if P is None or not on_curve(ec, P):
            raise AssertionError(("failed to find base point", p, a, b))
        if ec.mul(P, r) is not None:
            raise AssertionError(("P does not have order dividing r", r))
        # Since #E(F_p)=r is prime and P != O, ord(P)=r.

        # Deterministic synthetic secret n in [2, r-1].
        secret = ((r * 9176 + 131) % (r - 2)) + 2
        Q = ec.mul(P, secret)
        if Q is None or Q == P:
            raise AssertionError(("degenerate target", r))

        N = r * r + r + 1
        facN = factor_int(N)
        ds = divisors_from_factor(facN)
        if math.prod(q ** e for q, e in facN.items()) != N:
            raise AssertionError(("factorization failed", N))

        # Construct F_{r^3} and certify T_3 generator zeta of exact order N.
        A, B = choose_irreducible_cubic(r)
        F = F3(r, A, B)
        # Verify irreducibility certificate (no root) and cubic relation.
        if any((x * x * x + A * x + B) % r == 0 for x in range(r)):
            raise AssertionError(("chosen cubic is reducible", r, A, B))
        zeta, _h = find_zeta(F, r, N, facN)
        if F.pow(zeta, N) != F.one:
            raise AssertionError(("zeta^N != 1", r))
        if not exact_order_ok(F, zeta, N, facN):
            raise AssertionError(("zeta order != N", r))

        beta = F.theta
        beta_r = F.pow(beta, r)
        beta_r2 = F.pow(beta, r * r)
        if beta_r == beta or beta_r2 == beta or beta_r2 == beta_r:
            raise AssertionError(("Frobenius conjugates not distinct", r))

        # Pick sampled nontrivial divisors and build auxiliary Q_k up to 3*max(d).
        if len(ds) <= 2:
            raise AssertionError(("expected a proper nontrivial divisor of N", r, N))
        sampled, d_near, d_theory = choose_sampled_divisors(r, N, ds)
        maxd = max(sampled)
        Qs = [P]
        nk = 1
        for k in range(1, 3 * maxd + 1):
            nk = (nk * secret) % r
            Qs.append(ec.mul(P, nk))

        assert Qs[0] == P
        if Qs[1] != Q:
            raise AssertionError(("Q_1 mismatch", r))

        rows = []
        for d in sampled:
            res = solve_torus_cheon(ec, F, r, N, d, zeta, beta, beta_r, beta_r2, P, Q, Qs)
            res["secret_match"] = (res["recovered_n"] == secret)
            res["verify_nP_eq_Q"] = (ec.mul(P, res["recovered_n"]) == Q)
            lb = res["lower_bound_cbrt"]
            res["ge_lower_bound_total"] = (res["total_sm_equiv"] >= lb)
            res["ge_lower_bound_core"] = (res["W_core"] >= lb)
            if not (res["secret_match"] and res["verify_nP_eq_Q"]):
                failures.append({"r": r, "d": d, "type": "recovery"})
            if not res["ge_lower_bound_total"]:
                failures.append({"r": r, "d": d, "type": "lower_bound_total"})
            if not res["ge_lower_bound_core"]:
                failures.append({"r": r, "d": d, "type": "lower_bound_core"})
            rows.append(res)

        chosen = min(rows, key=lambda x: x["total_sm_equiv"])
        measured_min = chosen["total_sm_equiv"]
        lb = chosen["lower_bound_cbrt"]
        ok_bound = measured_min >= lb
        lower_bound_checks.append({"r": r, "N": N, "measured_min": measured_min, "lower_bound": lb, "ok": ok_bound})
        if not ok_bound:
            failures.append({"r": r, "type": "curve_min_lower_bound"})

        row_summary = {
            "r": r,
            "p": p,
            "curve": [a, b],
            "N": N,
            "N_factorization": {str(k): v for k, v in facN.items()},
            "sampled_divisors": sampled,
            "d_near_cbrt": d_near,
            "d_theory_core_opt": d_theory,
            "chosen_d": chosen["d"],
            "m": chosen["m"],
            "auxiliary_count": chosen["auxiliary_count"],
            "B": chosen["B"],
            "baby_entries": chosen["baby_entries"],
            "baby_sm": chosen["baby_sm"],
            "giant_steps": chosen["giant_steps"],
            "giant_steps_worst_case": chosen["giant_steps_worst_case"],
            "giant_target_sm": chosen["giant_target_sm"],
            "full_field_verify_sm": chosen["full_field_verify_sm"],
            "stage2_iterations": chosen["stage2_iterations"],
            "stage2_verify_sm": chosen["stage2_verify_sm"],
            "assembly_sm": chosen["assembly_sm"],
            "total_smul": chosen["total_smul"],
            "outer_point_adds": chosen["outer_point_adds"],
            "total_sm_equiv": chosen["total_sm_equiv"],
            "ratio_to_sqrt_r": chosen["ratio_to_sqrt_r"],
            "measured_min_sampled_total_sm_equiv": measured_min,
            "lower_bound_cbrt": lb,
            "min_ge_lower_bound": ok_bound,
            "recovered_n": chosen["recovered_n"],
            "secret_match": chosen["secret_match"],
            "verify_nP_eq_Q": chosen["verify_nP_eq_Q"],
            "collisions": chosen["collisions"],
            "rejected_by_full_field": chosen["rejected_by_full_field"],
            "full_field_matches": chosen["full_field_matches"],
            "W_core": chosen["W_core"],
            "ge_lower_bound_core": chosen["ge_lower_bound_core"],
            "sampled_rows": [
                {
                    "d": x["d"],
                    "m": x["m"],
                    "auxiliary_count": x["auxiliary_count"],
                    "B": x["B"],
                    "baby_entries": x["baby_entries"],
                    "baby_sm": x["baby_sm"],
                    "giant_steps": x["giant_steps"],
                    "giant_steps_worst_case": x["giant_steps_worst_case"],
                    "giant_target_sm": x["giant_target_sm"],
                    "full_field_verify_sm": x["full_field_verify_sm"],
                    "stage2_iterations": x["stage2_iterations"],
                    "stage2_verify_sm": x["stage2_verify_sm"],
                    "assembly_sm": x["assembly_sm"],
                    "total_smul": x["total_smul"],
                    "outer_point_adds": x["outer_point_adds"],
                    "total_sm_equiv": x["total_sm_equiv"],
                    "ratio_to_sqrt_r": x["ratio_to_sqrt_r"],
                    "W_core": x["W_core"],
                    "lower_bound_cbrt": x["lower_bound_cbrt"],
                    "ge_lower_bound_total": x["ge_lower_bound_total"],
                    "ge_lower_bound_core": x["ge_lower_bound_core"],
                    "secret_match": x["secret_match"],
                    "verify_nP_eq_Q": x["verify_nP_eq_Q"],
                    "collisions": x["collisions"],
                    "rejected_by_full_field": x["rejected_by_full_field"],
                    "full_field_matches": x["full_field_matches"],
                }
                for x in rows
            ],
        }
        summary_rows.append(row_summary)

        print(
            "INSTANCE r={r} p={p} N={N} near_d={dn} theory_d={dt} sampled={S} "
            "chosen_d={d} m={m} aux_count={aux} B={B} baby_entries={be} baby_sm={bsm} "
            "giant_steps={gs} giant_target_sm={gtsm} full_verify_sm={fvs} "
            "stage2_iters={s2} stage2_sm={s2sm} total_sm_equiv={tot:.2f} "
            "ratio_sqrt_r={ratio:.2f} min_sampled={minw:.2f} lower_bound={lb:.2f} "
            "bound_ok={bok} recovered_n={rec} [n]P=Q={chk}".format(
                r=r,
                p=p,
                N=N,
                dn=d_near,
                dt=d_theory,
                S=sampled,
                d=chosen["d"],
                m=chosen["m"],
                aux=chosen["auxiliary_count"],
                B=chosen["B"],
                be=chosen["baby_entries"],
                bsm=chosen["baby_sm"],
                gs=chosen["giant_steps"],
                gtsm=chosen["giant_target_sm"],
                fvs=chosen["full_field_verify_sm"],
                s2=chosen["stage2_iterations"],
                s2sm=chosen["stage2_verify_sm"],
                tot=chosen["total_sm_equiv"],
                ratio=chosen["ratio_to_sqrt_r"],
                minw=measured_min,
                lb=lb,
                bok=ok_bound,
                rec=chosen["recovered_n"],
                chk=chosen["verify_nP_eq_Q"],
            )
        )

    elapsed = time.time() - t0
    result = {
        "ok": (len(failures) == 0 and len(summary_rows) >= 12),
        "certified_curves": len(summary_rows),
        "recovered": sum(1 for row in summary_rows if row["secret_match"] and row["verify_nP_eq_Q"]),
        "failed": len(failures),
        "auxiliary_input": True,
        "all_qk_auxiliary": True,
        "all_lower_bound_checks": all(x["ok"] for x in lower_bound_checks),
        "plain_ecdlp_speedup_claimed": False,
        "elapsed_seconds": round(elapsed, 4),
        "min_measured_work": min(x["measured_min"] for x in lower_bound_checks),
        "max_measured_work": max(x["measured_min"] for x in lower_bound_checks),
        "failures": failures,
        "instances": summary_rows,
    }
    print("SUMMARY: %d/%d exact recoveries; %d failures; elapsed=%.3fs; auxiliary Q_k input; no plain-ECDLP speedup claim." % (
        result["recovered"], result["certified_curves"], result["failed"], elapsed))
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
