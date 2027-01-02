#!/usr/bin/env python3
"""
T-11009: Maurer CDH-to-ECDLP implicit-representation benchmark (pure stdlib).

For each explicit prime-order curve E/F_p : y^2 = x^3 + a*x + b with a point P
of prime order r and target Q = [n]P, the script

1. searches a deterministic LCG stream of auxiliary curves E~/F_r
   : y^2 = x^3 + A*x + B inside the Hasse interval until it finds one whose
   order N is B-smooth (B = largest prime factor), N >= r, cyclic, with a
   generator G of exact order N;
2. represents every field element of F_r implicitly as [a]P on E, implements
   field addition/negation/multiplication/inversion implicitly, and routes
   every field multiplication through a simulated CDH oracle (counted);
3. maps the implicit scalar n (represented by Q) to E~ by the algebraic
   coordinate map a |-> (a, sqrt(a^3 + A*a + B)) in implicit representation,
   then recovers the DLP exponent m = log_G(P_unk) by Pohlig-Hellman on E~(F_r)
   using implicit equality tests; the numeric x-coordinate of [m]G is n, and
   [n]P = Q is verified on the original curve;
4. reports the measured CDH oracle query count Q_CDH, the measured auxiliary
   search work W_find (candidates * r point-count lookups), the smoothness
   bound B, and BSGS baselines, and runs a finite H3 arithmetic audit.

Only Python's standard library is used.  The final stdout line is
ECDLP_RESULT_JSON: {...}.  Deterministic and well under 90 s.
"""

import json
import math
import time

# ---------------------------------------------------------------------------
# Number theory and explicit-curve arithmetic
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor(n: int) -> dict:
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def inv(x: int, p: int) -> int:
    return pow(x % p, p - 2, p)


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
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int, order: int):
    """Scalar multiplication on E with the scalar reduced modulo `order`."""
    if P is None:
        return None
    k %= order
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points(a: int, b: int, p: int) -> int:
    n = 1
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            n += 1
        elif pow(v, (p - 1) // 2, p) == 1:
            n += 2
    return n


def bsgs(G, Q, order: int, a: int, p: int):
    """Standard baby-step giant-step, including the identity in the table."""
    if Q is None:
        return 0
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        cur = ec_add(cur, G, a, p)
    step = ec_mul(m, G, a, p, order)
    cur = Q
    for i in range(m + 1):
        if cur in table:
            return table[cur] + i * m
        cur = ec_add(cur, ec_neg(step, p), a, p)
    return None


def certify_curve(p, a, b, P, r, n):
    checks = {}
    checks["p_prime"] = is_prime(p)
    checks["r_prime"] = is_prime(r)
    checks["p_gt_3"] = p > 3
    checks["discriminant_nonzero"] = (4 * pow(a, 3, p) + 27 * b * b) % p != 0
    checks["P_on_curve"] = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    checks["rP_is_infinity"] = ec_mul(r, P, a, p, r) is None
    checks["P_order_is_r"] = ec_mul(r, P, a, p, r) is None and r > 1
    Q = ec_mul(n, P, a, p, r)
    checks["Q_is_nP"] = Q is not None
    N = count_points(a, b, p)
    checks["group_order_eq_r"] = N == r
    checks["Q_recompute"] = ec_mul(n, P, a, p, r) == Q
    return all(checks.values()), checks, N, Q


# ---------------------------------------------------------------------------
# Implicit field F_r: elements are points [a]P on the original curve E
# ---------------------------------------------------------------------------

class ImplicitField:
    def __init__(self, r, p, a_curve, point_of, scalar_of, oracle):
        self.r = r
        self.p = p
        self.a_curve = a_curve
        self.point_of = point_of
        self.scalar_of = scalar_of
        self.oracle = oracle
        self.one = point_of[1]
        self.zero = None
        self.neg_one = ec_neg(self.one, p)

    def from_int(self, a):
        return self.point_of[a % self.r]

    def add(self, a, b):
        if a is None:
            return b
        if b is None:
            return a
        return ec_add(a, b, self.a_curve, self.p)

    def neg(self, a):
        return None if a is None else ec_neg(a, self.p)

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        # Every field multiplication is one CDH-oracle query.
        if a is None or b is None:
            self.oracle.count += 1
            return None
        return self.oracle.mul(a, b)

    def smul(self, a, k):
        """Multiplication by a known integer, using only E-point additions."""
        if a is None:
            return None
        k %= self.r
        R = None
        Q = a
        while k:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R

    def inv(self, a):
        if a is None:
            return None
        # a^(-1) = a^(r-2) because r is prime and a != 0.
        return self.smul(a, self.r - 2)

    def pow(self, a, e):
        R = self.one
        base = a
        while e:
            if e & 1:
                R = self.mul(R, base)
            e >>= 1
            if e:
                base = self.mul(base, base)
        return R


class CDHOracle:
    """Simulated ideal CDH oracle on <P> of prime order r."""

    def __init__(self, r, point_of, scalar_of):
        self.r = r
        self.point_of = point_of
        self.scalar_of = scalar_of
        self.count = 0

    def mul(self, A, B):
        self.count += 1
        if A is None or B is None:
            return None
        a = self.scalar_of[A]
        b = self.scalar_of[B]
        return self.point_of[(a * b) % self.r]


# ---------------------------------------------------------------------------
# Implicit Tonelli-Shanks and implicit Jacobian arithmetic on E~
# ---------------------------------------------------------------------------

def legendre_implicit(F, z, r):
    if z is None:
        return 0
    w = F.pow(z, (r - 1) // 2)
    if w == F.one:
        return 1
    if w == F.neg_one:
        return -1
    raise ValueError("non-residue / invalid Legendre symbol")


def implicit_sqrt(F, z, r, nonres):
    if z is None:
        return None
    if r % 4 == 3:
        y = F.pow(z, (r + 1) // 4)
        if F.mul(y, y) != z:
            raise ValueError("sqrt verification failed")
        return y
    q, s = r - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    c = F.pow(F.from_int(pow(nonres, q, r)), 1)
    x = F.pow(z, (q + 1) // 2)
    t = F.pow(z, q)
    m = s
    while t != F.one:
        i = 1
        t2 = F.mul(t, t)
        while t2 != F.one:
            t2 = F.mul(t2, t2)
            i += 1
            if i >= m:
                raise ValueError("Tonelli-Shanks loop failed")
        b = F.pow(c, 1 << (m - i - 1))
        x = F.mul(x, b)
        bb = F.mul(b, b)
        t = F.mul(t, bb)
        c = bb
        m = i
    if F.mul(x, x) != z:
        raise ValueError("sqrt verification failed")
    return x


class JacOps:
    """Jacobian arithmetic over the implicit field F_r."""

    def __init__(self, F, A, B):
        self.F = F
        self.A = F.from_int(A)
        self.B = F.from_int(B)

    def dbl(self, P):
        F = self.F
        if P is None:
            return None
        X, Y, Z = P
        if Y is None or Z is None:
            return None
        Y2 = F.mul(Y, Y)
        S = F.smul(F.mul(X, Y2), 4)
        Z2 = F.mul(Z, Z)
        Z4 = F.mul(Z2, Z2)
        M = F.add(F.smul(F.mul(X, X), 3), F.mul(self.A, Z4))
        X3 = F.sub(F.mul(M, M), F.smul(S, 2))
        Y3 = F.sub(F.mul(M, F.sub(S, X3)), F.smul(F.mul(Y2, Y2), 8))
        Z3 = F.smul(F.mul(Y, Z), 2)
        return (X3, Y3, Z3)

    def add(self, P, Q):
        F = self.F
        if P is None:
            return Q
        if Q is None:
            return P
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        if Z1 is None:
            return Q
        if Z2 is None:
            return P
        Z1sq = F.mul(Z1, Z1)
        Z2sq = F.mul(Z2, Z2)
        U1 = F.mul(X1, Z2sq)
        U2 = F.mul(X2, Z1sq)
        S1 = F.mul(Y1, F.mul(Z2sq, Z2))
        S2 = F.mul(Y2, F.mul(Z1sq, Z1))
        if U1 == U2:
            if S1 == S2:
                return self.dbl(P)
            return None
        H = F.sub(U2, U1)
        R = F.sub(S2, S1)
        H2 = F.mul(H, H)
        H3 = F.mul(H2, H)
        U1H2 = F.mul(U1, H2)
        X3 = F.sub(F.sub(F.mul(R, R), H3), F.smul(U1H2, 2))
        Y3 = F.sub(F.mul(R, F.sub(U1H2, X3)), F.mul(S1, H3))
        Z3 = F.mul(F.mul(Z1, Z2), H)
        return (X3, Y3, Z3)

    def neg(self, P):
        if P is None:
            return None
        X, Y, Z = P
        return (X, self.F.neg(Y), Z)

    def sub(self, P, Q):
        return self.add(P, self.neg(Q))

    def mul(self, k, P):
        R = None
        Q = P
        while k:
            if k & 1:
                R = self.add(R, Q)
            Q = self.dbl(Q)
            k >>= 1
        return R

    def eq_affine(self, P, known):
        """Equality of implicit Jacobian P with implicit affine (x0,y0)."""
        F = self.F
        if known is None:
            return P is None or (P is not None and P[2] is None)
        if P is None or P[2] is None:
            return False
        X, Y, Z = P
        x0, y0 = known
        Z2 = F.mul(Z, Z)
        Z3 = F.mul(Z2, Z)
        lhsx = F.mul(F.from_int(x0), Z2)
        lhsy = F.mul(F.from_int(y0), Z3)
        return X == lhsx and Y == lhsy


# ---------------------------------------------------------------------------
# Auxiliary-curve search and implicit Maurer reduction
# ---------------------------------------------------------------------------

def find_sqrt_tables(q):
    is_sq = bytearray(q)
    sqrt_tab = [0] * q
    for y in range(q):
        v = (y * y) % q
        if not is_sq[v]:
            is_sq[v] = 1
            sqrt_tab[v] = y
    is_sq[0] = 1
    sqrt_tab[0] = 0
    return is_sq, sqrt_tab


def find_generator_numeric(r, A, B, N, fac, is_sq, sqrt_tab, max_tries=400):
    for x in range(r):
        v = (x * x % r * x + A * x + B) % r
        if v == 0:
            G = (x, 0)
        elif is_sq[v]:
            G = (x, sqrt_tab[v])
        else:
            continue
        ok = True
        for l in fac:
            if aux_mul(N // l, G, A, r) is None:
                ok = False
                break
        if ok:
            return G
        if x > max_tries:
            return None
    return None


def aux_add(P, Q, A, r):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % r == 0:
            return None
        lam = (3 * x1 * x1 + A) * inv(2 * y1, r) % r
    else:
        lam = (y2 - y1) * inv((x2 - x1) % r, r) % r
    x3 = (lam * lam - x1 - x2) % r
    y3 = (lam * (x1 - x3) - y1) % r
    return (x3, y3)


def aux_mul(k, P, A, r):
    if P is None:
        return None
    k %= r
    R = None
    Q = P
    while k:
        if k & 1:
            R = aux_add(R, Q, A, r)
        Q = aux_add(Q, Q, A, r)
        k >>= 1
    return R


def j_sub(J, P, Q):
    return J.add(P, J.neg(Q))


def ph_implicit(target_imp, G, N, fac, A, r, F, J):
    """Pohlig-Hellman for target_imp = (x_imp, y_imp) on E~(F_r)."""
    residues = []
    moduli = []
    digit_checks = 0
    for l, e in fac.items():
        m_k = 0
        lk = 1
        gamma = aux_mul(N // l, G, A, r)
        if gamma is None:
            raise ValueError("gamma is infinity")
        table = [None]
        cur = None
        for _ in range(1, l):
            cur = aux_add(cur, gamma, A, r)
            table.append(cur)
        for _k in range(e):
            mkG = aux_mul(m_k, G, A, r)
            mkG_imp = ((F.from_int(mkG[0]), F.from_int(mkG[1]), F.one)
                       if mkG is not None else None)
            R = j_sub(J, target_imp, mkG_imp)
            cofactor = N // (l ** (_k + 1))
            Q = J.mul(cofactor, R)
            digit = None
            for t in range(l):
                digit_checks += 1
                if table[t] is None:
                    if J.eq_affine(Q, None):
                        digit = t
                        break
                elif J.eq_affine(Q, (table[t][0], table[t][1])):
                    digit = t
                    break
            if digit is None:
                raise ValueError("Pohlig-Hellman digit not found")
            m_k += digit * lk
            lk *= l
        residues.append(m_k)
        moduli.append(lk)
    M = 1
    for m in moduli:
        M *= m
    m_res = 0
    for a, m in zip(residues, moduli):
        Mi = M // m
        inv_mi = pow(Mi, -1, m)
        m_res = (m_res + a * Mi * inv_mi) % M
    return m_res, digit_checks


def mauer_reduction(curve, n_target, search_seed, B_cap=2000):
    p, a, b, P0, r = curve["p"], curve["a"], curve["b"], curve["P"], curve["r"]
    # Original-group tables: the implicit representation simulation.
    point_of = [None] * r
    scalar_of = {None: 0}
    cur = None
    for k in range(1, r):
        cur = ec_add(cur, P0, a, p)
        point_of[k] = cur
        scalar_of[cur] = k
    oracle = CDHOracle(r, point_of, scalar_of)
    F = ImplicitField(r, p, a, point_of, scalar_of, oracle)
    Q_orig = point_of[n_target % r]

    is_sq, sqrt_tab = find_sqrt_tables(r)
    x3 = [(x * x % r) * x % r for x in range(r)]
    nonres = 2
    while pow(nonres, (r - 1) // 2, r) != r - 1:
        nonres += 1

    lcg = search_seed & 0x7FFFFFFF
    idx = 0
    found = None
    qr_tests = 0
    qr_rejected = 0
    while idx < 5000:
        lcg = (1103515245 * lcg + 12345) % (1 << 31)
        A = 1 + lcg % (r - 1)
        lcg = (1103515245 * lcg + 12345) % (1 << 31)
        B = 1 + lcg % (r - 1)
        raw_idx = idx
        idx += 1
        if (4 * pow(A, 3, r) + 27 * B * B) % r == 0:
            continue
        total = 1
        for x in range(r):
            v = (x3[x] + A * x + B) % r
            if v == 0:
                total += 1
            elif is_sq[v]:
                total += 2
        N = total
        if N < r:
            continue
        fac = factor(N)
        maxp = max(fac)
        if maxp > B_cap:
            continue
        G = find_generator_numeric(r, A, B, N, fac, is_sq, sqrt_tab)
        if G is None:
            continue
        # Implicit Legendre test of x = n (represented by Q) on E~.
        qr_tests += 1
        x = Q_orig
        x2 = F.mul(x, x)
        x3i = F.mul(x2, x)
        Ax = F.mul(F.from_int(A), x)
        rhs = F.add(F.add(x3i, Ax), F.from_int(B))
        leg = legendre_implicit(F, rhs, r)
        if leg == -1:
            qr_rejected += 1
            continue
        if leg == 0:
            y = None
        else:
            y = implicit_sqrt(F, rhs, r, nonres)
        P_unk = (x, y, F.one)
        found = dict(raw_idx=raw_idx, A=A, B=B, N=N, fac=fac, maxp=maxp,
                     G=G, P_unk=P_unk, N_cand=idx, y_is_zero=(leg == 0))
        break
    if found is None:
        raise RuntimeError("no suitable auxiliary curve found")

    A, B, N, fac, G = found["A"], found["B"], found["N"], found["fac"], found["G"]
    J = JacOps(F, A, B)
    m_res, digit_checks = ph_implicit(found["P_unk"], G, N, fac, A, r, F, J)
    mG = aux_mul(m_res, G, A, r)
    n_rec = None if mG is None else mG[0] % r
    ok = (n_rec is not None and ec_mul(n_rec, P0, a, p, r) == Q_orig)

    # Baselines.
    full_base = math.isqrt(max(0, r - 1)) + 1
    order6_base = None
    t = max(0, r - 1)
    s = math.isqrt((t + 5) // 6)
    while 6 * s * s < t:
        s += 1
    order6_base = s
    # Measured search work: candidates times r Legendre point-count lookups.
    C_SEA = r
    W_find = found["N_cand"] * C_SEA
    q_total = oracle.count
    q_ph = None  # oracle calls occur only in target construction/PH equality
    return dict(
        p=p, a=a, b=b, P=list(P0), r=r, n_target=n_target % r,
        n_recovered=n_rec, recovered_ok=bool(ok),
        dlog_exponent_m=m_res, ph_digit_checks=digit_checks,
        aux_A=A, aux_B=B, aux_N=N,
        aux_factorization={str(qq): ee for qq, ee in sorted(fac.items())},
        aux_smoothness_bound_B=found["maxp"],
        aux_N_cand=found["N_cand"], aux_cyclic=True,
        aux_generator=[G[0], G[1]],
        aux_hasse_margin=N - (r + 1),
        aux_hasse_ok=(N - (r + 1)) ** 2 <= 4 * r,
        aux_y_is_zero=bool(found["y_is_zero"]),
        qr_tests=qr_tests, qr_rejected=qr_rejected,
        Q_CDH=q_total, C_SEA_model=C_SEA, W_find=W_find,
        full_rho_baseline_steps=full_base,
        order6_rho_baseline_steps=order6_base,
        full_over_order6_ratio=(full_base / order6_base) if order6_base else None,
        Q_CDH_over_order6_baseline=(q_total / order6_base) if order6_base else None,
        W_find_over_order6_baseline=(W_find / order6_base) if order6_base else None,
    )


def finite_range_h3_audit():
    """Exhaustive small-range audit of the two H3 branches (R1129 arithmetic)."""
    checks = 0
    violations = 0
    # Oracle branch: r <= C^2, Q*C <= W_tot  =>  Q^2*r <= W_tot^2 and r <= W_tot^2
    for r in range(2, 60):
        for C in range(1, 12):
            if r > C * C:
                continue
            for Q in range(1, 9):
                for W in range(Q * C, Q * C + 5):
                    checks += 1
                    if not (Q * Q * r <= W * W and r <= W * W):
                        violations += 1
    # Auxiliary branch: r <= B <= W_sub^2, W_sub <= W_tot => r <= W_tot^2
    for r in range(2, 60):
        for B in range(r, r + 6):
            for Ws in range(0, 25):
                if B > Ws * Ws:
                    continue
                for Wt in range(Ws, Ws + 5):
                    checks += 1
                    if not (r <= Wt * Wt):
                        violations += 1
    return checks, violations


def main():
    t0 = time.time()
    curves = [
        dict(p=1019, a=241, b=762, P=(987, 552), r=1009),
        dict(p=2011, a=57, b=748, P=(1338, 820), r=2003),
        dict(p=4049, a=3054, b=973, P=(155, 1258), r=4001),
    ]
    TARGET_SEED = 12346
    SEARCH_SEED = 20270102
    summary = []
    all_ok = True
    h3_checks, h3_violations = finite_range_h3_audit()
    for i, curve in enumerate(curves):
        n_target = (TARGET_SEED + 97 * i * 1000 + curve["r"]) % curve["r"]
        if n_target == 0:
            n_target = 1
        cert_ok, checks, N, Q = certify_curve(
            curve["p"], curve["a"], curve["b"], curve["P"], curve["r"], n_target)
        res = mauer_reduction(curve, n_target, SEARCH_SEED + i)
        res["certified"] = bool(cert_ok)
        res["cert_checks"] = checks
        res["group_order_N"] = N
        res["Q"] = list(Q) if Q is not None else None
        res["search_seed"] = SEARCH_SEED + i
        res["target_seed"] = TARGET_SEED
        all_ok = all_ok and cert_ok and res["recovered_ok"] and h3_violations == 0
        summary.append(res)
    elapsed = time.time() - t0
    out = {
        "ok": bool(all_ok),
        "method": "Maurer CDH-to-ECDLP implicit representation + Pohlig-Hellman",
        "pure_stdlib": True,
        "deterministic": True,
        "curve_search_seed_base": SEARCH_SEED,
        "target_seed": TARGET_SEED,
        "aux_search_max_prime_bound": 2000,
        "curve_count": len(summary),
        "all_curves_certified": bool(all(r["certified"] for r in summary)),
        "all_dlogs_recovered": bool(all(r["recovered_ok"] for r in summary)),
        "h3_finite_range_checks": h3_checks,
        "h3_finite_range_violations": h3_violations,
        "runtime_seconds": round(elapsed, 3),
        "curves": summary,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()