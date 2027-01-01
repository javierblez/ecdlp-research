#!/usr/bin/env python3
"""Deterministic pure-Python Maurer CDH-to-ECDLP benchmark on j = 0
pseudo-Mersenne prime-order curves.

For each certified curve E_b / F_p : y^2 = x^3 + b (p = 2^k - c = 1 mod 3,
prime order r = #E_b(F_p), cofactor h = 1) with explicit data
(k, c, p, b, beta, P, r, lambda), the script:

1. searches a deterministic LCG stream of auxiliary elliptic curves
   E_tilde / F_r : y^2 = x^3 + A*x + B inside the Hasse interval until it finds
   a curve with a B-smooth order N, a cyclic group, and a generator G;
2. represents every field element a in F_r implicitly as [a]P on the
   original curve and implements field multiplication through a simulated
   CDH oracle (each query increments Q_CDH); field addition is group
   addition, zero testing and equality are group point comparisons;
3. tests whether the unknown scalar n (represented by the target Q = [n]P)
   is the x-coordinate of an F_r-rational point on E_tilde, computes the
   implicit y-coordinate by Tonelli-Shanks in implicit representation, and
   recovers m = log_G(P_unknown) by Pohlig-Hellman on E_tilde(F_r);
4. outputs n_rec = x([m]G), verifies [n_rec]P = Q, and compares the measured
   CDH query count Q_CDH, smoothness bound B, and search cost W_find with the
   calibrated order-6 Pollard-rho baseline S_base = min{s : 6*s^2 >= r - 1}.

Only Python's standard library is used.  The final stdout line is
ECDLP_RESULT_JSON: {...}.  Runtime is a few seconds, well under 90 s.
"""
import json
import math
import time

CURVE_SEARCH_SEED = 20270102
TARGET_SEED = 12346
AUDIT_CURVE_SEARCH_MAXP = 200

# Explicit certified strict prime-order j = 0 pseudo-Mersenne curves.
CURVES = [
    dict(k=10, c=3, p=1021, b=10, beta=652, P=(1, 197), r=1069, lam=982),
    dict(k=12, c=3, p=4093, b=2, beta=902, P=(1, 4029), r=3967, lam=3078),
    dict(k=13, c=1, p=8191, b=7, beta=90, P=(1, 256), r=8011, lam=89),
    dict(k=14, c=3, p=16381, b=11, beta=3393, P=(1, 256), r=16633, lam=12622),
    dict(k=16, c=15, p=65521, b=17, beta=16673, P=(1, 1086), r=65353, lam=64181),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def ceil_div_sqrt_order6(r: int) -> int:
    """Least s with 6*s^2 >= r - 1 (calibrated order-6 rho baseline)."""
    target = max(0, r - 1)
    s = math.isqrt((target + 5) // 6)
    while 6 * s * s < target:
        s += 1
    return s


def ceil_sqrt(n: int) -> int:
    """Least s with s^2 >= n (full-group sqrt baseline)."""
    if n <= 0:
        return 0
    s = math.isqrt(n)
    if s * s < n:
        s += 1
    return s


def least_s_with_6s2_ge(n: int) -> int:
    """Least s with 6*s^2 >= n."""
    if n <= 0:
        return 0
    s = math.isqrt((n + 5) // 6)
    while 6 * s * s < n:
        s += 1
    return s


# ---------- original curve E_b : y^2 = x^3 + b over F_p ----------
def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


# ---------- auxiliary curve numeric arithmetic over F_r ----------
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
        lam = (3 * x1 * x1 + A) * pow(2 * y1 % r, r - 2, r) % r
    else:
        lam = (y2 - y1) * pow((x2 - x1) % r, r - 2, r) % r
    x3 = (lam * lam - x1 - x2) % r
    y3 = (lam * (x1 - x3) - y1) % r
    return (x3, y3)


def aux_mul(k, P, A, r):
    R = None
    Q = P
    while k:
        if k & 1:
            R = aux_add(R, Q, A, r)
        Q = aux_add(Q, Q, A, r)
        k >>= 1
    return R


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


# ---------- implicit field F_r via original group points ----------
class ImplicitField:
    """Field F_r whose elements are represented as [a]P on E_b(F_p)."""
    def __init__(self, r, p, point_of, oracle):
        self.r = r
        self.p = p
        self.point_of = point_of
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
        return ec_add(a, b, self.p)

    def neg(self, a):
        if a is None:
            return None
        return ec_neg(a, self.p)

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        if a is None or b is None:
            self.oracle.count += 1
            return None
        return self.oracle.mul(a, b)

    def smul(self, a, k):
        """Small known-integer scalar multiple by group additions only."""
        res = None
        base = a
        kk = k
        while kk:
            if kk & 1:
                res = self.add(res, base)
            if kk > 1:
                base = self.add(base, base)
            kk >>= 1
        return res

    def pow(self, a, e):
        res = self.one
        base = a
        while e:
            if e & 1:
                res = self.mul(res, base)
            e >>= 1
            if e:
                base = self.mul(base, base)
        return res


class CDHOracle:
    """Simulated ideal CDH oracle for the cyclic group <P> of prime order r.

    Secret tables map every group point to its scalar exponent; only the
    oracle internals use them, while the reduction sees group points only.
    """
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


# ---------- Jacobian arithmetic over implicit F_r ----------
class JacOps:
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

    def mul(self, k, P):
        R = None
        Q = P
        while k:
            if k & 1:
                R = self.add(R, Q)
            Q = self.dbl(Q)
            k >>= 1
        return R

    def eq_known_affine(self, Q, known):
        F = self.F
        if known is None:
            return Q is None or Q[2] is None
        if Q is None or Q[2] is None:
            return False
        X, Y, Z = Q
        x0, y0 = known
        Z2 = F.mul(Z, Z)
        Z3 = F.mul(Z2, Z)
        lhsx = F.mul(F.from_int(x0), Z2)
        lhsy = F.mul(F.from_int(y0), Z3)
        return X == lhsx and Y == lhsy


# ---------- implicit arithmetic helpers ----------
def legendre_implicit(F, z, r):
    if z is None:
        return 0
    w = F.pow(z, (r - 1) // 2)
    if w == F.one:
        return 1
    if w == F.neg_one:
        return -1
    raise ValueError("invalid Legendre symbol in implicit field")


def implicit_sqrt(F, z, r, nonres):
    """Tonelli-Shanks in implicit representation F_r."""
    if z is None:
        return None
    if r % 4 == 3:
        y = F.pow(z, (r + 1) // 4)
        if F.mul(y, y) != z:
            raise ValueError("sqrt verification failed")
        return y
    q = r - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    c = F.from_int(pow(nonres, q, r))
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


def build_original_group(p, b, r, P0):
    point_of = [None] * r
    scalar_of = {None: 0}
    cur = None
    for k in range(1, r):
        cur = ec_add(cur, P0, p)
        point_of[k] = cur
        scalar_of[cur] = k
    return point_of, scalar_of


def find_generator_numeric(r, A, B, N, fac, is_sq, sqrt_tab, max_x_tries=300):
    """Find a numeric point G of exact order N (hence cyclic group)."""
    tries = 0
    for x in range(r):
        v = ((x * x % r) * x + A * x + B) % r
        if v == 0:
            G = (x, 0)
        elif is_sq[v]:
            G = (x, sqrt_tab[v])
        else:
            continue
        tries += 1
        ok = True
        for l in fac:
            if aux_mul(N // l, G, A, r) is None:
                ok = False
                break
        if ok:
            return G
        if tries >= max_x_tries:
            return None
    return None


def ph_recover(P_unknown_jac, G, N, fac, A, r, J, F):
    """Pohlig-Hellman on cyclic E_tilde(F_r) in implicit representation."""
    residues = []
    moduli = []
    digit_checks = 0
    for l, e in fac.items():
        m_k = 0
        lk = 1
        gamma = aux_mul(N // l, G, A, r)
        table = [None]
        cur = None
        for _ in range(1, l):
            cur = aux_add(cur, gamma, A, r)
            table.append(cur)
        for _k in range(e):
            mkG_num = aux_mul(m_k, G, A, r)
            mkG_imp = None if mkG_num is None else (
                F.from_int(mkG_num[0]), F.from_int(mkG_num[1]), F.one)
            R = J.add(P_unknown_jac, J.neg(mkG_imp))
            cofactor = N // (l ** (_k + 1))
            Q = J.mul(cofactor, R)
            digit = None
            for t in range(l):
                digit_checks += 1
                if J.eq_known_affine(Q, table[t]):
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
        inv = pow(Mi, -1, m)
        m_res = (m_res + a * Mi * inv) % M
    return m_res, digit_checks


def certify_curve(curve, is_sq_p, sqrt_tab_p):
    k, c, p, b = curve['k'], curve['c'], curve['p'], curve['b']
    beta, P0, r, lam = curve['beta'], curve['P'], curve['r'], curve['lam']
    checks = {}
    checks['p_equals_2k_minus_c'] = (p == (1 << k) - c)
    checks['p_prime'] = is_prime(p)
    checks['p_gt_3'] = p > 3
    checks['p_mod3_eq1'] = (p % 3 == 1)
    checks['b_nonzero'] = (b % p != 0)
    checks['discriminant_nonzero'] = (27 * b * b) % p != 0
    checks['beta_order3'] = ((beta * beta + beta + 1) % p == 0)
    # exact point count by direct Legendre enumeration
    total = 1
    for x in range(p):
        v = (x * x % p * x + b) % p
        if v == 0:
            total += 1
        elif is_sq_p[v]:
            total += 2
    checks['direct_point_count_equals_r'] = (total == r)
    checks['r_prime'] = is_prime(r)
    checks['P_on_curve'] = (P0 is not None and
                            (P0[1] * P0[1] - (P0[0] ** 3 + b)) % p == 0)
    checks['r_times_P_is_infinity'] = (ec_mul(r, P0, p) is None)
    checks['lambda_order3'] = ((lam * lam + lam + 1) % r == 0)
    phiP = ((beta * P0[0]) % p, P0[1])
    checks['phi_endomorphism'] = (ec_mul(lam, P0, p) == phiP)
    return all(checks.values()), checks, total


def mauer_reduction(curve, n_target, search_seed):
    k, c, p, b, r = curve['k'], curve['c'], curve['p'], curve['b'], curve['r']
    P0 = curve['P']
    point_of, scalar_of = build_original_group(p, b, r, P0)
    oracle = CDHOracle(r, point_of, scalar_of)
    F = ImplicitField(r, p, point_of, oracle)
    Q_orig = point_of[n_target % r]

    is_sq, sqrt_tab = find_sqrt_tables(r)
    x3 = [(x * x % r) * x % r for x in range(r)]
    nonres = 2
    while pow(nonres, (r - 1) // 2, r) != r - 1:
        nonres += 1

    lcg = search_seed & 0x7fffffff
    idx = 0
    qr_tests = 0
    qr_rejected = 0
    found = None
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
        fac = factor(N)
        maxp = max(fac)
        if maxp > AUDIT_CURVE_SEARCH_MAXP:
            continue
        G = find_generator_numeric(r, A, B, N, fac, is_sq, sqrt_tab)
        if G is None:
            continue
        # implicit Legendre test whether x = n is on E_tilde(F_r)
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
        q_search = oracle.count
        found = dict(raw_idx=raw_idx, A=A, B=B, N=N, fac=fac, maxp=maxp,
                     G=G, P_unk=P_unk, N_cand=idx, y_is_zero=(leg == 0))
        break
    if found is None:
        raise RuntimeError("no suitable auxiliary curve found")
    A, B, N, fac, G = found['A'], found['B'], found['N'], found['fac'], found['G']
    J = JacOps(F, A, B)
    m, digit_checks = ph_recover(found['P_unk'], G, N, fac, A, r, J, F)
    q_total = oracle.count
    q_ph = q_total - q_search
    mG = aux_mul(m, G, A, r)
    if mG is None:
        n_rec = None
    else:
        n_rec = mG[0] % r
    ok = (n_rec is not None and ec_mul(n_rec, P0, p) == Q_orig)
    # Hasse check: (N - (r + 1))^2 <= 4r
    hasse_margin = N - (r + 1)
    hasse_ok = hasse_margin * hasse_margin <= 4 * r
    order6_base = ceil_div_sqrt_order6(r)
    full_base = ceil_sqrt(max(0, r - 1))
    C_SEA = r  # direct Legendre point-count lookups per candidate curve
    W_find = found['N_cand'] * C_SEA
    W_sub_model = least_s_with_6s2_ge(found['maxp'])
    return dict(
        k=k, c=c, p=p, b=b, beta=curve['beta'], P=list(P0), r=r, **{'lambda': curve['lam']},
        n_target=n_target % r, n_recovered=n_rec, recovered_ok=bool(ok),
        search_seed=search_seed, target_seed=TARGET_SEED,
        aux_A=A, aux_B=B, aux_N=N,
        aux_factorization={str(q): e for q, e in sorted(fac.items())},
        aux_smoothness_bound_B=found['maxp'],
        aux_N_cand=found['N_cand'],
        aux_raw_candidate_index=found['raw_idx'],
        aux_cyclic=True,
        aux_generator=[G[0], G[1]],
        aux_hasse_margin=hasse_margin,
        aux_hasse_ok=bool(hasse_ok),
        aux_y_is_zero=bool(found['y_is_zero']),
        qr_tests=qr_tests,
        qr_rejected=qr_rejected,
        Q_CDH=q_total,
        Q_CDH_search=q_search,
        Q_CDH_ph=q_ph,
        ph_digit_checks=digit_checks,
        C_SEA_model=C_SEA,
        W_find=W_find,
        W_sub_model=W_sub_model,
        order6_rho_baseline_steps=order6_base,
        full_rho_baseline_steps=full_base,
        full_over_order6_ratio=(full_base / order6_base) if order6_base else None,
        Q_CDH_over_order6_baseline=(q_total / order6_base) if order6_base else None,
        W_find_over_order6_baseline=(W_find / order6_base) if order6_base else None,
    )


def finite_range_h3_audit():
    """Exhaustive small-range check of the two H3 arithmetic branches."""
    checks = 0
    violations = 0
    # Oracle branch: r-1 <= 6*c*C^2 and Q*C <= W_tot
    for r in range(2, 49):
        r1 = r - 1
        for c in range(1, 5):
            for C in range(1, 11):
                if r1 > 6 * c * C * C:
                    continue
                for Q in range(1, 7):
                    for W in range(Q * C, Q * C + 4):
                        checks += 1
                        if not (Q * Q * r1 <= 6 * c * W * W and r1 <= 6 * c * W * W):
                            violations += 1
    # Auxiliary branch: r-1 <= B <= 6*c*W_sub^2 <= 6*c*W_tot^2
    for r in range(2, 49):
        r1 = r - 1
        for c in range(1, 5):
            for B in range(r1, r1 + 4):
                for Ws in range(0, 20):
                    if B > 6 * c * Ws * Ws:
                        continue
                    for Wt in range(Ws, Ws + 4):
                        checks += 1
                        if not (r1 <= 6 * c * Wt * Wt):
                            violations += 1
    return checks, violations


def main():
    t0 = time.time()
    summary_curves = []
    all_certified = True
    all_recovered = True
    h3_checks, h3_violations = finite_range_h3_audit()
    for idx, curve in enumerate(CURVES):
        p = curve['p']
        is_sq_p, sqrt_tab_p = find_sqrt_tables(p)
        cert_ok, cert_checks, counted = certify_curve(curve, is_sq_p, sqrt_tab_p)
        all_certified = all_certified and cert_ok
        n_target = (TARGET_SEED + 97 * curve['k'] + curve['c']) % curve['r']
        if n_target == 0:
            n_target = 1
        seed = CURVE_SEARCH_SEED + idx
        res = mauer_reduction(curve, n_target, seed)
        res['certified'] = bool(cert_ok)
        res['cert_checks'] = cert_checks
        res['direct_point_count'] = counted
        all_recovered = all_recovered and res['recovered_ok']
        summary_curves.append(res)
    elapsed = time.time() - t0
    out = {
        'ok': bool(all_certified and all_recovered and h3_violations == 0),
        'method': 'Maurer CDH-to-ECDLP implicit representation + Pohlig-Hellman',
        'pure_stdlib': True,
        'deterministic': True,
        'curve_search_seed_base': CURVE_SEARCH_SEED,
        'target_seed': TARGET_SEED,
        'aux_search_max_prime_bound': AUDIT_CURVE_SEARCH_MAXP,
        'curve_count': len(summary_curves),
        'all_curves_certified': bool(all_certified),
        'all_dlogs_recovered': bool(all_recovered),
        'h3_finite_range_checks': h3_checks,
        'h3_finite_range_violations': h3_violations,
        'runtime_seconds': round(elapsed, 3),
        'curves': summary_curves,
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))


if __name__ == '__main__':
    main()
