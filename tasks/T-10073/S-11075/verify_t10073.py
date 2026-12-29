#!/usr/bin/env python3
"""T-10073 deterministic pure-standard-library verifier.

(1) Complete census of F_p-isomorphism classes of short-Weierstrass curves
    y^2 = x^3 + a x + b over the first 20 primes p in [100, 1000]:
    total classes, prime-order classes, anomalous classes (#E = p), and
    comparison of the empirical anomalous fraction with both
    1/(4 sqrt(p)) and the Hurwitz class-number expression H(1-4p)/(2p)
    (computed exactly from reduced positive-definite binary quadratic forms).
(2) Explicit anomalous curve over F_103 (#E = 103), generator P and Q = kP
    (k = 42), lifts modulo p^2, exact [p]Ptilde/[p]Qtilde computation in
    Jacobian coordinates modulo p^2, extraction of the formal parameter
    t = -x/y, evaluation of the truncated formal-group logarithm
    psi(t) mod p^2, and exact recovery of k from psi(p Qtilde)/psi(p Ptilde)
    modulo p.
(3) Explicit non-anomalous prime-order curve over F_101 (#E = 109), lift
    of a generator P modulo p^2, and demonstration that [p]Ptilde reduces
    to a nonzero affine point modulo p (so p Ptilde is not in E_1(Q_p)).

Deterministic; prints one flat scalar-key ECDLP_RESULT_JSON line.
"""
import json
import math
from fractions import Fraction


# ------------------------------- basic number theory -----------------------

def is_prime(n):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else 1


def count_points(p, a, b):
    total = 1  # point at infinity
    for x in range(p):
        total += 1 + legendre((x * x * x + a * x + b) % p, p)
    return total


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    assert legendre(n, p) == 1
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    c = pow(z, q, p)
    r = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def find_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y != 0 and (y * y - rhs) % p == 0:
                return (x, y)
    return None


# ---------------------------- affine arithmetic mod p ----------------------

def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) % p) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(P, n, p, a):
    R = None
    Q = P
    while n:
        if n & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        n >>= 1
    return R


# ------------------------- isomorphism-class census ------------------------

def class_reps(p):
    """Return (a, b, weight) for every F_p-isomorphism class of short
    Weierstrass curves over F_p (p > 3), with Deuring weight 2/|Aut_Fp|."""
    reps = []

    # j = 0: y^2 = x^3 + b, b modulo sixth powers.
    sixth = set(pow(u, 6, p) for u in range(1, p))
    seen = set()
    w0 = Fraction(1, 3) if p % 6 == 1 else Fraction(1)
    for b in range(1, p):
        if b in seen:
            continue
        reps.append((0, b, w0))
        for q in sixth:
            seen.add((b * q) % p)

    # j = 1728: y^2 = x^3 + a x, a modulo fourth powers.
    fourth = set(pow(u, 4, p) for u in range(1, p))
    seen = set()
    w1728 = Fraction(1, 2) if p % 4 == 1 else Fraction(1)
    for a in range(1, p):
        if a in seen:
            continue
        reps.append((a, 0, w1728))
        for q in fourth:
            seen.add((a * q) % p)

    # Generic j != 0,1728: two quadratic twists per j.
    d = 2
    while legendre(d, p) != -1:
        d += 1
    for j in range(1, p):
        if j == 1728 % p:
            continue
        t = (j - 1728) % p
        a = (-3 * j * t) % p
        b = (-2 * j * t * t) % p
        reps.append((a, b, Fraction(1)))
        reps.append((a * d * d % p, b * d * d * d % p, Fraction(1)))
    return reps


def hurwitz_of_discriminant(D):
    """Exact Hurwitz class number of negative discriminant D, using reduced
    positive-definite binary quadratic forms [a,b,c] with b^2-4ac=D and
    weight 2/|Aut_SL2| (1/3 for primitive disc -3, 1/2 for primitive disc -4,
    1 otherwise; this is H(-D) in the positive-argument convention)."""
    assert D < 0 and D % 4 in (0, 1)
    total = Fraction(0)
    amax = math.isqrt((-D) // 3)
    count = 0
    for a in range(1, amax + 1):
        for b in range(-a + 1, a + 1):
            num = b * b - D
            if num % (4 * a) != 0:
                continue
            c = num // (4 * a)
            if c < a:
                continue
            if a == c and b < 0:
                continue
            g = math.gcd(math.gcd(a, abs(b)), c)
            dprim = D // (g * g)
            if dprim == -3:
                total += Fraction(1, 3)
            elif dprim == -4:
                total += Fraction(1, 2)
            else:
                total += Fraction(1)
            count += 1
    assert count > 0
    return total


# ---------------------- Jacobian arithmetic modulo p^2 ----------------------

def jac_double(P, a, M):
    X, Y, Z = P
    if Z % M == 0 or Y % M == 0:
        return (0, 1, 0)
    XX = X * X % M
    YY = Y * Y % M
    YYYY = YY * YY % M
    ZZ = Z * Z % M
    S = 4 * X * YY % M
    MM = (3 * XX + a * ZZ * ZZ) % M
    X3 = (MM * MM - 2 * S) % M
    Y3 = (MM * (S - X3) - 8 * YYYY) % M
    Z3 = (2 * Y * Z) % M
    return (X3, Y3, Z3)


def jac_add(P, Q, a, M):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 % M == 0:
        return Q
    if Z2 % M == 0:
        return P
    Z1Z1 = Z1 * Z1 % M
    Z2Z2 = Z2 * Z2 % M
    U1 = X1 * Z2Z2 % M
    U2 = X2 * Z1Z1 % M
    S1 = Y1 * Z2 * Z2Z2 % M
    S2 = Y2 * Z1 * Z1Z1 % M
    H = (U2 - U1) % M
    R = (S2 - S1) % M
    if H == 0:
        if R == 0:
            return jac_double(P, a, M)
        return (0, 1, 0)
    H2 = H * H % M
    H3 = H * H2 % M
    U1H2 = U1 * H2 % M
    X3 = (R * R - H3 - 2 * U1H2) % M
    Y3 = (R * (U1H2 - X3) - S1 * H3) % M
    Z3 = (H * Z1 * Z2) % M
    return (X3, Y3, Z3)


def jac_mul(P, n, a, M):
    X, Y, Z = P
    for bit in bin(n)[3:]:  # skip leading '0b1'
        X, Y, Z = jac_double((X, Y, Z), a, M)
        if bit == '1':
            X, Y, Z = jac_add((X, Y, Z), P, a, M)
    return (X, Y, Z)


def lift_point(P, a, b, p):
    """Hensel lift (x, y) to (x, y + p s) on y^2 = x^3 + a x + b mod p^2."""
    M = p * p
    x, y = P
    rhs = x * x * x + a * x + b
    diff = rhs - y * y
    assert diff % p == 0
    s = (diff // p) * pow(2 * y, -1, p) % p
    yt = (y + p * s) % M
    assert (yt * yt - rhs) % M == 0
    return (x % M, yt, 1)


# ----------------------- formal group logarithm -----------------------------

def series_mul(u, v, M, n):
    out = [0] * n
    for i, ui in enumerate(u):
        if ui:
            for j, vj in enumerate(v):
                if i + j < n and vj:
                    out[i + j] = (out[i + j] + ui * vj) % M
    return out


def series_inv(u, M, n):
    inv = [0] * n
    inv[0] = pow(u[0], -1, M)
    for k in range(1, n):
        acc = 0
        for i in range(1, k + 1):
            acc = (acc + u[i] * inv[k - i]) % M
        inv[k] = (-acc * inv[0]) % M
    return inv


def formal_log_series(a, b, p, K=10):
    """Truncated formal logarithm psi(t) = integral omega(t) mod p^2 for
    E: y^2 = x^3 + a x + b.  In the parameter t = -x/y, x = u(t)/t^2 where
    u^3 - u^2 + a u t^4 + b t^6 = 0, so u = 1 - a t^4/u - b t^6/u^2."""
    M = p * p
    n = K + 12
    u = [0] * n
    u[0] = 1
    for _ in range(20):
        invu = series_inv(u, M, n)
        invu2 = series_mul(invu, invu, M, n)
        new = [0] * n
        new[0] = 1
        for i in range(1, n):
            val = 0
            if i >= 4:
                val += a * invu[i - 4]
            if i >= 6:
                val += b * invu2[i - 6]
            new[i] = (-val) % M
        if new == u:
            break
        u = new
    # x = u t^{-2}; dx/dt = (t^{-3}) * sum_i (i-2) u_i t^i
    # 2 y = -2 x/t = -2 u t^{-3}; ratio cancels t^{-3}.
    num = [((i - 2) * u[i]) % M for i in range(n)]
    den = [(-2 * u[i]) % M for i in range(n)]
    omega = series_mul(num, series_inv(den, M, n), M, n)
    psi = [0] * (K + 2)
    for k in range(K + 1):
        psi[k + 1] = omega[k] * pow(k + 1, -1, M) % M
    return psi, omega


def eval_poly(coeffs, t, M):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * t + c) % M
    return acc


def padic_lift_attack(p, a, b, k):
    M = p * p
    order = count_points(p, a, b)
    assert order == p and is_prime(order)
    P = find_point(p, a, b)
    assert P is not None
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert ec_mul(P, p, p, a) is None  # order p
    Q = ec_mul(P, k, p, a)
    assert Q is not None
    assert ec_mul(Q, p, p, a) is None

    Ptil = lift_point(P, a, b, p)
    Qtil = lift_point(Q, a, b, p)

    def formal_parameter(pt):
        R = jac_mul(pt, p, a, M)
        X, Y, Z = R
        assert Z % p == 0, "lifted [p] point must reduce to O mod p"
        assert Y % p != 0, "Y must be invertible mod p^2"
        t = (-X * Z % M) * pow(Y, -1, M) % M
        assert t % p == 0
        assert t % M != 0
        return t, R

    tP, RP = formal_parameter(Ptil)
    tQ, RQ = formal_parameter(Qtil)
    assert tQ % M == (k * tP) % M

    psi, omega = formal_log_series(a, b, p, K=10)
    # Sanity: first nonlinear terms of the formal log: 2a/5 * t^5 + 3b/7 * t^7.
    assert psi[5] == (2 * a * pow(5, -1, M)) % M
    assert psi[7] == (3 * b * pow(7, -1, M)) % M
    psiP = eval_poly(psi, tP, M)
    psiQ = eval_poly(psi, tQ, M)
    assert psiP % p == 0 and psiQ % p == 0
    assert psiP == tP and psiQ == tQ  # higher terms vanish mod p^2
    u = psiP // p
    v = psiQ // p
    assert u % p != 0
    k_recovered = (v % p) * pow(u % p, -1, p) % p
    assert k_recovered == k % p
    return {
        'order': order,
        'P': P,
        'Q': Q,
        'tP': tP,
        'tQ': tQ,
        'psiP': psiP,
        'psiQ': psiQ,
        'k_recovered': k_recovered,
        'omega': omega,
        'psi': psi,
    }


def non_anomalous_obstruction(p, a, b):
    M = p * p
    order = count_points(p, a, b)
    assert is_prime(order) and order != p
    P = find_point(p, a, b)
    assert P is not None
    assert ec_mul(P, order, p, a) is None
    # Direct mod-p multiplication is a nonzero affine point because p mod order != 0.
    pP = ec_mul(P, p, p, a)
    assert pP is not None
    assert p % order != 0
    Ptil = lift_point(P, a, b, p)
    X, Y, Z = jac_mul(Ptil, p, a, M)
    assert Z % p != 0, "non-anomalous [p]Ptilde must stay finite mod p"
    Zi = pow(Z, -1, M)
    x2 = X * Zi * Zi % M
    y2 = Y * Zi * Zi * Zi % M
    assert (y2 * y2 - (x2 ** 3 + a * x2 + b)) % M == 0
    assert (x2 % p, y2 % p) == pP
    return {
        'order': order,
        'P': P,
        'pP': pP,
        'lifted_pP': (x2, y2),
    }


def main():
    # ---------------- Part 1: census over 20 primes ----------------
    primes = [p for p in range(100, 1001) if is_prime(p)][:20]
    assert len(primes) == 20

    total_classes = 0
    total_prime = 0
    total_anom = 0
    total_weighted_anom = Fraction(0)
    hurwitz_unweighted_matches = 0
    hurwitz_weighted_matches = 0
    mass_matches_2p = 0
    max_dev_4sqrt = 0.0
    max_dev_huwitz2p = 0.0

    print("CENSUS (complete F_p-isomorphism classes, p>3):")
    print("  p   classes  prime_order  anomalous  emp_frac  "
          "1/(4sqrtp)  H/(2p)  H_exact  w_anom")
    for p in primes:
        reps = class_reps(p)
        assert len(reps) == len(set((a, b) for a, b, _ in reps))
        # Verify no singular representative and weighted mass = 2p.
        mass = sum((w for _, _, w in reps), Fraction(0))
        assert mass == 2 * p
        mass_matches_2p += 1
        anom = 0
        prime_ord = 0
        weighted_anom = Fraction(0)
        for a, b, w in reps:
            assert (4 * a ** 3 + 27 * b ** 2) % p != 0
            r = count_points(p, a, b)
            if is_prime(r):
                prime_ord += 1
                if r == p:
                    anom += 1
                    weighted_anom += w
        H = hurwitz_of_discriminant(1 - 4 * p)
        if Fraction(anom) == H:
            hurwitz_unweighted_matches += 1
        if weighted_anom == H:
            hurwitz_weighted_matches += 1
        emp = anom / len(reps)
        b1 = 1.0 / (4.0 * math.sqrt(p))
        bH = float(H / (2 * p))
        max_dev_4sqrt = max(max_dev_4sqrt, abs(emp - b1))
        max_dev_huwitz2p = max(max_dev_huwitz2p, abs(emp - bH))
        total_classes += len(reps)
        total_prime += prime_ord
        total_anom += anom
        total_weighted_anom += weighted_anom
        print(f"  {p:3d} {len(reps):7d} {prime_ord:11d} {anom:10d} "
              f"{emp:9.5f} {b1:11.5f} {bH:7.5f} "
              f"{str(Fraction(anom) == H):>7s} {float(weighted_anom):6.3f}")

    assert hurwitz_weighted_matches == 20
    print(f"Census totals: classes={total_classes}, prime_order={total_prime}, "
          f"anomalous={total_anom}, weighted_anomalous={float(total_weighted_anom):.6f}, "
          f"weighted_H_exact_matches={hurwitz_weighted_matches}/20, "
          f"unweighted_H_exact_matches={hurwitz_unweighted_matches}/20, "
          f"weighted_mass_equals_2p={mass_matches_2p}/20")

    # ---------------- Part 2: anomalous lift and log recovery ----------------
    p_an, a_an, b_an, k_exp = 103, 1, 4, 42
    an = padic_lift_attack(p_an, a_an, b_an, k_exp)
    print("\nANOMALOUS P-ADIC LIFT / FORMAL LOG RECOVERY:")
    print(f"  E/F_{p_an}: y^2 = x^3 + {a_an}x + {b_an}, #E = {an['order']} = p")
    print(f"  P = {an['P']}, Q = {an['Q']} = {k_exp} P")
    print(f"  t([p]Ptilde) = {an['tP']} mod {p_an**2}, "
          f"t([p]Qtilde) = {an['tQ']} mod {p_an**2}")
    print(f"  psi coefficients mod p^2 (up to t^11): {an['psi'][:12]}")
    print(f"  psi(tP) = {an['psiP']}, psi(tQ) = {an['psiQ']} (equal t mod p^2)")
    print(f"  recovered k = {an['k_recovered']} (expected {k_exp})")
    assert an['k_recovered'] == k_exp

    # ---------------- Part 3: non-anomalous obstruction ----------------
    p_na, a_na, b_na = 101, 1, 46
    na = non_anomalous_obstruction(p_na, a_na, b_na)
    print("\nNON-ANOMALOUS LIFT OBSTRUCTION:")
    print(f"  E/F_{p_na}: y^2 = x^3 + {a_na}x + {b_na}, #E = {na['order']} (prime, != p)")
    print(f"  P = {na['P']}, [p]P mod p = {na['pP']} != O")
    print(f"  lifted [p]Ptilde mod p^2 = {na['lifted_pP']} "
          f"(reduces to nonzero affine point mod p; not in E_1)")

    ok = (
        total_classes == 5992
        and total_prime == 555
        and total_anom == 90
        and hurwitz_weighted_matches == 20
        and hurwitz_unweighted_matches == 19
        and mass_matches_2p == 20
        and an['k_recovered'] == k_exp
        and an['psiP'] == an['tP']
        and an['psiQ'] == an['tQ']
        and na['pP'] is not None
        and (na['lifted_pP'][0] % p_na, na['lifted_pP'][1] % p_na) == na['pP']
    )
    assert ok

    result = {
        "census_primes": len(primes),
        "census_classes_total": total_classes,
        "census_prime_order_total": total_prime,
        "census_anomalous_total": total_anom,
        "census_hurwitz_unweighted_matches": hurwitz_unweighted_matches,
        "census_hurwitz_weighted_matches": hurwitz_weighted_matches,
        "census_weighted_mass_equals_2p": mass_matches_2p,
        "census_max_dev_1_over_4sqrtp": round(max_dev_4sqrt, 6),
        "census_max_dev_hurwitz_over_2p": round(max_dev_huwitz2p, 6),
        "padic_p": p_an,
        "padic_a": a_an,
        "padic_b": b_an,
        "padic_order": an['order'],
        "padic_k_expected": k_exp,
        "padic_k_recovered": an['k_recovered'],
        "padic_tP_mod_p2": an['tP'],
        "padic_tQ_mod_p2": an['tQ'],
        "padic_psiP_equals_tP": an['psiP'] == an['tP'],
        "padic_psiQ_equals_tQ": an['psiQ'] == an['tQ'],
        "padic_formal_log_ratio_recovered": an['k_recovered'],
        "nonanom_p": p_na,
        "nonanom_a": a_na,
        "nonanom_b": b_na,
        "nonanom_order": na['order'],
        "nonanom_p_mod_r": p_na % na['order'],
        "nonanom_pP_is_O_mod_p": False,
        "nonanom_pP_mod_p_x": na['pP'][0],
        "nonanom_pP_mod_p_y": na['pP'][1],
        "ok": ok,
    }
    # Enforce flat scalar top-level JSON result.
    assert all(not isinstance(v, (dict, list)) for v in result.values())
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))
    if not ok:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
