#!/usr/bin/env python3
"""
T-9491: Does a 2-isogeny volcano transfer alter the Pollard-rho collision cost
on the odd prime subgroup E[r]?

Self-contained pure-Python experiment (standard library only).

Curves: E : y^2 = x^3 + a x^2 + b x over F_p, p in [2^16, 2^19], with a rational
2-torsion point T2=(0,0) and #E(F_p)=2r, r prime.  For each E we form the
Vélu 2-isogenous curve E' : Y^2 = X^3 - 2a X^2 + (a^2-4b) X.

FORMULA CORRECTION (important)
-----------------------------
The task's displayed map phi(x,y) = (x + b/x, y(1 - b/x^2)) does NOT land on the
stated E' : Y^2 = X^3 - 2a X^2 + (a^2-4b) X, and the homomorphism test fails
with it (verified numerically).  The exact Vélu 2-isogeny with kernel {O,T2}
onto that stated E' is the same map with the standard x-shift

    phi(x,y) = (x + b/x + a, y*(1 - b/x^2)).

Indeed, in the unshifted coordinate X=x+b/x the image is
Y^2 = X^3 + a X^2 - 4b X - 4ab, and putting Z = X + a gives exactly
Z^3 - 2a Z^2 + (a^2-4b) Z.  This script uses the corrected exact map.  The
r-subgroup E'[r] and all DLP/cost results are unaffected by this target
coordinate shift (the two targets are isomorphic).

Method
------
* Exact point counts by Legendre summation; E has order 2r with r prime and is
  ordinary (for p>4 a supersingular curve has #E=p+1).
* 10 random scalars per curve, each on 3 random points of E[r]: check
  [n]phi(P) = phi([n]P), plus structural/kernel checks.
* 40 independent 16-branch Teske-style rho trials on E[r] and 40 independent
  ones on E'[r] per curve (400 cost trials total).  Each trial solves
  (g,q) with q=[n]g using a 16-branch walk and Floyd cycle detection; the
  recovered log is checked by [n_rec]g == q.
* A further 40 transferred instances per curve (same n and start as the E
  trials, but replaced by (phi(g), phi(q)) on E') check 100% log preservation
  (200 transfer solves total).
* T_coll is the number of tortoise steps until the Floyd collision.  The
  normalized value is T_coll / sqrt(pi*r/2).  Welch's two-sample t-test is
  applied to the pooled normalized E vs E' samples (and per curve).
"""

import json
import math
import os
import random
import time

# Curves found by an offline search and verified exactly below: (p, a, b)
# #E = 2r with r prime; p in [2^16, 2^19]; ordinary.
CURVES = [
    (65537, 1174, 712),          # #E = 65266 = 2*32633
    (131071, 46, 1573),          # #E = 130366 = 2*65183
    (262147, 261113, 261076),    # #E = 261298 = 2*130649
    (393241, 393022, 392509),    # #E = 392386 = 2*196193
    (524287, 522758, 523552),    # #E = 523522 = 2*261761
]

BASE_SEED = 9491
N_E_TRIALS = 40
N_EP_TRIALS = 40
N_TRANSFER = 40
N_HOM_SCALARS = 10
N_HOM_POINTS = 3
N_STRUCT_POINTS = 5


# ---------------------------------------------------------------------------
# Number theory / finite-field utilities
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
        if a >= n:
            continue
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


def mod_sqrt(a, p):
    """Tonelli-Shanks square root mod p (or None)."""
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def count_points(p, a, b, c=0):
    """Exact #E(F_p) for y^2 = x^3 + a x^2 + b x + c (Legendre summation)."""
    s = 0
    half = (p - 1) // 2
    for x in range(p):
        xm = (x * x) % p
        f = (xm * x + a * xm + b * x + c) % p
        if f:
            s += 1 if pow(f, half, p) == 1 else -1
    return p + 1 + s


# ---------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p: y^2 = x^3 + a x^2 + b x + c.
# None is the point at infinity.
# ---------------------------------------------------------------------------
def ec_add(P, Q, p, a, b, c=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a * x1 + b) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - a - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a, b, c=0):
    if P is None:
        return None
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a, b, c)
        Q = ec_add(Q, Q, p, a, b, c)
        k >>= 1
    return R


def ec_on(P, p, a, b, c=0):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x * x + b * x + c)) % p == 0


def find_point(p, a, b, c=0, rng=None):
    """A non-zero F_p point (deterministic search if rng is None)."""
    rng = rng or random.Random(12345)
    while True:
        x = rng.randrange(p)
        f = (x * x * x + a * x * x + b * x + c) % p
        if f == 0:
            continue
        y = mod_sqrt(f, p)
        if y is not None:
            return (x, y)


# ---------------------------------------------------------------------------
# Vélu 2-isogeny with kernel {O, (0,0)} onto the stated E'.
# Corrected x-shift: X = x + b/x + a, Y = y*(1 - b/x^2).
# ---------------------------------------------------------------------------
def phi2(P, p, a, b):
    if P is None:
        return None
    x, y = P
    if x == 0:  # T2=(0,0) is the non-identity kernel point
        return None
    xi = pow(x, p - 2, p)
    X = (x + b * xi + a) % p
    Y = (y * (1 - b * xi % p * xi % p)) % p
    return (X, Y)


def curve_ep(p, a, b):
    return (-2 * a) % p, (a * a - 4 * b) % p, 0


# ---------------------------------------------------------------------------
# 16-branch Pollard-rho (Teske-style parallel walk, Floyd collision detection)
# ---------------------------------------------------------------------------
def rho_solve_one(p, a, b, c, g, q, r, u, v, alpha, beta):
    """Solve q=[n]g on the cyclic r-subgroup, starting from [u]g+[v]q.

    Step points S_j = [alpha_j]g + [beta_j]q; branch j = x mod 16.
    Returns (n_recovered, tortoise_steps) or None on O-hit/degeneration.
    """
    S = []
    for j in range(16):
        P = ec_add(ec_mul(alpha[j], g, p, a, b, c),
                   ec_mul(beta[j], q, p, a, b, c), p, a, b, c)
        S.append(g if P is None else P)

    P0 = ec_add(ec_mul(u, g, p, a, b, c), ec_mul(v, q, p, a, b, c), p, a, b, c)
    if P0 is None:
        return None
    A, B = u % r, v % r

    def step(P, A, B):
        # If the walk lands on O, use branch 0.  The representation stays
        # consistent: O = A*g+B*q and O+S_j = S_j = alpha_j*g+beta_j*q.
        j = 0 if P is None else (P[0] & 15)
        Pn = ec_add(P, S[j], p, a, b, c)
        return Pn, (A + alpha[j]) % r, (B + beta[j]) % r

    tort = step(P0, A, B)             # 1 tortoise step
    hare = step(*step(P0, A, B))      # 2 hare steps
    tsteps = 1
    while tort[0] != hare[0]:
        tort = step(*tort)
        tsteps += 1
        hare = step(*step(*hare))
        if tsteps > 50 * r:
            return None

    (Pt, At, Bt) = tort
    (Ph, Ah, Bh) = hare
    # Pt == Ph, so (At-Ah) + n*(Bt-Bh) == 0 (mod r)
    db = (Bt - Bh) % r
    if db == 0:
        return None
    n = ((Ah - At) % r) * pow(db, r - 2, r) % r
    if ec_mul(n, g, p, a, b, c) != q:
        return None
    return n, tsteps


def random_start(rng, g, q, r, p, a, b, c):
    while True:
        u = rng.randrange(r)
        v = rng.randrange(r)
        P0 = ec_add(ec_mul(u, g, p, a, b, c), ec_mul(v, q, p, a, b, c), p, a, b, c)
        if P0 is not None:
            return u, v


def solve_cost_instance(p, a, b, c, g, q, r, rng, alpha, beta, max_attempts=200):
    """One independent cost instance; retry the start if the walk hits O."""
    n = rng.randrange(1, r)
    q = ec_mul(n, g, p, a, b, c)
    u, v = random_start(rng, g, q, r, p, a, b, c)
    for _ in range(max_attempts):
        res = rho_solve_one(p, a, b, c, g, q, r, u, v, alpha, beta)
        if res is not None:
            return n, u, v, res
        u, v = random_start(rng, g, q, r, p, a, b, c)
    raise RuntimeError("cost instance failed to resolve")


# ---------------------------------------------------------------------------
# Welch's two-sample t-test (two-sided) via the regularized incomplete beta
# function (Numerical Recipes betacf/betai).
# ---------------------------------------------------------------------------
def _betacf(a, b, x):
    MAXIT = 300
    EPS = 3.0e-14
    FPMIN = 1.0e-300
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < FPMIN:
        d = FPMIN
    d = 1.0 / d
    h = d
    for m in range(1, MAXIT + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < FPMIN:
            d = FPMIN
        c = 1.0 + aa / c
        if abs(c) < FPMIN:
            c = FPMIN
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < FPMIN:
            d = FPMIN
        c = 1.0 + aa / c
        if abs(c) < FPMIN:
            c = FPMIN
        d = 1.0 / d
        de = d * c
        h *= de
        if abs(de - 1.0) < EPS:
            break
    return h


def _betai(a, b, x):
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    lbeta = math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
    bt = math.exp(lbeta + a * math.log(x) + b * math.log1p(-x))
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def welch_ttest(x1, x2):
    n1, n2 = len(x1), len(x2)
    m1 = sum(x1) / n1
    m2 = sum(x2) / n2
    v1 = sum((t - m1) ** 2 for t in x1) / (n1 - 1)
    v2 = sum((t - m2) ** 2 for t in x2) / (n2 - 1)
    se2 = v1 / n1 + v2 / n2
    if se2 == 0:
        return 0.0, 0.0, 1.0
    t = (m1 - m2) / math.sqrt(se2)
    df = se2 * se2 / ((v1 / n1) ** 2 / (n1 - 1) + (v2 / n2) ** 2 / (n2 - 1))
    p = _betai(df / 2.0, 0.5, df / (df + t * t))
    return t, df, p


def mean_se(xs):
    n = len(xs)
    m = sum(xs) / n
    var = sum((x - m) ** 2 for x in xs) / (n - 1)
    return m, math.sqrt(var / n)


# ---------------------------------------------------------------------------
# One curve
# ---------------------------------------------------------------------------
def run_curve(p, a, b, seed, n_e, n_ep, n_xfer, count_ep=True):
    t0 = time.time()
    ap, bp, cp = curve_ep(p, a, b)
    res = {
        "p": p, "a": a, "b": b, "ap": ap, "bp": bp,
        "p_prime": is_prime(p),
        "discriminant_nonzero": (b % p != 0 and (a * a - 4 * b) % p != 0),
        "count_E": None, "r": None, "r_prime": None, "ordinary": None,
        "count_E_prime": None,
        "Er_order_r": False, "Epr_order_r": False,
        "hom_checks_passed": 0, "hom_checks_total": 0,
        "structural_checks_passed": 0, "structural_checks_total": 0,
        "e_trials": 0, "ep_trials": 0, "transfer_ok": 0,
        "violations": 0,
        "norm_E": [], "norm_EP": [],
    }

    # exact orders / primality / ordinary
    nE = count_points(p, a, b, 0)
    res["count_E"] = nE
    r = nE // 2
    res["r"] = r
    res["r_prime"] = is_prime(r)
    res["ordinary"] = (nE != p + 1)  # p>4: supersingular iff #E=p+1
    if count_ep:
        res["count_E_prime"] = count_points(p, ap, bp, cp)

    # generator of E[r] and its phi image (generator of E'[r])
    rng_pt = random.Random(seed ^ 0x5EED)
    R = find_point(p, a, b, 0, rng_pt)
    gE = ec_mul(2, R, p, a, b, 0)
    tries = 0
    while (gE is None or ec_mul(r, gE, p, a, b, 0) is not None) and tries < 100:
        R = find_point(p, a, b, 0, rng_pt)
        gE = ec_mul(2, R, p, a, b, 0)
        tries += 1
    gEp = phi2(gE, p, a, b)
    res["Er_order_r"] = (gE is not None and ec_mul(r, gE, p, a, b, 0) is None)
    res["Epr_order_r"] = (gEp is not None and ec_mul(r, gEp, p, ap, bp, cp) is None)

    # homomorphism: 10 scalars x 3 random points of E[r]
    rng_h = random.Random((seed * 1000003 + 0x0BADF00D) % (2**63))
    hpass = htotal = 0
    for _ in range(N_HOM_SCALARS):
        n = rng_h.randrange(1, r)
        for _ in range(N_HOM_POINTS):
            k = rng_h.randrange(1, r)
            P = ec_mul(k, gE, p, a, b, 0)  # random point of E[r]
            htotal += 1
            if ec_mul(n, phi2(P, p, a, b), p, ap, bp, cp) == phi2(ec_mul(n, P, p, a, b, 0), p, a, b):
                hpass += 1
    res["hom_checks_passed"] = hpass
    res["hom_checks_total"] = htotal

    # structural / kernel checks (each assertion counted separately)
    spass = stotal = 0
    stotal += 2
    spass += int(phi2(None, p, a, b) is None)
    spass += int(phi2((0, 0), p, a, b) is None)
    rng_s = random.Random(seed + 0x51C7)
    for _ in range(N_STRUCT_POINTS):
        k = rng_s.randrange(1, r)
        P = ec_mul(k, gE, p, a, b, 0)
        Q = phi2(P, p, a, b)
        stotal += 3
        spass += int(Q is not None)
        spass += int(Q is not None and ec_on(Q, p, ap, bp, cp))
        spass += int(Q is not None and ec_mul(r, Q, p, ap, bp, cp) is None)
    for _ in range(N_STRUCT_POINTS):
        P = find_point(p, a, b, 0, rng_s)
        Q = phi2(P, p, a, b)
        stotal += 2
        spass += int(Q is not None)
        spass += int(Q is not None and ec_on(Q, p, ap, bp, cp))
    for _ in range(N_STRUCT_POINTS):
        k = rng_s.randrange(1, r)
        P = ec_mul(k, gE, p, a, b, 0)
        stotal += 1
        spass += int(phi2(P, p, a, b) is not None)
    for _ in range(N_STRUCT_POINTS):
        P = find_point(p, a, b, 0, rng_s)
        stotal += 1
        Q = phi2(P, p, a, b)
        spass += int(Q is not None or P is None or P == (0, 0))
    res["structural_checks_passed"] = spass
    res["structural_checks_total"] = stotal

    # rho step parameters (same for every curve/trial)
    alpha = [(j + 1) % r for j in range(16)]
    beta = [((j * 7 + 3) % r) or r for j in range(16)]
    rng = random.Random(seed ^ 0x52AF)

    # E[r] independent cost trials
    norm_E = []
    e_ok = 0
    for _ in range(n_e):
        n = rng.randrange(1, r)
        q = ec_mul(n, gE, p, a, b, 0)
        u, v = random_start(rng, gE, q, r, p, a, b, 0)
        got = None
        for _ in range(200):
            got = rho_solve_one(p, a, b, 0, gE, q, r, u, v, alpha, beta)
            if got is not None:
                break
            u, v = random_start(rng, gE, q, r, p, a, b, 0)
        if got is None:
            res["violations"] += 1
            continue
        nrec, tcoll = got
        if nrec != n or ec_mul(nrec, gE, p, a, b, 0) != q:
            res["violations"] += 1
        else:
            e_ok += 1
        norm_E.append(tcoll / math.sqrt(math.pi * r / 2))
    res["e_trials"] = e_ok

    # E'[r] independent cost trials
    norm_EP = []
    ep_ok = 0
    for _ in range(n_ep):
        n = rng.randrange(1, r)
        q = ec_mul(n, gEp, p, ap, bp, cp)
        u, v = random_start(rng, gEp, q, r, p, ap, bp, cp)
        got = None
        for _ in range(200):
            got = rho_solve_one(p, ap, bp, cp, gEp, q, r, u, v, alpha, beta)
            if got is not None:
                break
            u, v = random_start(rng, gEp, q, r, p, ap, bp, cp)
        if got is None:
            res["violations"] += 1
            continue
        nrec, tcoll = got
        if nrec != n or ec_mul(nrec, gEp, p, ap, bp, cp) != q:
            res["violations"] += 1
        else:
            ep_ok += 1
        norm_EP.append(tcoll / math.sqrt(math.pi * r / 2))
    res["ep_trials"] = ep_ok

    # transferred instances: same (n,u,v) sequence as the E cost trials, but
    # the instance on E' is (phi(gE), phi(q)) with the same start coordinates.
    rng2 = random.Random(seed ^ 0x52AF)
    xok = 0
    for _ in range(n_xfer):
        n = rng2.randrange(1, r)
        q = ec_mul(n, gE, p, a, b, 0)
        u, v = random_start(rng2, gE, q, r, p, a, b, 0)
        qp = phi2(q, p, a, b)
        got = None
        uu, vv = u, v
        for _ in range(200):
            got = rho_solve_one(p, ap, bp, cp, gEp, qp, r, uu, vv, alpha, beta)
            if got is not None:
                break
            uu, vv = random_start(rng2, gEp, qp, r, p, ap, bp, cp)
        if got is None:
            res["violations"] += 1
            continue
        nrec, tcoll = got
        if nrec == n and ec_mul(nrec, gEp, p, ap, bp, cp) == qp:
            xok += 1
        else:
            res["violations"] += 1
    res["transfer_ok"] = xok

    res["norm_E"] = norm_E
    res["norm_EP"] = norm_EP
    res["curve_seconds"] = time.time() - t0
    return res


def main():
    quick = os.environ.get("QUICK") == "1"
    ncurves = 2 if quick else len(CURVES)
    n_e = 5 if quick else N_E_TRIALS
    n_ep = 5 if quick else N_EP_TRIALS
    n_xfer = 5 if quick else N_TRANSFER
    count_ep = not quick

    curve_results = []
    all_norm_E = []
    all_norm_EP = []
    total_violations = 0
    total_hom_pass = total_hom_total = 0
    total_struct_pass = total_struct_total = 0
    total_e = total_ep = total_xfer = 0
    t_start = time.time()

    print("T-9491: 2-isogeny volcano transfer vs Pollard-rho on E[r]")
    print("Corrected exact Vélu map: phi(x,y)=(x+b/x+a, y*(1-b/x^2))")
    print("The task's displayed formula omits the +a shift; see REPORT.md.")
    print()
    header = (f"{'p':>7} {'r':>8} {'#E':>8} {'Ep':>8} {'ord':>5} {'rprime':>7} "
              f"{'E[r]=r':>8} {"E'[r]=r":>9} {'hom':>11} {'struct':>11} "
              f"{'Eok':>4} {'Eok2':>5} {'xfer':>5} {'viol':>5} {'sec':>6}")
    print(header)
    print("-" * len(header))

    for ci, (p, a, b) in enumerate(CURVES[:ncurves]):
        res = run_curve(p, a, b, BASE_SEED + ci, n_e, n_ep, n_xfer, count_ep=count_ep)
        curve_results.append(res)
        all_norm_E.extend(res["norm_E"])
        all_norm_EP.extend(res["norm_EP"])
        total_violations += res["violations"]
        total_hom_pass += res["hom_checks_passed"]
        total_hom_total += res["hom_checks_total"]
        total_struct_pass += res["structural_checks_passed"]
        total_struct_total += res["structural_checks_total"]
        total_e += res["e_trials"]
        total_ep += res["ep_trials"]
        total_xfer += res["transfer_ok"]
        print(f"{p:7d} {res['r']:8d} {res['count_E']:8d} "
              f"{(res['count_E_prime'] if res['count_E_prime'] is not None else -1):8d} "
              f"{str(res['ordinary']):>5} {str(res['r_prime']):>7} "
              f"{str(res['Er_order_r']):>8} {str(res['Epr_order_r']):>9} "
              f"{str(res['hom_checks_passed'])+'/'+str(res['hom_checks_total']):>11} "
              f"{str(res['structural_checks_passed'])+'/'+str(res['structural_checks_total']):>11} "
              f"{res['e_trials']:4d} {res['ep_trials']:5d} {res['transfer_ok']:5d} "
              f"{res['violations']:5d} {res['curve_seconds']:6.2f}")

    tstat, df, pval = welch_ttest(all_norm_E, all_norm_EP)
    mE, seE = mean_se(all_norm_E)
    mP, seP = mean_se(all_norm_EP)
    per_curve = []
    for res in curve_results:
        tt, dd, pp = welch_ttest(res["norm_E"], res["norm_EP"])
        mE_i, seE_i = mean_se(res["norm_E"])
        mP_i, seP_i = mean_se(res["norm_EP"])
        per_curve.append({
            "p": res["p"], "r": res["r"],
            "mean_norm_E": mE_i, "mean_norm_EP": mP_i,
            "se_norm_E": seE_i, "se_norm_EP": seP_i,
            "welch_p": pp,
        })

    expected_transfers = n_xfer * len(curve_results)
    accuracy_ok = (total_xfer == expected_transfers and total_violations == 0)
    cost_ok = pval > 0.05
    if accuracy_ok and cost_ok:
        verdict = "supports"
    elif (not accuracy_ok) or total_violations > 0:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    print()
    print(f"Pooled normalized T_coll:  E mean={mE:.6f} SE={seE:.6f} (n={len(all_norm_E)})")
    print(f"                            E' mean={mP:.6f} SE={seP:.6f} (n={len(all_norm_EP)})")
    print(f"Welch t={tstat:.6f} df={df:.3f} two-sided p={pval:.6g}")
    print(f"Transfer accuracy: {total_xfer}/{expected_transfers} "
          f"({100.0*total_xfer/expected_transfers:.2f}%)")
    print(f"Violations: {total_violations}")
    print(f"Verdict: {verdict}  (accuracy_ok={accuracy_ok}, cost_ok={cost_ok})")
    print(f"Total runtime: {time.time()-t_start:.2f}s")
    print()
    print("Per-curve normalized means, SEs and Welch p:")
    for pc in per_curve:
        print(f"  p={pc['p']:7d} r={pc['r']:8d}  E={pc['mean_norm_E']:.4f}±{pc['se_norm_E']:.4f}  "
              f"E'={pc['mean_norm_EP']:.4f}±{pc['se_norm_EP']:.4f}  p={pc['welch_p']:.4g}")

    out = {
        "ok": True,
        "task": "T-9491",
        "formula": "phi(x,y)=(x+b/x+a, y*(1-b/x^2)) [corrected exact Velu map to stated E']",
        "n_curves": len(curve_results),
        "n_e_trials": n_e * len(curve_results),
        "n_ep_trials": n_ep * len(curve_results),
        "n_transfer_trials": n_xfer * len(curve_results),
        "hom_checks_passed": total_hom_pass,
        "hom_checks_total": total_hom_total,
        "structural_checks_passed": total_struct_pass,
        "structural_checks_total": total_struct_total,
        "solves_e": total_e,
        "solves_e_prime": total_ep,
        "solves_verified": total_e + total_ep + total_xfer,
        "violations": total_violations,
        "transfer_ok": total_xfer,
        "transfer_expected": expected_transfers,
        "transfer_accuracy": (total_xfer / expected_transfers) if expected_transfers else 0.0,
        "mean_normalized_E": mE,
        "mean_normalized_E_prime": mP,
        "se_normalized_E": seE,
        "se_normalized_E_prime": seP,
        "welch_t": tstat,
        "welch_df": df,
        "welch_p": pval,
        "verdict": verdict,
        "accuracy_ok": accuracy_ok,
        "cost_ok": cost_ok,
        "runtime_s": time.time() - t_start,
        "curves": [
            {
                "p": r["p"], "a": r["a"], "b": r["b"], "r": r["r"],
                "count_E": r["count_E"], "count_E_prime": r["count_E_prime"],
                "ordinary": r["ordinary"], "r_prime": r["r_prime"],
                "Er_order_r": r["Er_order_r"], "Epr_order_r": r["Epr_order_r"],
                "hom_checks_passed": r["hom_checks_passed"],
                "hom_checks_total": r["hom_checks_total"],
                "structural_checks_passed": r["structural_checks_passed"],
                "structural_checks_total": r["structural_checks_total"],
                "e_trials": r["e_trials"], "ep_trials": r["ep_trials"],
                "transfer_ok": r["transfer_ok"], "violations": r["violations"],
                "mean_norm_E": (sum(r["norm_E"]) / len(r["norm_E"]) if r["norm_E"] else None),
                "mean_norm_EP": (sum(r["norm_EP"]) / len(r["norm_EP"]) if r["norm_EP"] else None),
            }
            for r in curve_results
        ],
        "per_curve_welch_p": [pc["welch_p"] for pc in per_curve],
        "per_curve": per_curve,
    }
    print()
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()