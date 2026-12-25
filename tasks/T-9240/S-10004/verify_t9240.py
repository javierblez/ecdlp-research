#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9240:
Schoof division-polynomial Frobenius trace mod ell in {2,3,5,7,11,13} on
E: y^2 = x^3 + 7 over F_p, p = 16777259, compared with independent BSGS
point counting.

The script implements polynomial arithmetic over F_p, generates division
polynomials psi_3, psi_5, psi_7, psi_11, psi_13 (psi_2 = 2y is handled by
the exact rational-2-torsion root-parity rule), computes t mod ell in
F_p[x]/(psi_ell(x)) with the full Frobenius point relation
pi^2(P) + [p mod ell]P = [t mod ell]pi(P), CRT-reconstructs t in
(-15015,15015), verifies [p+1-t]P = O on 10 seeded random points, and
independently determines |E(F_p)| by BSGS point-order computation plus the
Hasse interval (no use of the Schoof trace in the BSGS determination).
A small-prime sanity curve with nonzero trace is also checked.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9240
P_MOD = 16777259
A_CURVE = 0
B_CURVE = 7
ELLS = (2, 3, 5, 7, 11, 13)
ODD_ELLS = (3, 5, 7, 11, 13)
N_RANDOM_POINTS = 10

MOD = P_MOD


def is_prime_trial(n):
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
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


# ---------- polynomial arithmetic over F_MOD ----------
def trim(a):
    while a and a[-1] % MOD == 0:
        a.pop()
    return a


def poly_add(a, b):
    n = max(len(a), len(b))
    r = [0] * n
    for i in range(n):
        r[i] = ((a[i] if i < len(a) else 0) +
                (b[i] if i < len(b) else 0)) % MOD
    return trim(r)


def poly_sub(a, b):
    n = max(len(a), len(b))
    r = [0] * n
    for i in range(n):
        r[i] = ((a[i] if i < len(a) else 0) -
                (b[i] if i < len(b) else 0)) % MOD
    return trim(r)


def poly_scale(a, c):
    c %= MOD
    return trim([(x * c) % MOD for x in a])


def poly_mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    r[i + j] = (r[i + j] + ai * bj) % MOD
    return trim(r)


def poly_divmod(a, b):
    a = a[:]
    db = len(b) - 1
    invlead = pow(b[-1], -1, MOD)
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b) and a:
        d = len(a) - len(b)
        coef = a[-1] * invlead % MOD
        q[d] = coef
        if coef:
            for i in range(len(b)):
                a[d + i] = (a[d + i] - coef * b[i]) % MOD
        trim(a)
    return trim(q), trim(a)


def poly_mod(a, m):
    return poly_divmod(a, m)[1]


def poly_inv_mod(a, m):
    r0 = m[:]
    r1 = poly_mod(a, m)
    t0 = []
    t1 = [1]
    while r1:
        q, r = poly_divmod(r0, r1)
        r0, r1 = r1, r
        t0, t1 = t1, poly_sub(t0, poly_mul(q, t1))
    if len(r0) != 1:
        raise ValueError("not invertible; gcd degree %d" % (len(r0) - 1))
    inv = pow(r0[0], -1, MOD)
    return poly_mod(poly_scale(t0, inv), m)


def poly_gcd(a, b):
    while b:
        r = poly_mod(a, b)
        a, b = b, r
    if not a:
        return []
    return poly_scale(a, pow(a[-1], -1, MOD))


def poly_pow_mod(base, exp, m):
    res = [1]
    b = poly_mod(base, m)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, b), m)
        b = poly_mod(poly_mul(b, b), m)
        exp >>= 1
    return res


# ---------- division polynomials over F_MOD ----------
def make_division_polys(p, a, b):
    global MOD
    MOD = p
    a %= p
    b %= p
    f = [b, a, 0, 1]
    f2 = poly_mul(f, f)

    psi3 = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]
    trim(psi3)

    F4 = [(-8 * b * b - a ** 3) % p, (-4 * a * b) % p,
          (-5 * a * a) % p, (20 * b) % p, (5 * a) % p, 0, 1]
    trim(F4)

    psi5 = poly_sub(poly_scale(poly_mul(f2, F4), 32),
                    poly_mul(poly_mul(psi3, psi3), psi3))
    F6 = poly_scale(poly_mul(psi3, poly_sub(
        psi5, poly_scale(poly_mul(F4, F4), 4))), 2)
    psi7 = poly_sub(poly_mul(psi5, poly_mul(poly_mul(psi3, psi3), psi3)),
                    poly_scale(poly_mul(f2, poly_mul(poly_mul(F4, F4), F4)),
                               128))
    F8 = poly_scale(poly_mul(F4, poly_sub(
        poly_mul(F6, poly_mul(psi3, psi3)),
        poly_scale(poly_mul(psi5, psi5), 2))), 2)
    F6_3 = poly_mul(poly_mul(F6, F6), F6)
    psi11 = poly_sub(poly_mul(psi7, poly_mul(poly_mul(psi5, psi5), psi5)),
                     poly_scale(poly_mul(f2, poly_mul(F4, F6_3)), 4))
    psi13 = poly_sub(poly_mul(poly_mul(f2, F8), F6_3),
                     poly_mul(psi5, poly_mul(poly_mul(psi7, psi7), psi7)))
    return {3: psi3, 5: psi5, 7: psi7, 11: psi11, 13: psi13}


def t_mod2(p, a, b):
    """Exact t mod 2 from rational 2-torsion: psi_2 = 2y, y=0 iff f(x)=0.
    If f has an F_p root, #E is even so t is even (0); else #E is odd
    so t is odd (1).  Root existence via gcd(f, x^p - x)."""
    global MOD
    MOD = p
    f = [b % p, a % p, 0, 1]
    xp = poly_pow_mod([0, 1], p, f)
    g = poly_gcd(f, poly_sub(xp, [0, 1]))
    return 0 if len(g) > 1 else 1


# ---------- Schoof trace mod an odd prime ell ----------
def schoof_mod_ell(p, a, b, ell, psi):
    """Compute candidate residues tau in [0,ell) satisfying
    pi^2(P) + [p mod ell]P = [tau] pi(P) in E[ell], represented by
    (X(x), y*Y(x)) in (F_p[x]/(psi))[y]/(y^2 - f)."""
    global MOD
    MOD = p
    psi = poly_scale(psi, pow(psi[-1], -1, p))
    x = [0, 1]
    f = [b % p, a % p, 0, 1]

    def mul(u, v):
        return poly_mod(poly_mul(u, v), psi)

    def inv(u):
        return poly_inv_mod(u, psi)

    def scalar(c):
        return [c % p]

    def point_add(Pt, Q):
        if Pt is None:
            return Q
        if Q is None:
            return Pt
        X1, Y1 = Pt
        X2, Y2 = Q
        if X1 == X2:
            if poly_add(Y1, Y2) == []:
                return None
            num = poly_add(mul(scalar(3), mul(X1, X1)), scalar(a))
            den = mul(mul(scalar(2), f), Y1)
            my = mul(num, inv(den))
            X3 = poly_sub(mul(f, mul(my, my)), mul(scalar(2), X1))
            Y3 = poly_sub(mul(my, poly_sub(X1, X3)), Y1)
            return (X3, Y3)
        dx = poly_sub(X2, X1)
        dy = poly_sub(Y2, Y1)
        my = mul(dy, inv(dx))
        X3 = poly_sub(poly_sub(mul(f, mul(my, my)), X1), X2)
        Y3 = poly_sub(mul(my, poly_sub(X1, X3)), Y1)
        return (X3, Y3)

    def point_mul(m, Pt):
        if m == 0 or Pt is None:
            return None
        R = None
        Q = Pt
        while m > 0:
            if m & 1:
                R = point_add(R, Q)
            Q = point_add(Q, Q)
            m >>= 1
        return R

    Pbase = (x, [1])
    xp = poly_pow_mod(x, p, psi)
    fpow1 = poly_pow_mod(f, (p - 1) // 2, psi)
    pi1 = (xp, fpow1)
    xpp = poly_pow_mod(xp, p, psi)
    fpow2 = poly_pow_mod(f, (p * p - 1) // 2, psi)
    pi2 = (xpp, fpow2)

    pmod = p % ell
    Bp = point_mul(pmod, Pbase)
    left = point_add(pi2, Bp)
    found = []
    for tau in range(ell):
        R = point_mul(tau, pi1)
        if (left is None and R is None):
            found.append(tau)
        elif (left is not None and R is not None and
              left[0] == R[0] and left[1] == R[1]):
            found.append(tau)
    return found


def crt_signed(residues, moduli):
    M = 1
    for m in moduli:
        M *= m
    x = 0
    for r, m in zip(residues, moduli):
        Mi = M // m
        inv = pow(Mi, -1, m)
        x = (x + r * Mi * inv) % M
    if x > M // 2:
        x -= M
    return x, M


# ---------- elliptic curve arithmetic over F_p (independent BSGS) ----------
def ec_add(P, Q, p, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a, b):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a, b)
        Q = ec_add(Q, Q, p, a, b)
        k >>= 1
    return R


def random_point(rng, p, a, b):
    while True:
        x = rng.randrange(0, p)
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            y = 0
        else:
            if legendre(rhs, p) != 1:
                continue
            if p % 4 != 3:
                raise RuntimeError("sqrt only implemented for p = 3 mod 4")
            y = pow(rhs, (p + 1) // 4, p)
        if (y * y - (pow(x, 3, p) + a * x + b)) % p == 0:
            return (x, y)


def reduce_point_order(G, cand, p, a, b):
    n = cand
    primes = []
    m = cand
    d = 2
    while d * d <= m:
        if m % d == 0:
            primes.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        primes.append(m)
    for ell in primes:
        while n % ell == 0 and ec_mul(n // ell, G, p, a, b) is None:
            n //= ell
    return n


def bsgs_point_order(G, p, a, b, max_n):
    """Find exact order of G (<= max_n) by baby-step giant-step:
    collision k*m*G = j*G gives multiple (k*m-j) of ord(G), then reduce."""
    m = math.isqrt(max_n) + 1
    table = {}
    Q = None
    for j in range(m):
        if Q not in table:
            table[Q] = j
        Q = ec_add(Q, G, p, a, b)
    step = Q  # [m]G
    q = step
    max_k = max_n // m + 3
    for k in range(1, max_k + 1):
        if q in table:
            j = table[q]
            cand = k * m - j
            if cand > 0 and ec_mul(cand, G, p, a, b) is None:
                return reduce_point_order(G, cand, p, a, b)
        q = ec_add(q, step, p, a, b)
    return None


def main():
    t0 = time.perf_counter()
    p = P_MOD
    a = A_CURVE
    b = B_CURVE
    violations = 0
    prime_ok = is_prime_trial(p)
    if not prime_ok:
        violations += 1

    # Generate division polynomials and check degrees/leading coefficients.
    polys = make_division_polys(p, a, b)
    psi_degrees = {}
    psi_leading_ok = True
    for ell in ODD_ELLS:
        poly = polys[ell]
        deg = len(poly) - 1
        exp_deg = (ell * ell - 1) // 2
        psi_degrees[ell] = deg
        if deg != exp_deg or poly[-1] % p != ell % p:
            psi_leading_ok = False
            violations += 1
    psi_degrees_str = ",".join(f"{ell}:{psi_degrees[ell]}" for ell in ODD_ELLS)

    # t mod ell for all requested primes.
    residues = []
    t_mods = {}
    unique_residues_ok = True
    t2 = t_mod2(p, a, b)
    t_mods[2] = t2
    residues.append(t2)
    for ell in ODD_ELLS:
        found = schoof_mod_ell(p, a, b, ell, polys[ell])
        if len(found) != 1:
            unique_residues_ok = False
            violations += 1
            t_mods[ell] = found[0] if found else -1
        else:
            t_mods[ell] = found[0]
        residues.append(t_mods[ell])

    crt_t, crt_modulus = crt_signed(residues, ELLS)
    in_window_ok = (-crt_modulus // 2 < crt_t < crt_modulus // 2)
    hasse_bound = math.isqrt(4 * p)
    hasse_ok = (abs(crt_t) <= hasse_bound)
    if not (in_window_ok and hasse_ok):
        violations += 1
    n_schoof = p + 1 - crt_t

    # Verify [n_schoof]P = O on 10 deterministic random points.
    rng = random.Random(SEED)
    ten_points = []
    ten_ok = 0
    for _ in range(N_RANDOM_POINTS):
        Pt = random_point(rng, p, a, b)
        ten_points.append(Pt)
        if ec_mul(n_schoof, Pt, p, a, b) is None:
            ten_ok += 1
        else:
            violations += 1

    # Independent BSGS point counting using only Hasse interval and point
    # orders (does NOT use crt_t / n_schoof).
    n_min = p + 1 - hasse_bound
    n_max = p + 1 + hasse_bound
    interval_width = n_max - n_min
    lcm_order = 1
    bsgs_points_used = 0
    bsgs_orders = []
    while lcm_order <= interval_width and bsgs_points_used < 8:
        G = random_point(rng, p, a, b)
        ord_g = bsgs_point_order(G, p, a, b, n_max)
        bsgs_points_used += 1
        if ord_g is None:
            violations += 1
            continue
        bsgs_orders.append(ord_g)
        lcm_order = math.lcm(lcm_order, ord_g)
    low_mult = (n_min + lcm_order - 1) // lcm_order
    high_mult = n_max // lcm_order
    if high_mult == low_mult:
        bsgs_order = low_mult * lcm_order
    else:
        bsgs_order = -1
        violations += 1
    bsgs_trace = p + 1 - bsgs_order if bsgs_order > 0 else -999999
    trace_match_ok = (bsgs_order == n_schoof and bsgs_trace == crt_t)
    if not trace_match_ok:
        violations += 1

    # Also verify the BSGS group order annihilates the 10 random points.
    ten_bsgs_ok = 0
    for Pt in ten_points:
        if bsgs_order > 0 and ec_mul(bsgs_order, Pt, p, a, b) is None:
            ten_bsgs_ok += 1
        else:
            violations += 1

    # Small-prime sanity curve with nonzero trace to test the Schoof code.
    p_s, a_s, b_s = 101, 1, 3
    ells_s = (2, 3, 5, 7)
    polys_s = make_division_polys(p_s, a_s, b_s)
    res_s = [t_mod2(p_s, a_s, b_s)]
    for ell in (3, 5, 7):
        found_s = schoof_mod_ell(p_s, a_s, b_s, ell, polys_s[ell])
        res_s.append(found_s[0] if len(found_s) == 1 else -1)
    crt_s, mod_s = crt_signed(res_s, ells_s)
    # Exact order of small curve by direct Legendre summation.
    sum_chi = 0
    for xx in range(p_s):
        rhs_s = (pow(xx, 3, p_s) + a_s * xx + b_s) % p_s
        sum_chi += legendre(rhs_s, p_s)
    n_small = p_s + 1 + sum_chi
    trace_small_exact = p_s + 1 - n_small
    sanity_small_ok = (crt_s == trace_small_exact)
    if not sanity_small_ok:
        violations += 1

    all_ok = (
        violations == 0
        and prime_ok
        and psi_leading_ok
        and unique_residues_ok
        and in_window_ok
        and hasse_ok
        and ten_ok == N_RANDOM_POINTS
        and ten_bsgs_ok == N_RANDOM_POINTS
        and bsgs_points_used >= 1
        and lcm_order > 0
        and bsgs_order > 0
        and trace_match_ok
        and sanity_small_ok
    )
    out = {
        "task_id": "T-9240",
        "seed": SEED,
        "p": p,
        "a": a,
        "b": b,
        "prime_ok": prime_ok,
        "psi2_method": "root_parity_of_cubic_f",
        "psi_degrees": psi_degrees_str,
        "psi_leading_ok": psi_leading_ok,
        "t_mod2": t_mods[2],
        "t_mod3": t_mods[3],
        "t_mod5": t_mods[5],
        "t_mod7": t_mods[7],
        "t_mod11": t_mods[11],
        "t_mod13": t_mods[13],
        "unique_residues_ok": unique_residues_ok,
        "crt_modulus": crt_modulus,
        "crt_signed_t": crt_t,
        "hasse_bound": hasse_bound,
        "hasse_ok": hasse_ok,
        "n_schoof": n_schoof,
        "ten_point_n_annihilated_ok": ten_ok,
        "bsgs_points_used": bsgs_points_used,
        "bsgs_point_orders": ",".join(str(v) for v in bsgs_orders),
        "bsgs_lcm_order": lcm_order,
        "bsgs_group_order": bsgs_order,
        "bsgs_trace": bsgs_trace,
        "trace_match_ok": trace_match_ok,
        "ten_point_bsgs_annihilated_ok": ten_bsgs_ok,
        "sanity_small_prime": p_s,
        "sanity_small_residues": ",".join(str(v) for v in res_s),
        "sanity_small_exact_trace": trace_small_exact,
        "sanity_small_crt_trace": crt_s,
        "sanity_small_curve_ok": sanity_small_ok,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9240 in {elapsed:.3f}s; p={p}, residues="
        f"{residues}, crt_t={crt_t}, N_schoof={n_schoof}, "
        f"ten_point_ok={ten_ok}/{N_RANDOM_POINTS}, "
        f"bsgs_points={bsgs_points_used} orders={bsgs_orders} "
        f"bsgs_N={bsgs_order}, bsgs_t={bsgs_trace}, "
        f"sanity_small={sanity_small_ok} (t={trace_small_exact} vs {crt_s}), "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
