#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8738:
Optimal Ate pairing on a small concrete BN curve with full
F_{p^2} subset F_{p^6} subset F_{p^12} tower arithmetic.

BN parameter u = 169:
  p(u) = 36u^4 + 36u^3 + 24u^2 + 6u + 1 = 29540757559
  r(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1 = 29540586193
  s = 6u + 2 = 1016  (positive, |s| = 1016)
  E/Fp: y^2 = x^3 + 6, G1 = (1, 3628307784) of order r
  Fp2 = Fp[i]/(i^2+1), i^2 = -1
  xi = 1 + 6i (non-square and non-cube in Fp2)
  Fp6 = Fp2[v]/(v^3 - xi), Fp12 = Fp6[w]/(w^2 - v), w^6 = xi
  Sextic twist E'/Fp2: y^2 = x^3 + 6*xi with G2 of order r mapped to
  E(Fp12) by psi(x',y') = (x' * v^2 / xi, y' * (v / xi) * w).

Miller loop uses Vercauteren's Optimal Ate loop with m = s = 1016 and
Frobenius corrections Q1 = pi_p(Q), Q2 = -pi_p^2(Q), followed by final
exponentiation (p^12 - 1)/r:
  e_opt(Q,P) = ( f_{s,Q}(P) * l_{[s]Q,Q1}(P) * l_{[s]Q+Q1,Q2}(P) )^((p^12-1)/r).

Verifies:
  - p,r probable prime, G1 on curve and unreduced [r]G1=O, [r-1]G1=-G1,
    G2 twist point on curve of order r, twist map lands on E(Fp12);
  - e_opt(Q,P)^r = 1 and e_opt(Q,P) != 1;
  - exact bilinearity e_opt([a]Q,[b]P) = e_opt(Q,P)^(a*b mod r) on 25
    deterministic random pairs (a,b);
  - exact Miller-loop doubling count vs floor(log2 r).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time

U = 169
P = 36 * U**4 + 36 * U**3 + 24 * U**2 + 6 * U + 1
R = 36 * U**4 + 36 * U**3 + 18 * U**2 + 6 * U + 1
S = 6 * U + 2
B = 6
G1 = (1, 3628307784)
H2 = 2 * P - R
XI = (1, 6)
TRIALS = 25
SEED = 8738

# Fp2 = Fp[i]/(i^2+1)
F2Z = (0, 0)
F2O = (1, 0)


def f2_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def f2_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def f2_neg(a):
    return ((-a[0]) % P, (-a[1]) % P)


def f2_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    return ((a0 * b0 - a1 * b1) % P, (a0 * b1 + a1 * b0) % P)


def f2_sq(a):
    a0, a1 = a
    return ((a0 * a0 - a1 * a1) % P, (2 * a0 * a1) % P)


def f2_inv(a):
    a0, a1 = a
    d = pow((a0 * a0 + a1 * a1) % P, -1, P)
    return (a0 * d % P, (-a1) * d % P)


def f2_pow(a, e):
    r = F2O
    base = a
    n = e
    while n:
        if n & 1:
            r = f2_mul(r, base)
        base = f2_sq(base)
        n >>= 1
    return r


# Fp6 = Fp2[v]/(v^3 - XI)
F6Z = (F2Z, F2Z, F2Z)
F6O = (F2O, F2Z, F2Z)


def f6_add(a, b):
    return (f2_add(a[0], b[0]), f2_add(a[1], b[1]), f2_add(a[2], b[2]))


def f6_sub(a, b):
    return (f2_sub(a[0], b[0]), f2_sub(a[1], b[1]), f2_sub(a[2], b[2]))


def f6_neg(a):
    return (f2_neg(a[0]), f2_neg(a[1]), f2_neg(a[2]))


def f6_mul(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    c0 = f2_add(f2_mul(a0, b0),
                f2_mul(XI, f2_add(f2_mul(a1, b2), f2_mul(a2, b1))))
    c1 = f2_add(f2_add(f2_mul(a0, b1), f2_mul(a1, b0)),
                f2_mul(XI, f2_mul(a2, b2)))
    c2 = f2_add(f2_add(f2_mul(a0, b2), f2_mul(a1, b1)),
                f2_mul(a2, b0))
    return (c0, c1, c2)


def f6_mul_v(a):
    a0, a1, a2 = a
    return (f2_mul(XI, a2), a0, a1)


def f6_inv(a):
    a0, a1, a2 = a
    c0 = f2_sub(f2_sq(a0), f2_mul(XI, f2_mul(a1, a2)))
    c1 = f2_sub(f2_mul(XI, f2_sq(a2)), f2_mul(a0, a1))
    c2 = f2_sub(f2_sq(a1), f2_mul(a0, a2))
    norm = f2_add(f2_mul(a0, c0),
                  f2_mul(XI, f2_add(f2_mul(a1, c2), f2_mul(a2, c1))))
    invn = f2_inv(norm)
    return (f2_mul(c0, invn), f2_mul(c1, invn), f2_mul(c2, invn))


# Fp12 = Fp6[w]/(w^2 - v)
F12_ZERO = (F6Z, F6Z)
F12_ONE = (F6O, F6Z)
F12_B = (((B, 0), F2Z, F2Z), F6Z)


def f12_add(a, b):
    return (f6_add(a[0], b[0]), f6_add(a[1], b[1]))


def f12_sub(a, b):
    return (f6_sub(a[0], b[0]), f6_sub(a[1], b[1]))


def f12_neg(a):
    return (f6_neg(a[0]), f6_neg(a[1]))


def f12_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    c0 = f6_add(f6_mul(a0, b0), f6_mul_v(f6_mul(a1, b1)))
    c1 = f6_add(f6_mul(a0, b1), f6_mul(a1, b0))
    return (c0, c1)


def f12_sq(a):
    return f12_mul(a, a)


def f12_inv(a):
    a0, a1 = a
    den = f6_sub(f6_mul(a0, a0), f6_mul_v(f6_mul(a1, a1)))
    invden = f6_inv(den)
    return (f6_mul(a0, invden), f6_neg(f6_mul(a1, invden)))


def f12_pow(a, e):
    r = F12_ONE
    base = a
    n = e
    while n:
        if n & 1:
            r = f12_mul(r, base)
        base = f12_sq(base)
        n >>= 1
    return r


def f12_fp(x):
    return (((x % P, 0), F2Z, F2Z), F6Z)


def fp_sqrt(n):
    n %= P
    if n == 0:
        return 0
    if pow(n, (P - 1) // 2, P) != 1:
        return None
    return pow(n, (P + 1) // 4, P)


def f2_sqrt(z):
    a, b = z
    if a == 0 and b == 0:
        return F2Z
    norm = (a * a + b * b) % P
    if norm == 0 or pow(norm, (P - 1) // 2, P) != 1:
        return None
    n0 = fp_sqrt(norm)
    inv2 = (P + 1) // 2
    chosen = None
    for n in (n0, (-n0) % P):
        x2 = ((n + a) * inv2) % P
        y2 = ((n - a) * inv2) % P
        x_ok = x2 == 0 or pow(x2, (P - 1) // 2, P) == 1
        y_ok = y2 == 0 or pow(y2, (P - 1) // 2, P) == 1
        if x_ok and y_ok:
            chosen = (n, x2, y2)
            break
    if chosen is None:
        return None
    n, x2, y2 = chosen
    if x2 == 0:
        x = 0
    else:
        x = fp_sqrt(x2)
        if x is None:
            return None
    if x != 0:
        y = b * pow((2 * x) % P, -1, P) % P
    else:
        y = fp_sqrt(y2)
        if y is None:
            return None
    for yy in (y, (-y) % P):
        if f2_sq((x, yy)) == z:
            return (x, yy)
    return None


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


# E(Fp) reference arithmetic for G1 and [b]P
def fp_add(A, Bp):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def fp_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)


def fp_mul_unreduced(k, A):
    if k < 0:
        A = fp_neg(A)
        k = -k
    Rr = None
    Q = A
    n = k
    while n:
        if n & 1:
            Rr = fp_add(Rr, Q)
        Q = fp_add(Q, Q)
        n >>= 1
    return Rr


# Twist E'(Fp2): y^2 = x^3 + B * XI
BT = f2_mul((B, 0), XI)
INV_XI = f2_inv(XI)


def e2_add(A, Bp):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if f2_add(y1, y2) == F2Z:
            return None
        lam = f2_mul(f2_mul((3, 0), f2_sq(x1)),
                     f2_inv(f2_mul((2, 0), y1)))
    else:
        lam = f2_mul(f2_sub(y2, y1), f2_inv(f2_sub(x2, x1)))
    x3 = f2_sub(f2_sub(f2_sq(lam), x1), x2)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3)), y1)
    return (x3, y3)


def e2_neg(A):
    return None if A is None else (A[0], f2_neg(A[1]))


def e2_mul_unreduced(k, A):
    if k < 0:
        A = e2_neg(A)
        k = -k
    Rr = None
    Q = A
    n = k
    while n:
        if n & 1:
            Rr = e2_add(Rr, Q)
        Q = e2_add(Q, Q)
        n >>= 1
    return Rr


def twist_to_fp12(A):
    if A is None:
        return None
    x, y = A
    xc = f2_mul(x, INV_XI)
    yc = f2_mul(y, INV_XI)
    X = ((F2Z, F2Z, xc), F6Z)
    Y = (F6Z, (F2Z, yc, F2Z))
    return (X, Y)


# E(Fp12): y^2 = x^3 + B
def e12_add(A, Bp):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if f12_add(y1, y2) == F12_ZERO:
            return None
        lam = f12_mul(f12_mul(f12_fp(3), f12_sq(x1)),
                      f12_inv(f12_mul(f12_fp(2), y1)))
    else:
        lam = f12_mul(f12_sub(y2, y1), f12_inv(f12_sub(x2, x1)))
    x3 = f12_sub(f12_sub(f12_sq(lam), x1), x2)
    y3 = f12_sub(f12_mul(lam, f12_sub(x1, x3)), y1)
    return (x3, y3)


def e12_neg(A):
    return None if A is None else (A[0], f12_neg(A[1]))


def e12_mul_unreduced(k, A):
    if k < 0:
        A = e12_neg(A)
        k = -k
    Rr = None
    Q = A
    n = k
    while n:
        if n & 1:
            Rr = e12_add(Rr, Q)
        Q = e12_add(Q, Q)
        n >>= 1
    return Rr


def line_eval(T, Rp, Pp):
    xT, yT = T
    xR, yR = Rp
    if xT == xR:
        if f12_add(yT, yR) == F12_ZERO:
            return f12_sub(Pp[0], xT)
        num = f12_mul(f12_fp(3), f12_sq(xT))
        den = f12_mul(f12_fp(2), yT)
    else:
        num = f12_sub(yR, yT)
        den = f12_sub(xR, xT)
    lam = f12_mul(num, f12_inv(den))
    return f12_sub(f12_sub(Pp[1], yT),
                   f12_mul(lam, f12_sub(Pp[0], xT)))


def frob_point(A):
    if A is None:
        return None
    return (f12_pow(A[0], P), f12_pow(A[1], P))


def opt_ate_loop(Qp, Pp, m):
    """Optimal Ate Miller loop with line-only evaluations (no verticals)."""
    T = Qp
    f = F12_ONE
    bits = bin(m)[3:]
    doublings = 0
    additions = 0
    for bit in bits:
        l = line_eval(T, T, Pp)
        f = f12_mul(f12_mul(f, f), l)
        T = e12_add(T, T)
        doublings += 1
        if bit == "1":
            l = line_eval(T, Qp, Pp)
            f = f12_mul(f, l)
            T = e12_add(T, Qp)
            additions += 1
    Q1 = frob_point(Qp)
    Q2 = e12_neg(frob_point(frob_point(Qp)))
    l1 = line_eval(T, Q1, Pp)
    f = f12_mul(f, l1)
    T1 = e12_add(T, Q1)
    l2 = line_eval(T1, Q2, Pp)
    f = f12_mul(f, l2)
    return f, doublings, additions


EXP = (P**12 - 1) // R


def optimal_ate(Qp, Pp):
    f, doublings, additions = opt_ate_loop(Qp, Pp, S)
    return f12_pow(f, EXP), doublings, additions


def main():
    t0 = time.perf_counter()
    violations = 0
    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    s_calc = abs(6 * U + 2)
    params_ok = (
        P == 36 * U**4 + 36 * U**3 + 24 * U**2 + 6 * U + 1
        and R == 36 * U**4 + 36 * U**3 + 18 * U**2 + 6 * U + 1
        and s_calc == S
        and P % 4 == 3
        and H2 == 2 * P - R
    )
    if not (p_prime and r_prime and params_ok):
        violations += 1

    # G1 order certificate
    g1_on = (G1[1] * G1[1] - (G1[0] ** 3 + B)) % P == 0
    g1_r = fp_mul_unreduced(R, G1)
    g1_rm1 = fp_mul_unreduced(R - 1, G1)
    g1_order_ok = g1_r is None and g1_rm1 == fp_neg(G1)
    if not (g1_on and g1_order_ok):
        violations += 1

    # Hasse-interval uniqueness: r is the unique multiple of r in the
    # Hasse interval around p+1 for this 35-bit prime p.
    sqrt_p = math.isqrt(P)
    hasse_lo = P + 1 - 2 * (sqrt_p + 1)
    hasse_hi = P + 1 + 2 * (sqrt_p + 1)
    hasse_unique_ok = hasse_lo <= R <= hasse_hi and 2 * R > hasse_hi

    # Field/tower sanity
    rng = random.Random(SEED)
    def rf2():
        return (rng.randrange(P), rng.randrange(P))
    def rf6():
        return (rf2(), rf2(), rf2())
    z12 = (rf6(), rf6())
    tower_inv_ok = f12_mul(z12, f12_inv(z12)) == F12_ONE
    xi_ns = f2_pow(XI, (P * P - 1) // 2) != F2O
    xi_nc = f2_pow(XI, (P * P - 1) // 3) != F2O
    if not (tower_inv_ok and xi_ns and xi_nc):
        violations += 1

    # Find deterministic G2 point of order r on twist E'(Fp2).
    G2 = None
    g2_attempts = 0
    g2_rng = random.Random(SEED * 100 + 1)
    while g2_attempts < 1000 and G2 is None:
        g2_attempts += 1
        x = (g2_rng.randrange(P), g2_rng.randrange(P))
        rhs = f2_add(f2_mul(f2_sq(x), x), BT)
        y = f2_sqrt(rhs)
        if y is None:
            continue
        Ptw = (x, y)
        Qtw = e2_mul_unreduced(H2, Ptw)
        if Qtw is None:
            continue
        if e2_mul_unreduced(R, Qtw) is not None:
            continue
        if e2_mul_unreduced(R - 1, Qtw) != e2_neg(Qtw):
            continue
        G2 = Qtw
    g2_found = G2 is not None
    if not g2_found:
        violations += 1
        print("Failed to find G2", file=sys.stderr)
        sys.exit(1)

    Qt = twist_to_fp12(G2)
    Pt = (f12_fp(G1[0]), f12_fp(G1[1]))
    twist_on_curve = (
        f12_mul(Qt[1], Qt[1])
        == f12_add(f12_mul(f12_sq(Qt[0]), Qt[0]), F12_B)
    )
    embed_on_curve = (
        f12_mul(Pt[1], Pt[1])
        == f12_add(f12_mul(f12_sq(Pt[0]), Pt[0]), F12_B)
    )
    qt_r = e12_mul_unreduced(R, Qt)
    qt_rm1 = e12_mul_unreduced(R - 1, Qt)
    qt_order_ok = qt_r is None and qt_rm1 == e12_neg(Qt)
    if not (twist_on_curve and embed_on_curve and qt_order_ok):
        violations += 1

    # Evaluate e_opt(Q,P)
    e0, miller_doublings, miller_additions = optimal_ate(Qt, Pt)
    e_nondeg = e0 != F12_ONE
    e_order_ok = f12_pow(e0, R) == F12_ONE
    if not (e_nondeg and e_order_ok):
        violations += 1

    # Exact bilinearity on 25 deterministic random pairs (a,b)
    bil_ok = 0
    bil_pow_ok = 0
    for _ in range(TRIALS):
        a = rng.randrange(1, R)
        b = rng.randrange(1, R)
        Qa_tw = e2_mul_unreduced(a, G2)
        Qa = twist_to_fp12(Qa_tw)
        Pb = fp_mul_unreduced(b, G1)
        Pb_f12 = None if Pb is None else (f12_fp(Pb[0]), f12_fp(Pb[1]))
        eab, _, _ = optimal_ate(Qa, Pb_f12)
        if f12_pow(eab, R) == F12_ONE:
            bil_pow_ok += 1
        if eab == f12_pow(e0, (a * b) % R):
            bil_ok += 1
        else:
            violations += 1

    log2_r = math.log2(R)
    full_tate_doublings = R.bit_length() - 1
    floor_log2_s = S.bit_length() - 1
    doubling_reduction = full_tate_doublings / miller_doublings
    loop_ratio = floor_log2_s / log2_r

    out = {
        "task": "T-8738",
        "u": U,
        "p": P,
        "r": R,
        "s": S,
        "b": B,
        "xi_a": XI[0],
        "xi_b": XI[1],
        "g1_x": G1[0],
        "g1_y": G1[1],
        "g2_found_attempt": g2_attempts,
        "p_probable_prime_ok": p_prime,
        "r_probable_prime_ok": r_prime,
        "params_ok": params_ok,
        "g1_on_curve_ok": g1_on,
        "unreduced_rG1_is_O_ok": g1_r is None,
        "unreduced_rm1G1_is_negG1_ok": g1_rm1 == fp_neg(G1),
        "hasse_unique_multiple_ok": hasse_unique_ok,
        "tower_inverse_ok": tower_inv_ok,
        "xi_non_square_ok": xi_ns,
        "xi_non_cube_ok": xi_nc,
        "g2_found_ok": g2_found,
        "twist_map_on_E_ok": twist_on_curve,
        "embed_on_E_ok": embed_on_curve,
        "unreduced_rQt_is_O_ok": qt_r is None,
        "unreduced_rm1Qt_is_negQt_ok": qt_rm1 == e12_neg(Qt),
        "pairing_non_degenerate_ok": e_nondeg,
        "pairing_power_r_is_one_ok": e_order_ok,
        "bilinear_trials": TRIALS,
        "bilinear_exact_ok": bil_ok,
        "bilinear_result_order_r_ok": bil_pow_ok,
        "miller_loop_s": S,
        "miller_doublings": miller_doublings,
        "miller_additions": miller_additions,
        "floor_log2_s": floor_log2_s,
        "log2_r": round(log2_r, 6),
        "full_tate_doublings": full_tate_doublings,
        "miller_doubling_reduction_factor": round(doubling_reduction, 6),
        "floor_log2_s_over_log2_r": round(loop_ratio, 6),
        "approx_quarter_log2_r_ok": abs(loop_ratio - 0.25) <= 0.03,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and bil_ok == TRIALS
            and bil_pow_ok == TRIALS
            and e_nondeg and e_order_ok
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8738 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
