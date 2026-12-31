#!/usr/bin/env python3
"""T-10514: Rational 3-isogeny Velu transfer isomorphism and x-coordinate
decorrelation on the deterministic prime-order curves E/F_p with a = 1.

For each prime p in {1009, 1511, 2003, 2503, 3001, 4001} we search the minimal
integer b >= 1 with 4 + 27 b^2 != 0 mod p, |E(F_p)| = r prime, r != p, and
psi_3(x) = 3 x^4 + 6 x^2 + 12 b x - 1 having at least one root x_0 in F_p
(then the minimal root x_0 is used and x_0^3 + x_0 + b must be a non-square
mod p, so that no 3-torsion point is F_p-rational).  For every curve that
yields such (b, r, x_0) we build the rational 3-isogeny phi: E -> E' via
Vele's formulas, verify the isomorphism properties phi(nP) = [n] phi(P) for
all 1 <= n <= r - 1, zero x-coordinate collisions with x_0, images on E',
|E'(F_p)| = r, and compute the half-group x-coordinate sequences X_n = x(nP)
and Y_n = x'(n phi(P)) for 1 <= n <= N = (r-1)/2, their Pearson
correlation rho_x, and the low-x interval overlap O_E with hypergeometric
z-score z_ov.  Clause thresholds from the task: |rho_x| <= 3.5/sqrt(N) per
curve, |z_ov| <= 3.5 per curve, and pooled Stouffer |Z| <= 2.5 with
Z = (1/sqrt(K)) sum_i (rho_i sqrt(N_i)) for Z_x and Z = (1/sqrt(K)) sum_i z_i.
Pure standard library only; prints a compact JSON summary on the final line
prefixed with ECDLP_RESULT_JSON:.
"""
import math
import sys

PRIMES = [1009, 1511, 2003, 2503, 3001, 4001]


def is_prime(n):
    """Deterministic Miller-Rabin (valid for n < 3.3e24)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def inv(a, p):
    return pow(a % p, p - 2, p)


def sqrt_mod(n, p):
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
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def qr_set(p):
    return {i * i % p for i in range(1, p)}


def curve_order(a, b, p, qr):
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif rhs in qr:
            cnt += 2
    return cnt


def psi3_roots(b, p):
    roots = []
    for x in range(p):
        x2 = x * x % p
        x4 = x2 * x2 % p
        v = (3 * x4 + 6 * x2 + 12 * b * x - 1) % p
        if v == 0:
            roots.append(x)
    return roots


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def smallest_point(a, b, p):
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, min(y, p - y))
    return None


def velu_params(a, b, x0, p):
    v = (6 * x0 * x0 + 2 * a) % p
    u = (4 * ((x0 * x0 % p * x0 + a * x0 + b) % p)) % p
    w = (u + x0 * v) % p
    ap = (a - 5 * v) % p
    bp = (b - 7 * w) % p
    return v, u, w, ap, bp


def phi_x(x, x0, v, u, p):
    d = (x - x0) % p
    di = inv(d, p)
    return (x + v * di + u * di % p * di) % p


def phi_y(x, y, x0, v, u, p):
    d = (x - x0) % p
    di = inv(d, p)
    fac = (1 - v * di % p * di - 2 * u * di % p * di % p * di) % p
    return y * fac % p


def phi_map(P, x0, v, u, p):
    x, y = P
    return (phi_x(x, x0, v, u, p), phi_y(x, y, x0, v, u, p))


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return float('nan')
    return sxy / math.sqrt(sxx * syy)


def find_curve(p):
    """Minimal b with nonsingular E, prime order r != p, and a psi_3 root.

    Returns (b, r, x0) or None.
    """
    qr = qr_set(p)
    for b in range(1, p):
        if (4 + 27 * b * b) % p == 0:
            continue
        roots = psi3_roots(b, p)
        if not roots:
            continue
        r = curve_order(1, b, p, qr)
        if not (is_prime(r) and r != p):
            continue
        x0 = min(roots)
        # no F_p-rational 3-torsion point: x^3 + x + b must be a non-square
        # for every psi_3 root x.
        good = True
        for x in roots:
            y2 = (x * x % p * x + x + b) % p
            if y2 == 0 or pow(y2, (p - 1) // 2, p) != p - 1:
                good = False
                break
        if not good:
            continue
        return (b, r, x0)
    return None


def analyze_curve(p, b, r, x0):
    """Full verification of one curve; returns a stats dict."""
    a = 1
    v, u, w, ap, bp = velu_params(a, b, x0, p)
    # cross-check against the task's closed forms
    assert ap == (-30 * x0 * x0 - 9) % p
    assert bp == (-70 * x0 * x0 * x0 - 42 * x0 - 27 * b) % p
    disc = (4 * ap * ap % p * ap + 27 * bp * bp) % p
    assert disc != 0, "E' is singular"

    st = {'p': p, 'b': b, 'r': r, 'x0': x0, 'a_prime': ap, 'b_prime': bp}

    # |E'(F_p)| must equal r
    st['order_Eprime'] = curve_order(ap, bp, p, qr_set(p))
    assert st['order_Eprime'] == r

    P = smallest_point(a, b, p)
    assert P is not None
    assert ec_mul(r, P, a, p) is None  # P generates E(F_p)
    st['P'] = P

    R = phi_map(P, x0, v, u, p)
    assert on_curve(R, ap, bp, p)

    N = (r - 1) // 2
    st['N'] = N
    X = []
    Y = []
    violations = 0
    n_checked = 0
    phi_ok = True
    # incremental multiples Q_n = [n]P, T_n = [n]R
    Q = None
    T = None
    for n in range(1, r):
        Q = P if n == 1 else ec_add(Q, P, a, p)
        T = R if n == 1 else ec_add(T, R, ap, p)
        x = Q[0]
        if x == x0:
            violations += 1
        ph = phi_map(Q, x0, v, u, p)
        if not on_curve(ph, ap, bp, p):
            phi_ok = False
        if ph != T:
            phi_ok = False
        n_checked += 1
        if n <= N:
            X.append(x)
            Y.append(T[0])
    st['violations'] = violations
    st['phi_ok'] = phi_ok
    st['n_checked'] = n_checked

    rho = pearson(X, Y)
    st['rho_x'] = rho
    st['rho_x_sqrtN'] = rho * math.sqrt(N)
    m1 = sum(1 for x in X if 2 * x < p)
    m2 = sum(1 for y in Y if 2 * y < p)
    O = sum(1 for x, y in zip(X, Y) if 2 * x < p and 2 * y < p)
    mu = m1 * m2 / N
    var = m1 * m2 * (N - m1) * (N - m2) / (N * N * (N - 1))
    z = (O - mu) / math.sqrt(var)
    st['m1'] = m1
    st['m2'] = m2
    st['O_E'] = O
    st['z_ov'] = z
    st['clause2_ok'] = abs(rho) <= 3.5 / math.sqrt(N)
    st['clause3_ok'] = abs(z) <= 3.5
    return st


def main():
    curves = []
    excluded = []
    for p in PRIMES:
        c = find_curve(p)
        if c is None:
            excluded.append({'p': p, 'reason': 'no b with nonsingular curve, prime order r != p, and psi_3 root in F_p'})
            print('p=%d: excluded (no b with prime order and psi_3 root)' % p)
            continue
        b, r, x0 = c
        st = analyze_curve(p, b, r, x0)
        curves.append(st)
        print('p=%d: b=%d r=%d x0=%d N=%d rho_x=%.6f z_ov=%.6f viol=%d' % (
            p, b, r, x0, st['N'], st['rho_x'], st['z_ov'], st['violations']))

    # pooled Stouffer over the usable curves
    K = len(curves)
    sum_rho_sqrtN = sum(st['rho_x'] * math.sqrt(st['N']) for st in curves)
    sum_z = sum(st['z_ov'] for st in curves)
    if K:
        Zx = sum_rho_sqrtN / math.sqrt(K)
        Zov = sum_z / math.sqrt(K)
    else:
        Zx = float('nan')
        Zov = float('nan')
    clause1_ok = all(st['violations'] == 0 and st['phi_ok'] for st in curves) and len(curves) > 0
    clause2_ok = all(st['clause2_ok'] for st in curves) and abs(Zx) <= 2.5
    clause3_ok = all(st['clause3_ok'] for st in curves) and abs(Zov) <= 2.5
    if len(excluded) > 0:
        verdict = 'inconclusive'
    elif clause1_ok and clause2_ok and clause3_ok:
        verdict = 'supports'
    else:
        verdict = 'refutes'

    summary = {
        'ok': True,
        'task': 'T-10514',
        'curves': K,
        'excluded': len(excluded),
        'violations': sum(st['violations'] for st in curves),
        'clause1_ok': clause1_ok,
        'clause2_ok': bool(clause2_ok),
        'clause3_ok': bool(clause3_ok),
        'verdict': verdict,
    }
    print('ECDLP_RESULT_JSON: ' + json_dumps(summary))


def json_dumps(obj):
    import json
    return json.dumps(obj)


if __name__ == '__main__':
    main()
