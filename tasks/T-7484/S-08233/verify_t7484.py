#!/usr/bin/env python3
"""T-7484 (J0-PseudoMersenne.3): pure-stdlib verifier.

Checks, without third-party packages:
  * the residue criterion 3 | c  <=>  p = 2^k - c == 1 (mod 3) for even k;
  * the smallest sparse pseudo-Mersenne prime p = 2^k - c with 3 | c
    for k = 2m in {32, 48, 64, 96, 128, 192, 256}, plus secp256k1
    p = 2^256 - (2^32 + 977);
  * exact Cornacchia representation 4p = t^2 + 3u^2;
  * all six sextic-twist traces and location of a prime-order ordinary
    j = 0 curve E_b: y^2 = x^3 + b;
  * a genuine GLV endomorphism phi(x, y) = (beta*x, y) on E_b(F_p),
    with explicit eigenvalue lambda mod r satisfying
    lambda^2 + lambda + 1 = 0 and phi(P) = [lambda]P.

Primality is deterministic Miller-Rabin for n < 2^64 and a 64-prime-base
strong probable-prime test for larger values (the same high-confidence
experimental standard as the sibling T-7482/T-7483 censuses).
Runtime is far below 60 seconds.
"""

import json
import math
import random
import sys
import time


SMALL_PRIMES = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
    139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
    223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
    293, 307, 311,
]
MR_DET_BASES = [2, 325, 9375, 28178, 450775, 9780504, 1795265022]


def is_probable_prime(n):
    """Deterministic MR below 2^64; 64-base MR above 2^64."""
    if n < 2:
        return False
    for q in SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    bases = MR_DET_BASES if n < (1 << 64) else SMALL_PRIMES
    for a in bases:
        a %= n
        if a == 0:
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


def tonelli_shanks(n, p):
    """Square root of n modulo odd prime p, or None if non-residue."""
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return r


def sqrt_minus_three_mod_prime(p):
    """Return sqrt(-3) mod p for prime p == 1 mod 3, plus a cube root."""
    exp = (p - 1) // 3
    a = 2
    while True:
        omega = pow(a, exp, p)
        if omega != 1:
            break
        a += 1
    assert (omega * omega + omega + 1) % p == 0
    s = (2 * omega + 1) % p
    assert (s * s + 3) % p == 0
    return s, omega


def cornacchia_p_x2_3y2(p):
    """Exact Cornacchia representation p = x^2 + 3*y^2 for p == 1 mod 3."""
    s, omega = sqrt_minus_three_mod_prime(p)
    a, b = p, s
    while b * b > p:
        a, b = b, a % b
    x = b
    y2 = (p - x * x) // 3
    assert y2 >= 0 and 3 * y2 == p - x * x
    y = math.isqrt(y2)
    assert y * y == y2
    assert x * x + 3 * y * y == p
    return x, y, s, omega


# --- Jacobian arithmetic on y^2 = x^3 + b over F_p (a = 0) ---

def jac_double(P, p):
    X, Y, Z = P
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    Y2 = (Y * Y) % p
    S = (4 * X * Y2) % p
    M = (3 * X * X) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_add(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1sq = (Z1 * Z1) % p
    Z2sq = (Z2 * Z2) % p
    U1 = (X1 * Z2sq) % p
    U2 = (X2 * Z1sq) % p
    S1 = (Y1 * Z2sq % p * Z2) % p
    S2 = (Y2 * Z1sq % p * Z1) % p
    if U1 == U2:
        if S1 != S2:
            return (0, 1, 0)
        return jac_double(P, p)
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    H2 = (H * H) % p
    H3 = (H * H2) % p
    U1H2 = (U1 * H2) % p
    X3 = (R * R - H3 - 2 * U1H2) % p
    Y3 = (R * (U1H2 - X3) - S1 * H3) % p
    Z3 = (H * Z1 % p * Z2) % p
    return (X3, Y3, Z3)


def jac_scalar(k, P, p):
    if k == 0 or P[2] == 0:
        return (0, 1, 0)
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = jac_add(R, Q, p)
        Q = jac_double(Q, p)
        k >>= 1
    return R


def to_affine(P, p):
    X, Y, Z = P
    if Z == 0:
        return None
    zinv = pow(Z, p - 2, p)
    zinv2 = (zinv * zinv) % p
    return ((X * zinv2) % p, (Y * zinv2 % p * zinv) % p)


def find_point(b, p, seed_x=0):
    """Deterministic point on y^2 = x^3 + b."""
    x = seed_x
    while True:
        rhs = (pow(x, 3, p) + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            assert (y * y - pow(x, 3, p) - b) % p == 0
            return (x, y)
        x += 1


def clean_point_order_r(P, r, p):
    return jac_scalar(r, (P[0], P[1], 1), p)[2] == 0


def add_affine(P, Q, b, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) % p * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    assert (y3 * y3 - pow(x3, 3, p) - b) % p == 0
    return (x3, y3)


def mul_affine(k, P, b, p):
    return to_affine(jac_scalar(k, (P[0], P[1], 1), p), p)


def find_prime_twist(p, traces):
    """Find a prime trace t with r = p + 1 - t prime and curve b with order r."""
    candidates = []
    for t in traces:
        r = p + 1 - t
        if r > 3 and is_probable_prime(r):
            candidates.append((t, r))
    results = []
    for t, r in candidates:
        found = None
        for b in range(1, 80):
            # try a few x values until a point appears, then test [r]P = O
            for x0 in range(0, 6):
                P = find_point(b, p, x0)
                if clean_point_order_r(P, r, p):
                    found = (b, P)
                    break
            if found is not None:
                break
        assert found is not None, (p, t, r)
        results.append((t, r, found[0], found[1]))
    assert results, (p, "no prime-order twist")
    return results


def verify_glv(p, b, P, r, omega_p):
    """Verify phi(x,y) = (beta x, y) is a GLV endomorphism with eigenvalue lam."""
    assert r % 3 == 1
    s_r, omega_r = sqrt_minus_three_mod_prime(r)
    # sqrt_minus_three_mod_prime also returns a cube root omega_r mod r.
    assert (omega_r * omega_r + omega_r + 1) % r == 0
    inv2 = (r + 1) // 2
    lam1 = ((-1 + s_r) * inv2) % r
    lam2 = ((-1 - s_r) * inv2) % r
    for lam in (lam1, lam2):
        assert (lam * lam + lam + 1) % r == 0
        assert pow(lam, 3, r) == 1 and lam != 1
    beta = omega_p
    assert (beta * beta + beta + 1) % p == 0

    def phi(point):
        return ((beta * point[0]) % p, point[1])

    # determine the eigenvalue matching our beta
    lam = None
    for cand in (lam1, lam2):
        if mul_affine(cand, P, b, p) == phi(P):
            lam = cand
            break
    assert lam is not None

    # Check on several independent deterministic points on E_b.
    points = [P]
    x = 1
    while len(points) < 6:
        Q = find_point(b, p, x)
        x += 7
        if Q != P:
            points.append(Q)
    checks = 0
    for Q in points:
        assert clean_point_order_r(Q, r, p)
        assert mul_affine(r, Q, b, p) is None
        assert mul_affine(lam, Q, b, p) == phi(Q)
        # lambda^2 + lambda + 1 = 0 translates to phi^2(Q)+phi(Q)+Q = O
        phiQ = phi(Q)
        phi2Q = phi(phiQ)
        sumQ = add_affine(add_affine(phi2Q, phiQ, b, p), Q, b, p)
        assert sumQ is None
        checks += 1
    # Explicit homomorphism on a pair.
    Q1, Q2 = points[0], points[1]
    lhs = phi(add_affine(Q1, Q2, b, p))
    rhs = add_affine(phi(Q1), phi(Q2), b, p)
    assert lhs == rhs
    checks += 1
    return lam, beta, checks


def main():
    t0 = time.time()

    # 1. Residue criterion 3 | c <=> p = 2^k - c == 1 (mod 3), for even k.
    residue_checks = 0
    even_ks = [32, 48, 64, 96, 128, 192, 256]
    for k in even_ks:
        B = 1 << k
        for c in range(1, 201):
            p = B - c
            assert (p % 3 == 1) == (c % 3 == 0)
            residue_checks += 1
    # Also the exact Lean divisibility statement for representative B, c.
    for B, c in [(1 << 8, 0), (1 << 8, 3), (1 << 8, 5), (1 << 256, 0),
                 (1 << 256, 3), (1 << 256, 4294968273)]:
        assert ((B - c - 1) % 3 == 0) == (c % 3 == 0)
        residue_checks += 1

    # 2. Find the smallest sparse pseudo-Mersenne primes with 3 | c.
    # For each even bit length k = 2m, scan c = 3, 6, 9, ... (hence 3 | c
    # and p = 2^k - c odd) and take the smallest c for which p is prime
    # AND at least one sextic twist E_b has prime order.  The second condition
    # makes the ordinary j = 0 GLV census non-vacuous for every row.
    def cornacchia_traces(p):
        x, y, _s, _om = cornacchia_p_x2_3y2(p)
        ts = [2 * x, -2 * x, x + 3 * y, -(x + 3 * y),
              x - 3 * y, -(x - 3 * y)]
        uniq = []
        for tr in ts:
            if tr not in uniq:
                uniq.append(tr)
        return x, y, uniq

    rows = []
    for k in even_ks:
        B = 1 << k
        c = 3
        scanned = 0
        while True:
            p = B - c
            if is_probable_prime(p):
                scanned += 1
                x, y, traces = cornacchia_traces(p)
                if any(p + 1 - tr > 3 and is_probable_prime(p + 1 - tr)
                       for tr in traces):
                    break
            c += 3
        assert c % 3 == 0 and p == B - c and p % 3 == 1
        assert c * c < B
        rows.append({"name": f"pm_2^{k}_minus_{c}", "k": k, "c": c, "p": p,
                     "kind": "smallest_sparse_3div_c_prime_twist",
                     "prime_p_scanned": scanned})

    # secp256k1, included explicitly.
    secp_c = (1 << 32) + 977
    secp_p = (1 << 256) - secp_c
    assert secp_c % 3 == 0 and secp_p % 3 == 1 and secp_c * secp_c < (1 << 256)
    rows.append({"name": "secp256k1", "k": 256, "c": secp_c, "p": secp_p,
                 "kind": "secp256k1"})

    # 3. Exact Cornacchia and GLV verification for every row.
    total_glv_checks = 0
    for idx, row in enumerate(rows):
        p = row["p"]
        # primality is reported as 64-base strong probable prime for >64 bits,
        # deterministic Miller-Rabin below 2^64.
        assert is_probable_prime(p)
        x, y, _s, omega_p = cornacchia_p_x2_3y2(p)
        t_rep = 2 * x
        u_rep = 2 * y
        assert t_rep * t_rep + 3 * u_rep * u_rep == 4 * p
        # the same exact identity in canonical (t,u) variables
        assert 4 * p == t_rep ** 2 + 3 * u_rep ** 2
        # six sextic-twist traces from the Cornacchia representation
        raw_traces = [t_rep, -t_rep, x + 3 * y, -(x + 3 * y),
                      x - 3 * y, -(x - 3 * y)]
        assert all(tr * tr <= 4 * p for tr in raw_traces)
        traces = []
        for tr in raw_traces:
            if tr not in traces:
                traces.append(tr)
        prime_twists = find_prime_twist(p, traces)
        # Verify all prime-order twists discovered (usually one or two).
        lam_rows = []
        for trace, r, b, P in prime_twists:
            lam, beta, checks = verify_glv(p, b, P, r, omega_p)
            total_glv_checks += checks
            lam_rows.append({"trace": trace, "r": r, "b": b,
                             "lambda": lam, "beta": beta,
                             "glv_checks": checks})
        row.update({
            "cornacchia_x": x, "cornacchia_y": y,
            "t": t_rep, "u": u_rep,
            "four_p_exact": (t_rep * t_rep + 3 * u_rep * u_rep == 4 * p),
            "traces": traces,
            "prime_order_twists": lam_rows,
        })
        print(
            f"{row['name']}: k={row['k']} c={row['c']} p%3={p % 3} "
            f"4p={t_rep}^2+3*{u_rep}^2 prime_twists={len(lam_rows)} "
            f"r={lam_rows[0]['r']} b={lam_rows[0]['b']} "
            f"lambda={lam_rows[0]['lambda']}",
            file=sys.stderr,
        )

    elapsed = time.time() - t0
    assert elapsed < 60.0
    assert len(rows) == 8
    assert all(row["four_p_exact"] for row in rows)
    assert all(len(row["prime_order_twists"]) >= 1 for row in rows)
    assert total_glv_checks >= 8 * 7

    summary = {
        "rows": len(rows),
        "residue_checks": residue_checks,
        "total_glv_checks": total_glv_checks,
        "elapsed_s": round(elapsed, 4),
        "all_four_p_exact": True,
        "all_prime_order_twists_glv": True,
        "all_c_divisible_by_3_and_p_1_mod_3": True,
    }
    print("summary: " + json.dumps(summary, sort_keys=True), file=sys.stderr)
    print("details: " + json.dumps(rows, sort_keys=True), file=sys.stderr)
    print(json.dumps({"ok": True}))


if __name__ == "__main__":
    main()
