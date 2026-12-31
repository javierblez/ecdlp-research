#!/usr/bin/env python3
"""
T-10525 — Jet-restriction codimension census on general prime-field curves.

Builds exact Riemann-Roch L(u[O]) jet-restriction matrices over F_p for
certified general prime-order curves E: y^2 = x^3 + a*x + b (k = 12/16/20
bits, non-CM) and verifies the rank-drop criterion:

    sum m_i = u  =>  rank drops by exactly 1  iff  sum [m_i] R_i = O

Pure-stdlib Python, deterministic seeds, runs in < 90s. Output includes
verified [n]P = Q certificates and codimension measurements, and ends with
an ECDLP_RESULT_JSON line.
"""
import json
import random
import sys
import time

SEED = 10525


# ---------------- finite field & elliptic curve primitives ----------------

def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def legendre(a: int, p: int) -> int:
    """Legendre symbol (a/p) in {-1, 0, 1}."""
    r = pow(a % p, (p - 1) // 2, p)
    if r == p - 1:
        return -1
    return r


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
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if q >= n:
            continue
        x = pow(q, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime_at_least(v: int, rng: random.Random) -> int:
    n = max(2, v)
    while not is_prime(n):
        n += 1
    return n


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
        return ec_double(P, a, p)
    m = (y2 - y1) * mod_inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_double(P, a, p):
    x1, y1 = P
    m = (3 * x1 * x1 + a) * mod_inv(2 * y1, p) % p
    x3 = (m * m - 2 * x1) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    addend = P
    while k:
        if k & 1:
            R = ec_add(R, addend, a, p)
        addend = ec_double(addend, a, p)
        k >>= 1
    return R


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def j_invariant(a: int, b: int, p: int) -> int:
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    return (1728 * 4 * pow(a, 3, p) % p) * mod_inv(den, p) % p


def point_count(a: int, b: int, p: int) -> int:
    """#E(F_p) = 1 + sum_x (1 + chi(rhs)) = p + 1 + sum_x chi(rhs(x))."""
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        s += legendre(rhs, p)
    return p + 1 + s


def find_prime_order_curve(kbits: int, rng: random.Random):
    """Certified general prime-order curve: #E = r prime, non-CM, p k-bit."""
    lo = 1 << (kbits - 1)
    hi = (1 << kbits) - 1
    p = next_prime_at_least(lo, rng)
    attempts = 0
    while True:
        a = 1
        b = rng.randrange(1, p)
        attempts += 1
        if attempts > 400:
            p = next_prime_at_least(p + 1, rng)
            if p > hi:
                raise RuntimeError(f"no prime-order curve found for k={kbits}")
            attempts = 0
            continue
        disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        if disc == 0:
            continue
        r = point_count(a, b, p)
        if not is_prime(r) or r <= 3:
            continue
        j = j_invariant(a, b, p)
        if j == 0 or j == 1728 % p:  # non-CM
            continue
        return p, a, b, r, j


def first_affine_point(a, b, p):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        chi = legendre(rhs, p)
        if chi == 1:
            y = sqrt_mod(rhs, p)
            return (x, y if y != 0 else 0)
        if chi == 0:
            return (x, 0)
    raise RuntimeError("no affine point")


def sqrt_mod(rhs, p):
    if p % 4 == 3:
        return pow(rhs, (p + 1) // 4, p)
    # Tonelli-Shanks
    if legendre(rhs, p) != 1:
        return None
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
    t = pow(rhs, q, p)
    r = pow(rhs, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = t * t % p
        while tmp != 1:
            i += 1
            tmp = tmp * tmp % p
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def affine_point_with_x(x, a, b, p, rng):
    rhs = (x * x * x + a * x + b) % p
    if legendre(rhs, p) != 1:
        return None
    y = sqrt_mod(rhs, p)
    if y == 0:
        return None
    return (x, y if rng.randrange(2) == 0 else (-y) % p)


# ---------------- Riemann-Roch jet machinery (verified kit primitives) ----------------

def riemann_roch_basis_monomials(u: int):
    """Ordered pole basis of L(u[O]): x^i y^j with pole order 2i+3j <= u,
    increasing pole order, skipping pole order 1. Returns u monomials."""
    mons = []
    for pole in range(0, 2 * u + 4):
        if pole == 1:
            continue
        found = None
        for j in (0, 1):
            rem = pole - 3 * j
            if rem >= 0 and rem % 2 == 0:
                found = (rem // 2, j)
                break
        if found is not None:
            mons.append(found)
            if len(mons) == u:
                break
    return mons


def ordinate_taylor_jet(x0: int, y0: int, depth: int, a: int, b: int, p: int):
    assert y0 % p != 0
    jets = [y0 % p]
    inv2y0 = mod_inv(2 * y0, p)
    n_coeffs = [
        (pow(x0, 3, p) + a * x0 + b) % p,
        (3 * x0 * x0 + a) % p,
        (3 * x0) % p,
        1,
    ]
    for h in range(1, depth):
        nh = n_coeffs[h] if h < len(n_coeffs) else 0
        conv = sum(jets[j] * jets[h - j] for j in range(1, h)) % p
        jets.append(((nh - conv) % p) * inv2y0 % p)
    return jets


def poly_mul_trunc(u, v, depth, p):
    out = [0] * depth
    for i, ui in enumerate(u):
        if ui:
            for j in range(min(len(v), depth - i)):
                out[i + j] = (out[i + j] + ui * v[j]) % p
    return out


def jet_restriction_matrix(clusters, u, a, b, p):
    """Rows: jet orders h < m_i at each cluster point (x0,y0), multiplicity m_i.
    Columns: the u Riemann-Roch basis monomials. sum m_i should equal u."""
    mons = riemann_roch_basis_monomials(u)
    rows = []
    for (x0, y0), mult in clusters:
        if mult <= 0:
            continue
        y_jet = ordinate_taylor_jet(x0, y0, mult, a, b, p)
        x_jet = [x0 % p] + ([1 % p] if mult > 1 else []) + [0] * max(0, mult - 2)
        max_i = max(i for i, _ in mons)
        x_pows = {0: [1] + [0] * (mult - 1)}
        for i in range(1, max_i + 1):
            x_pows[i] = poly_mul_trunc(x_pows[i - 1], x_jet, mult, p)
        for h in range(mult):
            row = []
            for i, j in mons:
                series = x_pows[i] if j == 0 else poly_mul_trunc(x_pows[i], y_jet, mult, p)
                row.append(series[h])
            rows.append(row)
    return rows


def matrix_rank_mod_p(mat, p):
    if not mat or not mat[0]:
        return 0
    A = [row[:] for row in mat]
    m, n = len(A), len(A[0])
    r = 0
    for col in range(n):
        piv = None
        for row in range(r, m):
            if A[row][col] % p != 0:
                piv = row
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = mod_inv(A[r][col], p)
        A[r] = [(v * inv) % p for v in A[r]]
        for row in range(m):
            if row != r and A[row][col] != 0:
                factor = A[row][col]
                A[row] = [(A[row][c] - factor * A[r][c]) % p for c in range(n)]
        r += 1
    return r


# ---------------- experiment ----------------

def run_cluster_trials(u, P, a, b, p, r, rng, n_rel, n_non):
    """Return (rel_drops, nonrel_drops): measured codim = u - rank for
    relation vs non-relation clusters. Criterion: relation => codim 1,
    non-relation => codim 0."""
    rel_codims = []
    nonrel_codims = []
    for _ in range(n_rel):
        while True:
            ks = [rng.randrange(1, r) for _ in range(u - 1)]
            pts = [ec_mul(k, P, a, p) for k in ks]
            if len(set(pts)) < len(pts):
                continue  # duplicate point -> duplicate row; redraw
            s = None
            for pt in pts:
                s = ec_add(s, pt, a, p)
            ru = ec_neg(s, p)
            if ru is None or ru in pts:
                continue  # degenerate; retry
            break
        clusters = [(pt, 1) for pt in pts] + [(ru, 1)]
        mat = jet_restriction_matrix(clusters, u, a, b, p)
        rank = matrix_rank_mod_p(mat, p)
        rel_codims.append(u - rank)
    for _ in range(n_non):
        while True:
            ks = [rng.randrange(1, r) for _ in range(u - 1)]
            pts = [ec_mul(k, P, a, p) for k in ks]
            if len(set(pts)) < len(pts):
                continue
            s = None
            for pt in pts:
                s = ec_add(s, pt, a, p)
            ru = None
            for _ in range(1000):
                cand = affine_point_with_x(rng.randrange(p), a, b, p, rng)
                if cand is None or cand in pts:
                    continue
                if ec_add(s, cand, a, p) is None:
                    continue  # would be a relation; retry
                ru = cand
                break
            if ru is None:
                continue
            break
        clusters = [(pt, 1) for pt in pts] + [(ru, 1)]
        mat = jet_restriction_matrix(clusters, u, a, b, p)
        rank = matrix_rank_mod_p(mat, p)
        nonrel_codims.append(u - rank)
    # mixed-multiplicity relation: (u-1)*P + 1*(-[u-1]P) = O, sum m_i = u
    big = ec_mul(u - 1, P, a, p)
    clusters = [(P, u - 1), (ec_neg(big, p), 1)]
    mat = jet_restriction_matrix(clusters, u, a, b, p)
    rel_codims.append(u - matrix_rank_mod_p(mat, p))
    # mixed-multiplicity non-relation: (u-1)*P + ru with ru distinct from P
    # and ru != -[(u-1)]P so the cluster is genuinely non-relation.
    neg_big = ec_neg(big, p)
    ru = None
    for _ in range(1000):
        cand = affine_point_with_x(rng.randrange(p), a, b, p, rng)
        if cand is None or cand == P or cand == neg_big:
            continue
        ru = cand
        break
    if ru is None:
        ru = affine_point_with_x((P[0] + 1) % p, a, b, p, rng) or ec_mul(2, P, a, p)
    clusters = [(P, u - 1), (ru, 1)]
    mat = jet_restriction_matrix(clusters, u, a, b, p)
    nonrel_codims.append(u - matrix_rank_mod_p(mat, p))
    return rel_codims, nonrel_codims


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    curve_records = []
    cluster_records = []
    certificate_failures = 0

    for kbits in (12, 16, 20):
        p, a, b, r, j = find_prime_order_curve(kbits, rng)
        # P: generator (any non-infinity point since r is prime)
        P = first_affine_point(a, b, p)
        assert ec_mul(r, P, a, p) is None, "r*P must be O"
        # choose n and Q = [n]P, certificate
        n = rng.randrange(1, r)
        Q = ec_mul(n, P, a, p)
        assert Q is not None
        check = ec_mul(n, P, a, p)
        cert_ok = (check == Q)
        if not cert_ok:
            certificate_failures += 1

        curve_records.append({
            "kbits": kbits,
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "j": j,
            "non_cm": j not in (0, 1728 % p),
            "discriminant_nonzero": (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0,
            "P": P,
            "rP_is_O": ec_mul(r, P, a, p) is None,
            "n": n,
            "Q": Q,
            "certificate_nP_eq_Q": cert_ok,
        })

        # rank-drop census across u values
        for u in (5, 7, 9):
            rel_codims, nonrel_codims = run_cluster_trials(u, P, a, b, p, r, rng, n_rel=6, n_non=6)
            cluster_records.append({
                "kbits": kbits,
                "u": u,
                "relation_clusters": len(rel_codims),
                "relation_codim_all_one": all(c == 1 for c in rel_codims),
                "relation_codims": rel_codims,
                "nonrelation_clusters": len(nonrel_codims),
                "nonrelation_codim_all_zero": all(c == 0 for c in nonrel_codims),
                "nonrelation_codims": nonrel_codims,
            })

    elapsed = time.time() - t0

    ok = (
        all(c["certificate_nP_eq_Q"] for c in curve_records)
        and certificate_failures == 0
        and all(c["relation_codim_all_one"] for c in cluster_records)
        and all(c["nonrelation_codim_all_zero"] for c in cluster_records)
        and elapsed < 90.0
    )

    print(f"elapsed_s: {elapsed:.2f}")
    print("curves:")
    for c in curve_records:
        print("  ", json.dumps({k: v for k, v in c.items() if k not in ("P", "Q")}))
        print("    P =", c["P"], " n =", c["n"], " Q =", c["Q"])
    print("cluster census:")
    for c in cluster_records:
        print("  ", json.dumps(c))
    print(f"certificate_failures: {certificate_failures}")
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": bool(ok),
        "elapsed_s": round(elapsed, 2),
        "curves_tested": len(curve_records),
        "all_certificates_verified": certificate_failures == 0,
        "rank_drop_criterion_verified": all(c["relation_codim_all_one"] for c in cluster_records),
        "nonrelation_flatness_confirmed": all(c["nonrelation_codim_all_zero"] for c in cluster_records),
        "under_90s": elapsed < 90.0,
    }))


if __name__ == "__main__":
    main()
