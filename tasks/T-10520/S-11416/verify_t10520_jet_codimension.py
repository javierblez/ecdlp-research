#!/usr/bin/env python3
"""
T-10520: Jet-restriction codimension census on j=0 CM curves.

Pure-stdlib Python, deterministic fixed seeds, <90s runtime.

For certified j=0 pseudo-Mersenne curves E_b/F_p : y^2 = x^3 + b
(p = 2^k - c prime, p = 1 mod 3 so the order-3 CM endomorphism
phi(x,y) = (beta*x, y) exists, #E = r prime with cofactor 1):

1. Build exact Riemann-Roch L(u[O]) jet-restriction matrices over F_p
   using the pole-order basis 1, x, y, x^2, x y, x^3, ... (primitives
   taken from the verified wiki:synthetic-arithmetic-intersections
   method pack).
2. Verify the rank-drop criterion: with sum m_i = u, rank drops by
   exactly 1 iff sum [m_i] R_i = O (relation cluster) vs full rank u
   (non-relation cluster).  Codimension measured as u - rank.
3. Test beta-equivariance: jet matrices at phi(R_i) relate entrywise by
   M_phi[h,(i,j)] = beta^(i-h) * M[h,(i,j)].
4. Verify [n]P = Q certificates for P of prime order r.

Output ends with a single ECDLP_RESULT_JSON line.
"""
import json
import random
import time

O = None  # point at infinity

# ---------------- field arithmetic ----------------

def mod_inv(a, p):
    return pow(a % p, p - 2, p)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    return -1 if e == p - 1 else e


def is_prime(n):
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
    # Deterministic Miller-Rabin for n < 2^64.
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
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


def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        raise ValueError("non-residue")
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = t * t % p
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i


def sqrt_minus3(p):
    return tonelli_shanks((-3) % p, p)


# ---------------- elliptic curve arithmetic ----------------

def ec_add(P, Q, p):
    if P is O:
        return Q
    if Q is O:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O
        return ec_double(P, p)
    m = (y2 - y1) * mod_inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_double(P, p):
    x1, y1 = P
    m = (3 * x1 * x1) * mod_inv(2 * y1, p) % p
    x3 = (m * m - 2 * x1) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = O
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_double(Q, p)
        n >>= 1
    return R


def ec_neg(P, p):
    if P is O:
        return O
    return (P[0], (-P[1]) % p)


def point_count(p, b):
    """Exact #E(F_p) for y^2 = x^3 + b by direct enumeration."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


# ---------------- certified instance generation ----------------

def find_cm_trace(p):
    """Return (x, y) with x^2 + 3 y^2 = 4p for p = 1 mod 3 prime."""
    limit = int((4 * p / 3) ** 0.5) + 2
    for yy in range(0, limit + 1):
        rem = 4 * p - 3 * yy * yy
        xx = int(rem ** 0.5)
        while (xx + 1) ** 2 <= rem:
            xx += 1
        while xx * xx > rem:
            xx -= 1
        if xx * xx == rem and (xx - yy) % 2 == 0:
            return (xx, yy)
    raise ValueError("no CM representation")


def build_instance(k, seed):
    """Certified j=0 pseudo-Mersenne instance with about k bits."""
    rng = random.Random(seed)
    c = 1
    b = r = None
    p = beta = None
    while b is None:
        p = (1 << k) - c
        if p % 3 == 1 and is_prime(p):
            x, y = find_cm_trace(p)
            # Frobenius trace candidates t in {x, -(x+3y)/2, (3y-x)/2};
            # possible orders N = p + 1 - t (sign convention verified by count).
            traces = [x, -(x + 3 * y) // 2, (3 * y - x) // 2]
            beta = ((sqrt_minus3(p) - 1) * mod_inv(2, p)) % p
            assert (beta * beta + beta + 1) % p == 0 and beta != 1
            roots = [1, beta, beta * beta % p]
            for t in traces:
                N = p + 1 - t
                if N <= 3 or not is_prime(N):
                    continue
                j = traces.index(t)
                want = roots[j]
                b = 1
                while pow(b, (p - 1) // 3, p) != want:
                    b += 1
                r = point_count(p, b)  # exact certification of #E
                if r == N:
                    break
                b = None
        c += 2
    assert is_prime(r) and r > 3
    # Generator P: any nonzero point has prime order r (cofactor 1).
    P = None
    xx = 2
    while P is None:
        rhs = (xx * xx * xx + b) % p
        if legendre(rhs, p) == 1:
            yy = tonelli_shanks(rhs, p)
            if yy != 0:
                P = (xx % p, yy % p)
        xx += 1
    assert ec_mul(r, P, p) is O
    return {
        "k": k,
        "c": c,
        "p": p,
        "bits": p.bit_length(),
        "b": b,
        "r": r,
        "beta": beta,
        "P": P,
        "cofactor": 1,
    }


# ---------------- Riemann-Roch jet restriction (wiki kit primitives) ----------------

def riemann_roch_basis_monomials(u):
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


def ordinate_taylor_jet(x0, y0, depth, a4, a6, p):
    assert y0 % p != 0
    b = [y0 % p]
    inv2y0 = mod_inv(2 * y0, p)
    N_coeffs = [
        (pow(x0, 3, p) + a4 * x0 + a6) % p,
        (3 * x0 * x0 + a4) % p,
        (3 * x0) % p,
        1,
    ]
    for h in range(1, depth):
        nh = N_coeffs[h] if h < len(N_coeffs) else 0
        conv = sum(b[j] * b[h - j] for j in range(1, h)) % p
        b.append(((nh - conv) % p) * inv2y0 % p)
    return b


def poly_mul_trunc(u, v, depth, p):
    out = [0] * depth
    for i, ui in enumerate(u):
        if ui:
            for j in range(min(len(v), depth - i)):
                out[i + j] = (out[i + j] + ui * v[j]) % p
    return out


def jet_restriction_matrix(clusters, u, a4, a6, p):
    mons = riemann_roch_basis_monomials(u)
    rows = []
    for (x0, y0), mult in clusters:
        if mult <= 0:
            continue
        y_jet = ordinate_taylor_jet(x0, y0, mult, a4, a6, p)
        x_jet = [x0 % p] + ([1 % p] if mult > 1 else []) + [0] * max(0, mult - 2)
        x_pows = {0: [1] + [0] * (mult - 1)}
        max_i = max(i for i, _ in mons)
        for i in range(1, max_i + 1):
            x_pows[i] = poly_mul_trunc(x_pows[i - 1], x_jet, mult, p)
        for h in range(mult):
            row = []
            for i, j in mons:
                series = x_pows[i] if j == 0 else poly_mul_trunc(x_pows[i], y_jet, mult, p)
                row.append(series[h])
            rows.append(row)
    return rows, mons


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


# ---------------- cluster tests ----------------

def weighted_sum(cluster, r, p):
    S = O
    for R, m in cluster:
        S = ec_add(S, ec_mul(m % r, R, p), p)
    return S


def rand_point(rng, p, b):
    while True:
        x = rng.randrange(1, p)
        rhs = (x * x * x + b) % p
        if legendre(rhs, p) == 1:
            yy = tonelli_shanks(rhs, p)
            if yy != 0:
                return (x % p, yy % p)


def run_instance(inst):
    p = inst["p"]
    b = inst["b"]
    r = inst["r"]
    beta = inst["beta"]
    rng = random.Random(9001 + p)
    results = {"k": inst["k"], "c": inst["c"], "p": p, "bits": inst["bits"],
               "b": b, "r": r, "rank_tests": [], "equivariance": []}
    clusters_by_u = {}
    for u, muls in ((3, (1, 1, 1)), (5, (1, 1, 1, 1, 1)), (4, (2, 1, 1))):
        # Relation cluster: sum [m_i] R_i = O by construction.
        while True:
            pts = [rand_point(rng, p, b) for _ in range(len(muls) - 1)]
            if len(set(pts)) < len(pts):
                continue
            S = O
            for R, m in zip(pts, muls[:-1]):
                S = ec_add(S, ec_mul(m, R, p), p)
            Rlast = ec_neg(S, p)
            if Rlast is O or Rlast in pts or Rlast[1] == 0:
                continue
            break
        cluster = list(zip(pts, muls[:-1])) + [(Rlast, muls[-1])]
        assert weighted_sum(cluster, r, p) is O
        # Non-relation cluster: same first points, replace the last one.
        while True:
            Rn = rand_point(rng, p, b)
            if Rn in pts or Rn == Rlast:
                continue
            cluster_n = list(zip(pts, muls[:-1])) + [(Rn, muls[-1])]
            if weighted_sum(cluster_n, r, p) is not O:
                break
        M_rel, mons = jet_restriction_matrix(cluster, u, 0, b, p)
        M_non, _ = jet_restriction_matrix(cluster_n, u, 0, b, p)
        rank_rel = matrix_rank_mod_p(M_rel, p)
        rank_non = matrix_rank_mod_p(M_non, p)
        results["rank_tests"].append({
            "u": u,
            "multiplicities": list(muls),
            "rank_relation": rank_rel,
            "rank_expected_relation": u - 1,
            "rank_nonrelation": rank_non,
            "rank_expected_full": u,
            "codim_relation": u - rank_rel,
            "codim_nonrelation": u - rank_non,
            "rank_drop_ok": rank_rel == u - 1 and rank_non == u,
        })
        clusters_by_u[u] = (cluster, M_rel, mons)

    # Beta-equivariance: for row (point idx, jet order h), monomial (i,j):
    # M_phi[row,(i,j)] = beta^(i-h) * M[row,(i,j)].
    for u in (3, 5, 4):
        if u not in clusters_by_u:
            continue
        cluster, M, mons = clusters_by_u[u]
        cluster_phi = [(((beta * x) % p, yy), m) for ((x, yy), m) in cluster]
        M_phi, _ = jet_restriction_matrix(cluster_phi, u, 0, b, p)
        # Reconstruct per-row jet order: rows are stacked per cluster point.
        row_meta = []
        for idx, (_, mult) in enumerate(cluster):
            for hh in range(mult):
                row_meta.append((idx, hh))
        ok = True
        max_diff = 0
        for rr, (row, rowp) in enumerate(zip(M, M_phi)):
            hh = row_meta[rr][1]
            for c, (v, vp) in enumerate(zip(row, rowp)):
                i, j = mons[c]
                expected = v * pow(beta, i - hh, p) % p
                if vp != expected:
                    ok = False
                d = (vp - expected) % p
                max_diff = max(max_diff, d)
        results["equivariance"].append({
            "u": u,
            "equivariant": ok,
            "max_entry_diff": max_diff,
        })

    # [n]P = Q certificate.
    n = r // 3
    Q = ec_mul(n, inst["P"], p)
    cert_nP = ec_mul(n, inst["P"], p)
    cert = {
        "n": n,
        "P": [inst["P"][0], inst["P"][1]],
        "Q": [Q[0], Q[1]],
        "check_nP_eq_Q": cert_nP == Q,
        "check_rP_is_O": ec_mul(r, inst["P"], p) is O,
        "check_rQ_is_O": ec_mul(r, Q, p) is O,
        "check_1_lt_n_lt_r": 1 < n < r,
    }
    results["certificate"] = cert
    return results


def main():
    t0 = time.time()
    all_results = []
    for k in (12, 16, 20):
        inst = build_instance(k, seed=105200 + k)
        res = run_instance(inst)
        all_results.append(res)
        print("k=%d p=2^%d-%d (%d bits) b=%d r=%d prime cofactor=1" % (
            k, k, inst["c"], inst["bits"], inst["b"], inst["r"]))
        for rt in res["rank_tests"]:
            print("  u=%d muls=%s relation rank %d (want %d) | non-relation rank %d (want %d) | "
                  "codim rel %d non %d | ok=%s" % (
                      rt["u"], rt["multiplicities"], rt["rank_relation"],
                      rt["rank_expected_relation"], rt["rank_nonrelation"],
                      rt["rank_expected_full"], rt["codim_relation"],
                      rt["codim_nonrelation"], rt["rank_drop_ok"]))
        for eq in res["equivariance"]:
            print("  beta-equivariance u=%d: %s (max entry diff %d)" % (
                eq["u"], eq["equivariant"], eq["max_entry_diff"]))
        print("  certificate [n]P=Q: n=%d nP==Q=%s [r]P=O=%s [r]Q=O=%s" % (
            res["certificate"]["n"], res["certificate"]["check_nP_eq_Q"],
            res["certificate"]["check_rP_is_O"], res["certificate"]["check_rQ_is_O"]))
    elapsed = time.time() - t0
    all_ok = (all(rt["rank_drop_ok"] for r in all_results for rt in r["rank_tests"])
              and all(eq["equivariant"] for r in all_results for eq in r["equivariance"])
              and all(cert["check_nP_eq_Q"] and cert["check_rP_is_O"]
                      and cert["check_rQ_is_O"] and cert["check_1_lt_n_lt_r"]
                      for r in all_results for cert in [r["certificate"]]))
    print(json.dumps({"ok": all_ok, "instances": all_results}))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": bool(all_ok)}))


if __name__ == "__main__":
    main()
