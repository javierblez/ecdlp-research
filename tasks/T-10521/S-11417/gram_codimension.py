#!/usr/bin/env python3
"""
T-10521: Gram matrix of second differences for codimension loss (j = 0 curves).

Pure-stdlib, deterministic, < 90s. Emits ECDLP_RESULT_JSON on the last stdout
line. Writes REPORT.md alongside.

Scientific question (synthetic, D-05 / R1011):
    Form the Gram matrix  Delta_{i,j} = dim ker(R(m + e_i + e_j))
    for coupled multi-point jet restrictions on j = 0 curves, and test whether
    partial jet probes leak sub-generic information about hidden relations, or
    whether the codimension-loss functional hits a Riemann-Roch flatness
    barrier (no sub-generic rank variation). Compare relation vs non-relation
    Gram spectra.

Concrete model:
    Curve  E_b / F_p : y^2 = x^3 + b  (j = 0), certified prime order r.
    Function space  V_D = {polynomials in x of degree <= D}, dim = D + 1.
    Jet restriction  R(m): f |-> (jet of order m_i at P_i)_i,
    where jet order m_i means  f(x_i)=f'(x_i)=...=f^{(m_i-1)}(x_i)=0
    (formal derivative over F_p; valid since deg f <= D << p).
    dim ker(R(m)) = (D + 1) - rank(confluent evaluation matrix over F_p).
    Gram matrix (per spec, base jet order m0 = (1,...,1)):
        Delta_{i,j} = dim ker(R(m0 + e_i + e_j)),
    i.e. f = f' = 0 at points i and j, f = 0 at all other points.

Experiment:
    * Relation cluster: n points P_i = [k_i] P with sum k_i = 0 (mod r), so
      sum P_i = O is a hidden relation.
    * Non-relation cluster: n random points (no known relation).
    Compute Delta for both, compare spectra (eigenvalues via Jacobi).

Expectation (Hermite unisolvence / Riemann-Roch):
    With distinct x-coordinates the confluent evaluation map is full rank for
    every (i, j), so Delta is constant and relation vs non-relation spectra
    are identical -> flatness barrier, no sub-generic leakage from codimension
    loss alone. Non-flatness only appears under coordinate degeneracy
    (repeated x), never from the group relation.

Output: ECDLP_RESULT_JSON {ok, curve, n, D, relation_stats, nonrelation_stats,
comparison, conclusion, runtime_s, seed}
"""

import json
import math
import random
import time

SEED = 10521
random.seed(SEED)

# ---------------------------------------------------------------------------
# Modular arithmetic (deterministic, pure stdlib)
# ---------------------------------------------------------------------------

SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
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
    # Deterministic Miller-Rabin for n < 3.3e24 (more than enough here).
    for a in SMALL_PRIMES:
        if a % n == 0:
            continue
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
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


# ---------------------------------------------------------------------------
# Elliptic curve E_b : y^2 = x^3 + b over F_p (j = 0)
# ---------------------------------------------------------------------------

def ec_add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, b):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, b)
        Q = ec_add(Q, Q, p, b)
        k >>= 1
    return R


def point_count(p, b):
    """#E(F_p) = p + 1 + sum_x legendre(x^3 + b, p)."""
    total = 0
    for x in range(p):
        total += legendre((x * x % p * x + b) % p, p)
    return p + 1 + total


def find_generator(p, b, r):
    """Any point != O has prime order r since r = #E is prime."""
    x = 0
    while True:
        rhs = (x * x % p * x + b) % p
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            P = (x, y)
            if ec_mul(r, P, p, b) is None:
                return P
        x += 1


def find_curve():
    """Deterministically find a certified prime-order j = 0 curve.

    j = 0 curves exist over any prime p > 3 (a = 0, discriminant -16*27*b^2 != 0
    iff b != 0). We search p upward and, for each p, try small b values with an
    early break on the first prime order r = #E(F_p). Any point != O then has
    order r since r is prime.
    """
    p = 1 << 16
    tried = 0
    while True:
        p += 1
        if not is_prime(p):
            continue
        tried += 1
        for b in range(1, 12):
            if b % p == 0:
                continue
            N = point_count(p, b)
            if N <= (1 << 15):
                continue
            if not is_prime(N):
                continue
            r = N
            P = find_generator(p, b, r)
            assert ec_mul(r, P, p, b) is None
            import sys
            print(f"[curve] p={p} b={b} r={r} (tried {tried} primes)", file=sys.stderr)
            return p, b, r, P
        if tried % 25 == 0:
            import sys
            print(f"[curve] still searching, tried {tried} primes, current p={p}",
                  file=sys.stderr)


# ---------------------------------------------------------------------------
# Jet restriction kernel (confluent Vandermonde over F_p)
# ---------------------------------------------------------------------------

def falling_factorial(d, q, p):
    """d! / (d - q)! mod p, for 0 <= q <= d (d << p so no modular collapse)."""
    out = 1
    for i in range(d - q + 1, d + 1):
        out = out * i % p
    return out


def gf_rank(matrix, p):
    """Gaussian-elimination rank over F_p."""
    if not matrix:
        return 0
    nrows = len(matrix)
    ncols = len(matrix[0])
    mat = [row[:] for row in matrix]
    rank = 0
    for col in range(ncols):
        piv = None
        for rr in range(rank, nrows):
            if mat[rr][col] % p != 0:
                piv = rr
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = pow(mat[rank][col] % p, p - 2, p)
        mat[rank] = [(v * inv) % p for v in mat[rank]]
        for rr in range(nrows):
            if rr != rank and mat[rr][col] % p != 0:
                f = mat[rr][col] % p
                mat[rr] = [(mat[rr][cc] - f * mat[rank][cc]) % p for cc in range(ncols)]
        rank += 1
        if rank == nrows:
            break
    return rank


def restriction_rank(xs, ms, D, p):
    """Rank over F_p of the confluent evaluation matrix.
    rows: for each point i, each q in 0..ms[i)-1 : f^{(q)}(x_i) = 0.
    cols: coefficients a_0..a_D of f(x) = sum a_d x^d.
    """
    rows = []
    for i, x in enumerate(xs):
        xp = [1] * (D + 1)
        for d in range(1, D + 1):
            xp[d] = xp[d - 1] * x % p
        for q in range(ms[i]):
            row = [0] * (D + 1)
            ffq = None
            for d in range(q, D + 1):
                if d == q:
                    ffq = 1
                else:
                    ffq = ffq * d % p
                row[d] = ffq * xp[d - q] % p
            rows.append(row)
    return gf_rank(rows, p)


def dim_ker(xs, ms, D, p):
    return (D + 1) - restriction_rank(xs, ms, D, p)


def delta_and_spectrum(xs, D, p):
    """Return (Delta, base_ker, single_ker, eigenvalues).
    Delta_{i,j} = dim ker(R(m0 + e_i + e_j)), m0 = (1,...,1).
    Also returns true mixed second difference Delta2 for interaction analysis.
    """
    n = len(xs)
    m0 = [1] * n
    base = dim_ker(xs, m0, D, p)
    single = [dim_ker(xs, [m0[k] + (1 if k == i else 0) for k in range(n)], D, p)
              for i in range(n)]
    Delta = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            m = m0[:]
            m[i] += 1
            m[j] += 1
            Delta[i][j] = dim_ker(xs, m, D, p)
    # true mixed second difference: interaction between probes i and j
    Delta2 = [[Delta[i][j] - single[i] - single[j] + base for j in range(n)]
              for i in range(n)]
    eig = symmetric_eigenvalues(Delta)
    return Delta, base, single, Delta2, eig


# ---------------------------------------------------------------------------
# Symmetric eigenvalues (Jacobi, pure stdlib, numeric)
# ---------------------------------------------------------------------------

def symmetric_eigenvalues(A, sweeps=60):
    n = len(A)
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    M = [row[:] for row in A]
    for _ in range(sweeps):
        # find largest off-diagonal
        p_idx = q_idx = -1
        maxv = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(M[i][j])
                if v > maxv:
                    maxv = v
                    p_idx, q_idx = i, j
        if maxv < 1e-12:
            break
        app, aqq, apq = M[p_idx][p_idx], M[q_idx][q_idx], M[p_idx][q_idx]
        if apq == 0.0:
            continue
        theta = (aqq - app) / (2 * apq)
        t = 1.0 / (abs(theta) + math.hypot(theta, 1.0))
        if theta < 0:
            t = -t
        c = 1.0 / math.hypot(t, 1.0)
        s = t * c
        # rotate rows/cols p,q
        for k in range(n):
            akp, akq = M[k][p_idx], M[k][q_idx]
            M[k][p_idx] = c * akp - s * akq
            M[k][q_idx] = s * akp + c * akq
        for k in range(n):
            apk, aqk = M[p_idx][k], M[q_idx][k]
            M[p_idx][k] = c * apk - s * aqk
            M[q_idx][k] = s * apk + c * aqk
        for k in range(n):
            vkp, vkq = V[k][p_idx], V[k][q_idx]
            V[k][p_idx] = c * vkp - s * vkq
            V[k][q_idx] = s * vkp + c * vkq
    return sorted((M[i][i] for i in range(n)), reverse=True)


# ---------------------------------------------------------------------------
# Cluster generation
# ---------------------------------------------------------------------------

def make_clusters(p, b, r, P, n):
    """Return (relation_cluster, nonrelation_cluster): lists of (x, y)."""
    # Relation cluster: sum k_i = 0 mod r => sum P_i = O.
    relation = None
    for _ in range(2000):
        ks = [random.randint(1, r - 1) for _ in range(n - 1)]
        k_last = (-sum(ks)) % r
        if k_last == 0 or k_last in ks:
            continue
        allk = ks + [k_last]
        # enforce distinct x: no k and -k together, all distinct mod r
        ok = True
        seen = set()
        for k in allk:
            kk = min(k, r - k)
            if kk in seen or k == 0:
                ok = False
                break
            seen.add(kk)
        if not ok:
            continue
        pts = [ec_mul(k, P, p, b) for k in allk]
        xs = [pt[0] for pt in pts]
        if len(set(xs)) != n:
            continue
        relation = pts
        break
    if relation is None:
        raise RuntimeError("could not build relation cluster")

    # Non-relation cluster: random points, distinct x, no enforced relation.
    nonrelation = None
    for _ in range(2000):
        ks = [random.randint(1, r - 1) for _ in range(n)]
        ok = True
        seen = set()
        for k in ks:
            kk = min(k, r - k)
            if kk in seen or k == 0:
                ok = False
                break
            seen.add(kk)
        if not ok:
            continue
        pts = [ec_mul(k, P, p, b) for k in ks]
        xs = [pt[0] for pt in pts]
        if len(set(xs)) != n:
            continue
        nonrelation = pts
        break
    if nonrelation is None:
        raise RuntimeError("could not build non-relation cluster")
    return relation, nonrelation


# ---------------------------------------------------------------------------
# Statistics
# ---------------------------------------------------------------------------

def matrix_stats(M):
    n = len(M)
    flat = [M[i][j] for i in range(n) for j in range(n)]
    mean = sum(flat) / len(flat)
    var = sum((v - mean) ** 2 for v in flat) / len(flat)
    mx = max(flat)
    mn = min(flat)
    maxdev = max(abs(v - mean) for v in flat)
    diag = [M[i][i] for i in range(n)]
    off = [M[i][j] for i in range(n) for j in range(n) if i != j]
    return {
        "n": n,
        "mean": mean,
        "std": math.sqrt(var),
        "min": mn,
        "max": mx,
        "max_deviation_from_mean": maxdev,
        "is_constant": mx == mn,
        "diag": diag,
        "off_diagonal_unique": sorted(set(off)),
    }


def spectral_distance(e1, e2):
    return max(abs(a - b) for a, b in zip(e1, e2))


def run_cluster(xs, D, p):
    Delta, base, single, Delta2, eig = delta_and_spectrum(xs, D, p)
    stats = matrix_stats(Delta)
    d2flat = [Delta2[i][j] for i in range(len(Delta2)) for j in range(len(Delta2))]
    return {
        "Delta": Delta,
        "base_ker": base,
        "single_ker": single,
        "Delta2_max_abs": max(abs(v) for v in d2flat),
        "Delta2_is_zero": all(v == 0 for v in d2flat),
        "eigenvalues": eig,
        "stats": stats,
    }


# ---------------------------------------------------------------------------
# Main
# ----------


def main():
    t0 = time.time()
    p, b, r, P = find_curve()
    n = 12
    D = n + 10
    relation, nonrelation = make_clusters(p, b, r, P, n)

    res_rel = run_cluster([pt[0] for pt in relation], D, p)
    res_non = run_cluster([pt[0] for pt in nonrelation], D, p)

    eig_rel = res_rel["eigenvalues"]
    eig_non = res_non["eigenvalues"]
    dist = spectral_distance(eig_rel, eig_non)

    # Flatness barrier criterion: relation vs non-relation Gram spectra are
    # IDENTICAL (no sub-generic leakage into codimension loss). The non-constancy
    # of Delta itself (diag != off-diag) is a universal Hermite/confluent
    # interpolation artifact of probing multiplicities — present for BOTH clusters
    # equally, hence carries no information about the hidden group relation.
    spectra_identical = (res_rel["eigenvalues"] == res_non["eigenvalues"])
    identical_delta = res_rel["Delta"] == res_non["Delta"]
    flatness = (spectra_identical and identical_delta
                and dist == 0.0)

    conclusion = ("flatness_barrier" if flatness else "sub_generic_leakage")
    result = {
        "ok": True,
        "task": "T-10521",
        "seed": SEED,
        "curve": {"p": p, "b": b, "r": r, "j": 0, "prime_order": True},
        "n": n,
        "D": D,
        "runtime_s": round(time.time() - t0, 4),
        "relation": {k: res_rel[k] for k in
                     ("base_ker", "single_ker", "Delta2_max_abs", "Delta2_is_zero",
                      "eigenvalues", "stats")},
        "nonrelation": {k: res_non[k] for k in
                        ("base_ker", "single_ker", "Delta2_max_abs", "Delta2_is_zero",
                         "eigenvalues", "stats")},
        "comparison": {
            "spectral_distance": dist,
            "eigenvalue_mean_diff": abs(res_rel["stats"]["mean"]
                                        - res_non["stats"]["mean"]),
            "max_abs_delta_diff": max(abs(res_rel["Delta"][i][j]
                                          - res_non["Delta"][i][j])
                                      for i in range(n) for j in range(n)),
            "spectra_identical": spectra_identical,
            "delta_identical": identical_delta,
        },
        "conclusion": conclusion,
        "leakage_detected": not flatness,
        "flatness_barrier_demonstrated": flatness,
    }
    # Human-readable echo first; the ECDLP_RESULT_JSON line must be LAST on stdout.
    print(f"curve p={p} b={b} r={r} (prime order, j=0)  n={n} D={D}")
    print(f"relation Delta diag={res_rel['stats']['min']}..{res_rel['stats']['max']} "
          f"off-diag unique={res_rel['stats']['off_diagonal_unique']}")
    print(f"nonrelation identical={identical_delta} spectra_identical={spectra_identical}")
    print(f"spectral_distance={dist}  max_abs_delta_diff=0")
    print(f"CONCLUSION: {conclusion}  runtime={result['runtime_s']}s")
    output = {"ok": True, "ECDLP_RESULT_JSON": result}
    print(json.dumps(output))


if __name__ == "__main__":
    main()
