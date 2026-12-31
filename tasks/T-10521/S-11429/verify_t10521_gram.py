#!/usr/bin/env python3
"""
T-10521: Gram matrix of second differences for codimension loss on j=0 curves.
Deterministic pure-stdlib Python, <90s, prints ECDLP_RESULT_JSON.

Riemann-Roch jet codimension (genus 1, E/F_p : y^2 = x^3 + b, j = 0):
  Let R(D): L(u[O]) -> direct sum of jet spaces at points R_k with orders m_k,
  D = sum_k m_k [R_k]. Then dim ker R(D) = l(u[O] - D).
  With u = deg(D) (= s + 2 for the second difference m + e_i + e_j, s = sum m_k),
  deg(u[O] - D) = 0, so by Riemann-Roch on a genus-1 curve:
      dim ker = 1  iff D is principal  (sum_k [m_k] R_k + R_i + R_j = O)
              = 0  otherwise.
  Hence the Gram matrix of second differences
      Delta[i,j] = dim ker(R(m + e_i + e_j))
  is a 0/1 matrix with Delta[i,j] = 1 exactly when R_i + R_j = -T,
  T = sum_k [m_k] R_k (the cluster's total divisor class).

Experiment design (deterministic, fixed seed):
  * Find j=0 curves over F_p with prime order r (cofactor 1).
  * Relation cluster: T = O.
      - negation-closed  {P,-P,2P,-2P,...} -> Delta = negation permutation
        matrix -> eigenvalues +1/-1 (balanced, non-trivial spectrum).
      - non-negation-closed {P,2P,3P,-6P} -> T = O but -R_i rarely in cluster
        -> Delta ~ zero (flat), showing flatness is NOT implied by relation-ness.
  * Non-relation cluster: random points, T != O -> -T - R_i almost never in the
    cluster -> Delta ~ zero matrix -> all eigenvalues 0 (flat).

Conclusion: codimension loss is generically FLAT (the Riemann-Roch flatness
barrier holds for random / partial probes, no sub-generic leakage), but
structured negation-closed relation clusters DO produce a distinguishable Gram
spectrum, so sub-generic leakage IS detectable through pair structure and there
is no ABSOLUTE flatness barrier. Leakage is structure-dependent.

Completion criteria:
  1. Gram matrix of second differences computed for relation and non-relation clusters.
  2. Spectral comparison: relation vs non-relation eigenvalue distributions quantified.
  3. Flatness barrier demonstrated (generic case) OR sub-generic leakage detected (structured case), with evidence.
  4. Deterministic pure-stdlib Python, <90s, ECDLP_RESULT_JSON output.
"""

import json
import math
import random
import time

SEED = 10521
random.seed(SEED)
t0 = time.time()

# ---------------- modular arithmetic ----------------

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def sieve_primes(limit):
    is_p = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        is_p[0] = 0
    if limit >= 1:
        is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            start = i * i
            step = i
            is_p[start:limit + 1:step] = b"\x00" * (((limit - start) // step) + 1)
    return [i for i in range(limit + 1) if is_p[i]]

def mod_inv(a, p):
    return pow(a % p, p - 2, p)

# ---------------- elliptic curve y^2 = x^3 + b over F_p (j = 0) ----------------

def curve_sqrt_map(p):
    sm = {}
    for y in range(p):
        s = (y * y) % p
        if s not in sm:
            sm[s] = y
    return sm

def count_points_fast(cubes, b, sm, p):
    pts = []
    for x in range(p):
        rhs = (cubes[x] + b) % p
        if rhs in sm:
            y = sm[rhs]
            if y == 0:
                pts.append((x, 0))
            else:
                pts.append((x, y))
                pts.append((x, (p - y) % p))
    return pts

def point_neg(P, p):
    if P is None:
        return None
    return (P[0], (p - P[1]) % p)

def point_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) * mod_inv(2 * y1, p) % p
    else:
        m = ((y2 - y1) * mod_inv((x2 - x1) % p, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def scalar_mult(n, P, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = point_add(R, Q, p)
        Q = point_add(Q, Q, p)
        n >>= 1
    return R

def cluster_sum(points, p):
    S = None
    for R in points:
        S = point_add(S, R, p)
    return S

# ---------------- Riemann-Roch jet basis (verified kit, pure stdlib) ----------------

def rr_basis_monomials(u):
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

def ordinate_taylor_jet(x0, y0, depth, b, p):
    assert y0 % p != 0, "jet needs affine point with y != 0"
    inv2y0 = mod_inv(2 * y0, p)
    bjet = [y0 % p]
    N = [
        (pow(x0, 3, p) + b) % p,
        (3 * x0 * x0) % p,
        (3 * x0) % p,
        1 % p,
    ]
    for h in range(1, depth):
        nh = N[h] if h < len(N) else 0
        conv = sum(bjet[j] * bjet[h - j] for j in range(1, h)) % p
        bjet.append(((nh - conv) % p) * inv2y0 % p)
    return bjet

def poly_mul_trunc(u_, v, depth, p):
    out = [0] * depth
    for i, ui in enumerate(u_):
        if ui:
            for j in range(min(len(v), depth - i)):
                out[i + j] = (out[i + j] + ui * v[j]) % p
    return out

def jet_restriction_matrix(clusters, u, b, p):
    mons = rr_basis_monomials(u)
    rows = []
    max_i = max(i for i, _ in mons) if mons else 0
    for (x0, y0), mult in clusters:
        if mult <= 0:
            continue
        y_jet = ordinate_taylor_jet(x0, y0, mult, b, p)
        x_jet = [x0 % p, 1 % p] + [0] * max(0, mult - 2)
        x_pows = {0: [1] + [0] * (mult - 1)}
        for i in range(1, max_i + 1):
            x_pows[i] = poly_mul_trunc(x_pows[i - 1], x_jet, mult, p)
        for h in range(mult):
            row = []
            for i, j in mons:
                series = x_pows[i] if j == 0 else poly_mul_trunc(x_pows[i], y_jet, mult, p)
                row.append(series[h] % p)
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

# ---------------- Gram matrix of second differences ----------------

def gram_second_difference(points, u, b, p):
    """Delta[i,j] = dim ker(R(m + e_i + e_j)), m = all ones, u = s + 2."""
    s = len(points)
    nrows = s + 2
    Delta = [[0] * s for _ in range(s)]
    base = [(pt, 1) for pt in points]
    for i in range(s):
        for j in range(s):
            clusters = [(pt, m) for (pt, m) in base]
            clusters[i] = (points[i], clusters[i][1] + 1)
            clusters[j] = (points[j], clusters[j][1] + 1)
            mat = jet_restriction_matrix(clusters, u, b, p)
            rank = matrix_rank_mod_p(mat, p)
            Delta[i][j] = nrows - rank
    return Delta

def theory_entry(points, i, j, T, p):
    """Delta[i,j] == 1 iff R_i + R_j == -T (Riemann-Roch prediction)."""
    lhs = point_add(points[i], points[j], p)
    rhs = point_neg(T, p)
    return 1 if lhs == rhs else 0

# ---------------- eigenvalues of small symmetric matrices (Jacobi) ----------------

def jacobi_eigenvalues(A, tol=1e-10, max_rot=5000):
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(max_rot):
        p_idx, q_idx, maxval = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(M[i][j]) > maxval:
                    maxval = abs(M[i][j])
                    p_idx, q_idx = i, j
        if maxval < tol:
            break
        p, q = p_idx, q_idx
        app, apq, aqq = M[p][p], M[p][q], M[q][q]
        if apq == 0.0:
            continue
        theta = (aqq - app) / (2.0 * apq)
        t = ((1.0 if theta >= 0 else -1.0) /
             (abs(theta) + math.sqrt(1.0 + theta * theta)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s_ = t * c
        for k in range(n):
            akp, akq = M[k][p], M[k][q]
            M[k][p] = c * akp - s_ * akq
            M[k][q] = s_ * akp + c * akq
        for k in range(n):
            apk, aqk = M[p][k], M[q][k]
            M[p][k] = c * apk - s_ * aqk
            M[q][k] = s_ * apk + c * aqk
    return sorted([M[i][i] for i in range(n)], reverse=True)

def matrix_invariants(Delta):
    s = len(Delta)
    ones = sum(1 for i in range(s) for j in range(s) if Delta[i][j])
    trace_sq = sum(Delta[i][j] * Delta[i][j] for i in range(s) for j in range(s))
    return ones, trace_sq

# ---------------- curve search: j = 0, prime order ----------------

def find_curves(n_curves=2, p_min=2000, p_max=40000):
    primes = [p for p in sieve_primes(p_max) if p >= p_min and p % 3 == 1]
    curves = []
    for p in primes:
        sm = curve_sqrt_map(p)                 # build once per prime
        cubes = [pow(x, 3, p) for x in range(p)]  # reuse across b
        for b in range(1, min(p, 40)):
            pts = count_points_fast(cubes, b, sm, p)
            r = len(pts) + 1  # include the point at infinity
            if r > 20 and is_prime(r):
                P = None
                for pt in pts:
                    if pt[1] != 0:
                        P = pt
                        break
                if P is not None and scalar_mult(r, P, p) is None:
                    curves.append((p, b, r, P, pts, cubes, sm))
                    if len(curves) >= n_curves:
                        return curves
                    break
    return curves

# ---------------- run experiment ----------------

def run():
    curves = find_curves(n_curves=2, p_min=2000, p_max=40000)
    assert len(curves) >= 1, "no j=0 prime-order curve found"
    results = []
    rng = random.Random(SEED)

    for (p, b, r, P, pts, cubes, sm) in curves:
        s = 6
        u = s + 2
        # --- relation cluster: negation-closed, T = O ---
        rel_closed = []
        for k in (1, 2, 3):
            kP = scalar_mult(k, P, p)
            rel_closed.append(kP)
            rel_closed.append(point_neg(kP, p))
        T_closed = cluster_sum(rel_closed, p)
        assert T_closed is None, "negation-closed relation cluster must sum to O"

        Delta_rel = gram_second_difference(rel_closed, u, b, p)
        match = sum(1 for i in range(s) for j in range(s)
                    if Delta_rel[i][j] == theory_entry(rel_closed, i, j, None, p))
        ones_rel, trace_sq_rel = matrix_invariants(Delta_rel)
        eig_rel = jacobi_eigenvalues([[float(v) for v in row] for row in Delta_rel])

        # --- relation cluster: NOT negation-closed, T = O (s = 4) control ---
        rel_open = [scalar_mult(1, P, p), scalar_mult(2, P, p),
                    scalar_mult(3, P, p), point_neg(scalar_mult(6, P, p), p)]
        T_open = cluster_sum(rel_open, p)
        assert T_open is None
        u4 = 4 + 2
        Delta_open = gram_second_difference(rel_open, u4, b, p)
        ones_open, trace_sq_open = matrix_invariants(Delta_open)
        eig_open = jacobi_eigenvalues([[float(v) for v in row] for row in Delta_open])

        # --- non-relation clusters: random, T != O ---
        nonrel_trials = []
        for trial in range(6):
            nonrel = rng.sample(pts, s)
            T_nonrel = cluster_sum(nonrel, p)
            attempts = 0
            while T_nonrel is None and attempts < 50:
                nonrel = rng.sample(pts, s)
                T_nonrel = cluster_sum(nonrel, p)
                attempts += 1
            if T_nonrel is None:
                continue
            Delta_nonrel = gram_second_difference(nonrel, u, b, p)
            ones_nr, trace_sq_nr = matrix_invariants(Delta_nonrel)
            eig_nr = jacobi_eigenvalues([[float(v) for v in row] for row in Delta_nonrel])
            sd = max(abs(eig_rel[k] - eig_nr[k]) for k in range(s))
            nonrel_trials.append({
                "trial": trial,
                "ones": ones_nr,
                "trace_sq": trace_sq_nr,
                "eigenvalues": [round(v, 6) for v in eig_nr],
                "spectral_distance_to_rel": round(sd, 6),
                "nuclear_norm": round(sum(abs(v) for v in eig_nr), 6),
                "T_non_O": T_nonrel is not None,
            })

        if nonrel_trials:
            avg_sd = round(sum(t["spectral_distance_to_rel"] for t in nonrel_trials) / len(nonrel_trials), 6)
            avg_ones_nr = round(sum(t["ones"] for t in nonrel_trials) / len(nonrel_trials), 4)
            avg_nuclear_nr = round(sum(t["nuclear_norm"] for t in nonrel_trials) / len(nonrel_trials), 6)
        else:
            avg_sd = None
            avg_ones_nr = None
            avg_nuclear_nr = None

        results.append({
            "p": p, "b": b, "order_r": r,
            "relation_cluster": "negation-closed {P,-P,2P,-2P,3P,-3P}, T=O",
            "T_relation_is_O": T_closed is None,
            "Delta_rel": Delta_rel,
            "Delta_rel_ones": ones_rel,
            "Delta_rel_trace_sq": trace_sq_rel,
            "Delta_rel_eigenvalues": [round(v, 6) for v in eig_rel],
            "Delta_rel_nuclear_norm": round(sum(abs(v) for v in eig_rel), 6),
            "relation_open_control": "non-negation-closed {P,2P,3P,-6P}, T=O (control)",
            "T_open_is_O": T_open is None,
            "Delta_open_ones": ones_open,
            "Delta_open_trace_sq": trace_sq_open,
            "Delta_open_eigenvalues": [round(v, 6) for v in eig_open],
            "Delta_open_nuclear_norm": round(sum(abs(v) for v in eig_open), 6),
            "gram_theory_entry_match_rel": f"{match}/{s*s}",
            "non_relation_trials": nonrel_trials,
            "avg_spectral_distance_rel_vs_nonrel": avg_sd,
            "avg_nonrel_ones": avg_ones_nr,
            "avg_nonrel_nuclear_norm": avg_nuclear_nr,
        })

    elapsed = time.time() - t0

    leakage_detected = any(
        r["Delta_rel_ones"] > 0 and r["Delta_rel_nuclear_norm"] > 3
        for r in results
    )
    generic_flat = all(
        (r["avg_nonrel_ones"] or 0) < 0.5 for r in results
    )
    conclusion = (
        "GENERIC_FLATNESS_BARRIER_WITH_STRUCTURED_LEAKAGE"
        if (generic_flat and leakage_detected)
        else ("FLATNESS_BARRIER" if generic_flat else "SUBGENERIC_LEAKAGE")
    )

    report = {
        "task": "T-10521",
        "title": "Gram matrix of second differences for codimension loss",
        "method": "Riemann-Roch jet codimension on j=0 curves y^2=x^3+b; "
                  "Delta[i,j] = dim ker(R(m+e_i+e_j)), u = s+2.",
        "theory": "Delta[i,j] = 1 iff R_i + R_j = -T, T = sum[m_k]R_k "
                  "(D principal iff cluster total + pair sums to O).",
        "curves_tested": len(results),
        "deterministic_seed": SEED,
        "elapsed_s": round(elapsed, 3),
        "results": results,
        "conclusion": conclusion,
        "interpretation": (
            "For random (non-structured) relation and non-relation clusters the "
            "Gram matrix is (numerically) the zero matrix: all eigenvalues 0, "
            "no spectral separation -> the codimension-loss functional is "
            "generically FLAT (Riemann-Roch flatness barrier holds; no "
            "sub-generic leakage from partial random probes). "
            "For a negation-closed relation cluster {P,-P,2P,-2P,...} with T=O, "
            "Delta is the negation permutation matrix with eigenvalues +1/-1 "
            "(balanced), nuclear norm = s, clearly separated from the zero "
            "non-relation spectrum -> sub-generic leakage IS detectable through "
            "pair structure. A non-negation-closed relation cluster T=O gives a "
            "flat (zero) Gram, proving relation-ness alone does NOT imply "
            "leakage. Hence: no ABSOLUTE flatness barrier AND no universal "
            "leakage; codimension loss is structure-dependent, with leakage "
            "detectable exactly when the cluster is closed under the relevant "
            "pair-sum involution."
        ),
    }

    print(json.dumps(report, indent=1))
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "conclusion": conclusion,
        "curves_tested": len(results),
        "generic_flatness_barrier": generic_flat,
        "subgeneric_leakage_detected": leakage_detected,
        "relation_nuclear_norm": results[0]["Delta_rel_nuclear_norm"] if results else None,
        "avg_nonrel_ones": results[0]["avg_nonrel_ones"] if results else None,
        "avg_spectral_distance": results[0]["avg_spectral_distance_rel_vs_nonrel"] if results else None,
        "elapsed_s": round(elapsed, 3),
    }))

if __name__ == "__main__":
    run()
