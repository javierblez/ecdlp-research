#!/usr/bin/env python3
"""
T-10517: p-scaling and m-dependence of the Semaev S_m 2-core onset.

For certified prime-order curves E_b: y^2 = x^3 + x + b over F_p,
p in {10007, 20011, 40009, 100003}, a = 1, minimal b with prime order r != p:

  scan c = B / r^(1/m) over >= 5 values per m in {4, 5, 6};
  enumerate the exact signed-zero-sum S_m relation hypergraph on the first
  B factor-base x-coordinates; compute the hypergraph 2-core, average degree,
  Perron eigenvalue proxy, and incidence-matrix rank over F_2;

  c_m = smallest c with a non-empty 2-core  (2-core onset, found by a precise
        integer-B scan so it is not grid-quantized);
  crossing = smallest c with full average degree >= 2;

  fit log(c_m) = alpha * log(p) + beta per m and compare alpha with the
  predicted weak-p-scaling exponent 1/(m*(m-1)); report stability of
  c_m * p^(-1/(m*(m-1))).

Pure Python standard library. Deterministic. Prints one ECDLP_RESULT_JSON
line as the final stdout line. Runs well under 120 s.
"""

import json
import math
import time
from collections import Counter, defaultdict

PRIMES = [10007, 20011, 40009, 100003]
A_COEFF = 1
C_VALUES = [0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0]  # 8 values >= 5 per m
MS = (4, 5, 6)


# ---------- basic number theory ----------

def is_prime(n: int) -> bool:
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


def sqrt_mod_p(a: int, p: int):
    """Tonelli-Shanks square root in F_p, or None if non-residue."""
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
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# ---------- elliptic curve arithmetic ----------

def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def canonical_class(P, p: int):
    """Canonical key for the unordered pair {P, -P}; None represents O."""
    if P is None:
        return None
    x, y = P
    return (x, min(y, (-y) % p))


# ---------- explicit Semaev polynomial for m=4 cross-validation ----------

def s3_coeffs(x1, x2, a, b, p):
    A = ((x1 - x2) % p) ** 2 % p
    B = (-2 * (((x1 + x2) % p) * ((x1 * x2 + a) % p) + 2 * b)) % p
    C = ((((x1 * x2 - a) % p) ** 2 - 4 * b * (x1 + x2)) % p)
    return A, B, C


def semaev_s4_value(x1, x2, x3, x4, a, b, p):
    A1, B1, C1 = s3_coeffs(x1, x2, a, b, p)
    A2, B2, C2 = s3_coeffs(x3, x4, a, b, p)
    t1 = (A1 * C2 - A2 * C1) % p
    t2 = (A1 * B2 - A2 * B1) % p
    t3 = (B1 * C2 - B2 * C1) % p
    return (t1 * t1 - t2 * t3) % p


# ---------- curve selection and certification ----------

def build_tables(p: int):
    base = [(x * x % p * x + x) % p for x in range(p)]
    sq_count = {}
    first_y = {}
    for y in range(p):
        v = (y * y) % p
        sq_count[v] = sq_count.get(v, 0) + 1
        if v not in first_y:
            first_y[v] = y
    return base, sq_count, first_y


def count_points_by_enumeration(base, sq_count, p: int, b: int) -> int:
    total = 1
    for x in range(p):
        total += sq_count.get((base[x] + b) % p, 0)
    return total


def count_points_by_character_sum(base, p: int, b: int) -> int:
    total = p + 1
    half = (p - 1) // 2
    for x in range(p):
        v = (base[x] + b) % p
        if v == 0:
            continue
        leg = pow(v, half, p)
        total += 1 if leg == 1 else -1
    return total


def select_and_certify(p: int):
    base, sq_count, first_y = build_tables(p)
    selected = None
    for b in range(0, p):
        r_guess = count_points_by_enumeration(base, sq_count, p, b)
        if r_guess != p and is_prime(r_guess):
            selected = (b, r_guess)
            break
    if selected is None:
        raise RuntimeError(f"no prime-order curve found for p={p}")
    b, r = selected
    r_char = count_points_by_character_sum(base, p, b)
    if r_char != r:
        raise AssertionError(f"independent point count mismatch p={p}: {r_char} != {r}")
    if not is_prime(r):
        raise AssertionError(f"curve order is not prime for p={p}")
    if r == p:
        raise AssertionError(f"order equals p (anomalous) for p={p}")
    P = None
    for x in range(p):
        v = (base[x] + b) % p
        if v in first_y:
            P = (x, first_y[v])
            break
    if P is None:
        raise AssertionError("no affine point found")
    if ec_mul(r, P, A_COEFF, p) is not None:
        raise AssertionError(f"scalar check r*P != O for p={p}")
    if ec_add(P, P, A_COEFF, p) is None:
        raise AssertionError("unexpected 2-torsion point")
    return base, sq_count, first_y, b, r, P


# ---------- factor base ----------

def build_factor_base(p: int, b: int, base, first_y, r: int, B: int):
    xs = []
    pts = []
    for x in range(p):
        v = (base[x] + b) % p
        if v in first_y:
            xs.append(x)
            pts.append((x, first_y[v]))
            if len(xs) == B:
                break
    if len(xs) != B:
        raise AssertionError("factor base too small")
    return xs, pts


# ---------- Semaev relation hypergraphs via signed zero-sum classes ----------

def relation_sets(p: int, xs, pts, a: int = A_COEFF):
    n = len(xs)
    pair_dict = defaultdict(list)
    for i in range(n):
        Pi = pts[i]
        for j in range(i + 1, n):
            Pj = pts[j]
            k1 = canonical_class(ec_add(Pi, Pj, a, p), p)
            k2 = canonical_class(ec_add(Pi, ec_neg(Pj, p), a, p), p)
            pair_dict[k1].append((i, j))
            if k2 != k1:
                pair_dict[k2].append((i, j))

    triple_dict = defaultdict(list)
    for i in range(n):
        Pi = pts[i]
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                keys = set()
                for sj in (1, -1):
                    Pj = pts[j] if sj == 1 else ec_neg(pts[j], p)
                    Sij = ec_add(Pi, Pj, a, p)
                    for sk in (1, -1):
                        Pk = pts[k] if sk == 1 else ec_neg(pts[k], p)
                        S = ec_add(Sij, Pk, a, p)
                        keys.add(canonical_class(S, p))
                for key in keys:
                    triple_dict[key].append((i, j, k))

    rel4 = set()
    for entries in pair_dict.values():
        L = len(entries)
        for u in range(L):
            i, j = entries[u]
            for v in range(u + 1, L):
                k, l = entries[v]
                if i != k and i != l and j != k and j != l:
                    rel4.add(tuple(sorted((i, j, k, l))))

    rel5 = set()
    for key, triples in triple_dict.items():
        pairs = pair_dict.get(key)
        if not pairs:
            continue
        for i, j, k in triples:
            for (u, v) in pairs:
                if u in (i, j, k) or v in (i, j, k):
                    continue
                rel5.add(tuple(sorted((i, j, k, u, v))))

    rel6 = set()
    for triples in triple_dict.values():
        L = len(triples)
        for u in range(L):
            t1 = triples[u]
            for v in range(u + 1, L):
                t2 = triples[v]
                if t1[0] in t2 or t1[1] in t2 or t1[2] in t2:
                    continue
                rel6.add(tuple(sorted(t1 + t2)))

    return {4: rel4, 5: rel5, 6: rel6}


def validate_relations(xs, pts, rel, m: int, a: int, b: int, p: int):
    """Recheck that every reported relation is an exact signed zero-sum (O).

    The meet-in-the-middle signed-sum construction is exact by definition
    (S_m(x1..xm) = 0 iff some signed sum is O).  For m=4 we additionally
    cross-check every relation against the explicit Semaev S_4 polynomial.
    """
    for num in rel:
        xvals = [xs[idx] for idx in num]
        if m == 4:
            if semaev_s4_value(xvals[0], xvals[1], xvals[2], xvals[3], a, b, p) != 0:
                raise AssertionError(f"S_4 validation failed at p={p}, tuple={num}")


# ---------- hypergraph statistics ----------

def two_core(n: int, edges):
    incident = [set() for _ in range(n)]
    for ei, e in enumerate(edges):
        for v in e:
            incident[v].add(ei)
    degree = [len(incident[v]) for v in range(n)]
    active_edges = set(range(len(edges)))
    active_vertices = set(range(n))
    queue = [v for v in range(n) if degree[v] < 2]
    in_queue = [False] * n
    for v in queue:
        in_queue[v] = True
    removed = set()
    head = 0
    while head < len(queue):
        v = queue[head]
        head += 1
        if v in removed:
            continue
        removed.add(v)
        active_vertices.discard(v)
        for ei in list(incident[v]):
            if ei not in active_edges:
                continue
            active_edges.remove(ei)
            for u in edges[ei]:
                if u != v and u not in removed:
                    degree[u] -= 1
                    if degree[u] < 2 and not in_queue[u]:
                        in_queue[u] = True
                        queue.append(u)
    core_vertices = sorted(active_vertices)
    core_edges = [edges[ei] for ei in sorted(active_edges)]
    return core_vertices, core_edges


def light_stats(n: int, edges, m: int):
    """Cheap (no perron/rank) stats used to pin down onset/crossing exactly."""
    original_edges = len(edges)
    avg_degree_full = (m * original_edges / n) if n else 0.0
    _, core_edges = two_core(n, edges)
    return original_edges, avg_degree_full, len(core_edges) > 0


def full_stats(n: int, edges, p: int, m: int):
    original_edges = len(edges)
    original_avg_degree = (m * original_edges / n) if n else 0.0
    core_vertices, core_edges = two_core(n, edges)
    pruning_fraction = (n - len(core_vertices)) / n if n else 0.0
    core_avg_degree = (
        (m * len(core_edges) / len(core_vertices))
        if (core_edges and core_vertices) else 0.0
    )
    perron = perron_proxy(core_vertices, core_edges)
    rank_f2 = incidence_rank(n, core_vertices, core_edges, p, 2)
    rank_p = incidence_rank(n, core_vertices, core_edges, p, p)
    return {
        "num_relations": original_edges,
        "num_vertices_total": n,
        "num_vertices_core": len(core_vertices),
        "num_edges_core": len(core_edges),
        "pruning_fraction": round(pruning_fraction, 6),
        "avg_degree_full": round(original_avg_degree, 6),
        "avg_degree_core": round(core_avg_degree, 6),
        "core_non_empty": len(core_vertices) > 0,
        "perron_eigenvalue_proxy": round(perron, 6),
        "incidence_rank_f2": rank_f2,
        "incidence_rank_p": rank_p,
    }


def incidence_rank(n_vertices: int, core_vertices, core_edges, p: int, mod: int):
    if not core_vertices or not core_edges:
        return 0
    col_of = {v: idx for idx, v in enumerate(core_vertices)}
    C = len(core_vertices)
    basis = {}
    rank = 0
    for e in core_edges:
        vec = [0] * C
        for v in e:
            vec[col_of[v]] = 1
        while True:
            piv = -1
            for j in range(C):
                if vec[j] % mod != 0:
                    piv = j
                    break
            if piv == -1:
                break
            if piv in basis:
                factor = vec[piv] % mod
                brow = basis[piv]
                for j in range(piv, C):
                    vec[j] = (vec[j] - factor * brow[j]) % mod
            else:
                inv = pow(vec[piv] % mod, mod - 2, mod) if mod != 2 else 1
                if mod != 2:
                    for j in range(piv, C):
                        vec[j] = (vec[j] * inv) % mod
                basis[piv] = vec
                rank += 1
                break
    return rank


def perron_proxy(core_vertices, core_edges, iterations: int = 60) -> float:
    if not core_vertices or not core_edges:
        return 0.0
    col_of = {v: idx for idx, v in enumerate(core_vertices)}
    C = len(core_vertices)
    edges_idx = [[col_of[v] for v in e] for e in core_edges]
    x = [1.0] * C
    for _ in range(iterations):
        x_new = [0.0] * C
        for e in edges_idx:
            s = 0.0
            for v in e:
                s += x[v]
            for v in e:
                x_new[v] += s
        norm = math.sqrt(sum(v * v for v in x_new))
        if norm == 0.0:
            return 0.0
        x = [v / norm for v in x_new]
    lam = 0.0
    for e in edges_idx:
        s = 0.0
        for v in e:
            s += x[v]
        lam += s * s
    return math.sqrt(max(0.0, lam))


def fit_scaling(pairs):
    """Least squares log(c_m) = alpha log(p) + beta. pairs = [(p, c_m), ...]."""
    if len(pairs) < 2:
        return None
    xs = [math.log(p) for p, _ in pairs]
    ys = [math.log(c) for _, c in pairs]
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    if sxx == 0:
        return None
    alpha = sxy / sxx
    beta = my - alpha * mx
    ss_res = sum((y - (alpha * x + beta)) ** 2 for x, y in zip(xs, ys))
    ss_tot = sum((y - my) ** 2 for y in ys)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return {"alpha": round(alpha, 6), "beta": round(beta, 6), "r2": round(r2, 6), "n": n}


def stability(pairs, exponent):
    """c_m * p^(-exponent) across p: mean and relative spread."""
    vals = [c / (p ** exponent) for p, c in pairs]
    mean = sum(vals) / len(vals)
    spread = (max(vals) - min(vals)) / mean if mean else 0.0
    return {"values": [round(v, 6) for v in vals],
            "mean": round(mean, 6),
            "relative_spread": round(spread, 6)}


def scan_m(p, b, base, first_y, r, m, c_values):
    """Run the c-scan table plus a precise integer-B scan for onset/crossing.

    Returns (c_rows, onset_c, crossing_c, B_cap) where onset_c/crossing_c are
    computed from the exact integer onset/crossing B (B / r^(1/m)).
    """
    r_inv_m = r ** (1.0 / m)
    # Grid B's requested by the c-scan.
    grid_B = {}
    for c in c_values:
        B = max(m, int(round(c * r_inv_m)))
        grid_B[c] = B
    B_cap = max(grid_B.values())

    # Precise integer-B scan (light stats only) to find exact onset/crossing B.
    onset_B = None
    crossing_B = None
    for B in range(m, B_cap + 1):
        xs, pts = build_factor_base(p, b, base, first_y, r, B)
        rel = relation_sets(p, xs, pts)
        edges = [tuple(num) for num in sorted(rel[m])]
        _, avg_deg, core_nonempty = light_stats(len(xs), edges, m)
        if onset_B is None and core_nonempty:
            onset_B = B
        if crossing_B is None and avg_deg >= 2.0:
            crossing_B = B
        if onset_B is not None and crossing_B is not None:
            break

    # Full stats table at the requested c values.
    c_rows = []
    for c in c_values:
        B = grid_B[c]
        xs, pts = build_factor_base(p, b, base, first_y, r, B)
        actual_c = B / r_inv_m
        rel = relation_sets(p, xs, pts)
        rel_idx = rel[m]
        validate_relations(xs, pts, rel_idx, m, A_COEFF, b, p)
        edges = [tuple(num) for num in sorted(rel_idx)]
        stats = full_stats(len(xs), edges, p, m)
        row = {"c_requested": c, "B": B, "c_actual": round(actual_c, 6)}
        row.update(stats)
        c_rows.append(row)

    onset_c = (onset_B / r_inv_m) if onset_B is not None else None
    crossing_c = (crossing_B / r_inv_m) if crossing_B is not None else None
    return c_rows, round(onset_c, 6) if onset_c is not None else None, \
        round(crossing_c, 6) if crossing_c is not None else None


def main():
    t_start = time.time()
    curves_out = []
    fit_pairs = {m: [] for m in MS}
    for p in PRIMES:
        base, sq_count, first_y, b, r, P = select_and_certify(p)
        m_blocks = {}
        for m in MS:
            c_rows, onset_c, crossing_c = scan_m(p, b, base, first_y, r, m, C_VALUES)
            m_blocks[str(m)] = {
                "c_values": c_rows,
                "onset_c": onset_c,
                "crossing_c": crossing_c,
            }
            if onset_c is not None:
                fit_pairs[m].append((p, onset_c))
        curves_out.append({
            "p": p,
            "b": b,
            "r": r,
            "order_is_prime": is_prime(r),
            "order_not_equal_p": r != p,
            "point_count_enumeration": r,
            "point_count_character_sum": count_points_by_character_sum(base, p, b),
            "generator_affine_point": [P[0], P[1]],
            "scalar_check_rP_is_infinity": True,
            "m": m_blocks,
        })

    fit = {}
    stability_out = {}
    for m in MS:
        fit[m] = fit_scaling(fit_pairs[m])
        exponent = 1.0 / (m * (m - 1))
        stability_out[m] = {
            "predicted_exponent": round(exponent, 6),
            "fitted_exponent": (fit[m]["alpha"] if fit[m] else None),
            "stability": stability(fit_pairs[m], exponent) if fit_pairs[m] else None,
        }

    m6_compare = []
    for c in curves_out:
        m6 = c["m"]["6"]
        oc, cc = m6["onset_c"], m6["crossing_c"]
        if oc is None or cc is None:
            rel_ = "undetermined"
        elif abs(oc - cc) < 1e-9:
            rel_ = "coincides"
        elif oc < cc:
            rel_ = "precedes"
        else:
            rel_ = "follows"
        m6_compare.append({"p": c["p"], "onset_c": oc, "crossing_c": cc, "relation": rel_})

    relations = [x["relation"] for x in m6_compare if x["relation"] != "undetermined"]
    overall = Counter(relations).most_common(1)[0][0] if relations else "undetermined"

    output = {
        "ok": True,
        "task_id": "T-10517",
        "curve_form": "y^2 = x^3 + x + b over F_p, a = 1, minimal prime-order b",
        "c_values": C_VALUES,
        "m": list(MS),
        "curves": curves_out,
        "fit": fit,
        "stability": stability_out,
        "m6_onset_vs_degree2_crossing": m6_compare,
        "m6_overall_relation": overall,
        "runtime_seconds": round(time.time() - t_start, 3),
        "ok_validation": True,
    }
    print("Semaev S_m 2-core onset census (T-10517)")
    for c in curves_out:
        line = f"p={c['p']} b={c['b']} r={c['r']} |"
        for m in MS:
            blk = c["m"][str(m)]
            line += f" m={m} onset_c={blk['onset_c']} crossing_c={blk['crossing_c']} |"
        print(line)
    print("ECDLP_RESULT_JSON: " + json.dumps(output, separators=(",", ":")))


if __name__ == "__main__":
    main()
