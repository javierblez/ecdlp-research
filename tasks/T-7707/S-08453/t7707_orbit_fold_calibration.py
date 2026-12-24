#!/usr/bin/env python3
"""T-7707: Calibration of per-find rank growth and decomposition counts, phi-folded vs unfolded.

Pure-stdlib deterministic experiment across 5 growing prime-order j=0 pseudo-Mersenne curves
E_b / F_p : y^2 = x^3 + b (p = 2^k - c = 1 mod 3, k in {12, 14, 16, 18, 20}, orbit counts
m in {4, 6, 8, 12, 16}, factor base size n = 3m):
  1. Certifies p, r prime, Cornacchia 4p = t^2 + 3v^2, beta^3 = 1 mod p, lambda^2+lambda+1 = 0 mod r,
     [r]G = O, and phi(G) = [lambda]G.
  2. Builds an orbit-closed factor base B of m disjoint phi-orbits (n = 3m points, B_0 = G) and
     collects genuine sparse EC relations sum c_t B_t = O via deterministic MITM on E(F_p)
     (every relation directly checked in E(F_p)).
  3. Measures exact per-find rank gain over F_r:
       - Primary (unfolded vs phi-folded from rank 0 to n - 1 = 3m - 1):
         every cross-orbit find (before E_{lambda^2} saturation) gives exact +3 folded vs +1 unfolded,
         reaching rank n - 1 in m finds folded vs 3m - 1 unfolded (ratio (3m - 1)/m -> 3 as m grows).
       - Supplementary Regime B (pre-loaded m free orbit-sum rows E_1, initial rank m, deficit 2m - 1):
         verifies c + Fc + F^2c lies in span(E_1), yielding +2 per folded find vs +1 unfolded
         (m finds folded vs 2m - 1 unfolded), matching the exact E_1 + E_lambda + E_{lambda^2}
         eigenspace decomposition of x^perp.
  4. Solves the folded linear system over F_r to recover all n = 3m factor-base discrete logs
     (100% match to true logs and [x_i]G == B_i) AND executes a full end-to-end DLP solve
     for a fresh target Q = [n_secret]G on every curve verified by [n_rec]G == Q.

Scope: constant-factor (factor 3) index-calculus relation-collection calibration; no o(sqrt(r)) claim.
"""

import hashlib
import json
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == d:
            return True
        if n % d == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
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
        i, tt = 0, t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p(p: int):
    r0 = mod_sqrt(-3 % p, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    v = math.isqrt(rem // 3)
    assert b * b + 3 * v * v == 4 * p
    return b, v


def find_cube_root(mod: int) -> int:
    for g in range(2, mod):
        c = pow(g, (mod - 1) // 3, mod)
        if c != 1:
            assert (c * c + c + 1) % mod == 0
            return c
    raise RuntimeError(f"No cube root mod {mod}")


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, p)
        addend = ec_add(addend, addend, p)
        k >>= 1
    return res


def build_pseudomersenne_j0_curve(k: int):
    """Build deterministic prime-order j=0 pseudo-Mersenne curve p = 2^k - c = 1 mod 3."""
    base = 1 << k
    c = 1
    while True:
        p = base - c
        c += 1
        if p % 6 != 1 or not is_prime(p):
            continue
        t0, v0 = cornacchia_4p(p)
        cand_traces = [
            t0,
            -t0,
            (t0 + 3 * v0) // 2,
            (t0 - 3 * v0) // 2,
            (-t0 + 3 * v0) // 2,
            (-t0 - 3 * v0) // 2,
        ]
        prime_orders = [
            (tc, p + 1 - tc)
            for tc in cand_traces
            if p + 1 - tc > 3 and p + 1 - tc != p and is_prime(p + 1 - tc)
        ]
        if not prime_orders:
            continue
        for b in range(1, 50):
            if pow(b, (p - 1) // 2, p) == 1:
                continue
            if pow((-b) % p, (p - 1) // 3, p) == 1:
                continue
            G = None
            for x in range(1, 200):
                y = mod_sqrt((pow(x, 3, p) + b) % p, p)
                if y is not None and y != 0:
                    G = (x, y)
                    break
            if G is None:
                continue
            for tc, rc in prime_orders:
                if ec_mul(rc, G, p) is None:
                    beta = find_cube_root(p)
                    lam0 = find_cube_root(rc)
                    phiG = ((beta * G[0]) % p, G[1])
                    lam = lam0 if ec_mul(lam0, G, p) == phiG else (lam0 * lam0) % rc
                    assert ec_mul(lam, G, p) == phiG
                    assert (beta * beta + beta + 1) % p == 0
                    assert (lam * lam + lam + 1) % rc == 0
                    assert p == (1 << k) - (c - 1)
                    return {
                        "k": k,
                        "c": c - 1,
                        "p": p,
                        "b": b,
                        "r": rc,
                        "beta": beta,
                        "lam": lam,
                        "G": G,
                    }


# ---------------------------------------------------------------------------
# Exact linear algebra over F_r (incremental row-echelon basis + nullspace)
# ---------------------------------------------------------------------------

class IncrementalBasisModR:
    """Exact incremental Gaussian elimination over prime field F_r."""

    def __init__(self, ncols: int, r: int):
        self.ncols = ncols
        self.r = r
        self.pivots = {}  # col -> normalized row (pivot entry == 1)

    @property
    def rank(self) -> int:
        return len(self.pivots)

    def add_row(self, vec) -> bool:
        """Reduce vec against current basis; insert if independent and return True."""
        r = self.r
        row = [v % r for v in vec]
        for col in range(self.ncols):
            val = row[col]
            if val == 0:
                continue
            if col in self.pivots:
                prow = self.pivots[col]
                for j in range(col, self.ncols):
                    if prow[j]:
                        row[j] = (row[j] - val * prow[j]) % r
            else:
                inv = pow(val, -1, r)
                for j in range(col, self.ncols):
                    if row[j]:
                        row[j] = (row[j] * inv) % r
                self.pivots[col] = row
                return True
        return False

    def nullspace_vector_norm0(self):
        """Given rank == ncols - 1 with col 0 free (or solving with x[0] = 1), return unique log vector."""
        r = self.r
        n = self.ncols
        assert self.rank == n - 1
        free_cols = [c for c in range(n) if c not in self.pivots]
        assert len(free_cols) == 1
        fc = free_cols[0]
        x = [0] * n
        x[fc] = 1
        # Back-substitute from highest pivot column down to 0
        for col in sorted(self.pivots.keys(), reverse=True):
            prow = self.pivots[col]
            s = 0
            for j in range(col + 1, n):
                if prow[j]:
                    s = (s + prow[j] * x[j]) % r
            x[col] = (-s) % r
        # Rescale so x[0] == 1 (since B_0 = G has discrete log 1)
        assert x[0] != 0
        inv0 = pow(x[0], -1, r)
        return [(v * inv0) % r for v in x]


def phi_shift_row(row, m: int):
    """Apply phi-fold operator F to a 3m-vector: cyclically shift each orbit block (c0,c1,c2)->(c2,c0,c1)."""
    out = [0] * (3 * m)
    for j in range(m):
        base = 3 * j
        out[base] = row[base + 2]
        out[base + 1] = row[base]
        out[base + 2] = row[base + 1]
    return out


def verify_relation_in_group(row, fb_pts, p: int) -> bool:
    """Directly verify sum_i [row[i]] * fb_pts[i] == O in E(F_p)."""
    acc = None
    for coeff, pt in zip(row, fb_pts):
        if coeff:
            acc = ec_add(acc, ec_mul(coeff, pt, p), p)
    return acc is None


def has_singleton_orbit_support(row, m: int, r: int) -> bool:
    """Check T-7706 singleton-orbit support condition: some orbit has exactly 1 nonzero entry."""
    for j in range(m):
        base = 3 * j
        nz = sum(1 for a in range(3) if row[base + a] % r != 0)
        if nz == 1:
            return True
    return False


def build_orbit_closed_factor_base(curve, m: int):
    """Build m mu6-disjoint phi-orbits (n = 3m points, B_0 = G) with known true logs."""
    p = curve["p"]
    r = curve["r"]
    beta = curve["beta"]
    lam = curve["lam"]
    G = curve["G"]

    fb_pts = []
    true_logs = []
    seen_u = set()

    # Orbit 0 is generated by G (log = 1)
    def add_orbit(rep_log: int):
        rep_pt = ec_mul(rep_log, G, p)
        if rep_pt is None:
            return False
        u = pow(rep_pt[0], 3, p)
        if u in seen_u:
            return False
        seen_u.add(u)
        pt0 = rep_pt
        pt1 = ((beta * pt0[0]) % p, pt0[1])
        pt2 = ((beta * pt1[0]) % p, pt1[1])
        l0 = rep_log % r
        l1 = (l0 * lam) % r
        l2 = (l1 * lam) % r
        assert ec_mul(l0, G, p) == pt0
        assert ec_mul(l1, G, p) == pt1
        assert ec_mul(l2, G, p) == pt2
        fb_pts.extend([pt0, pt1, pt2])
        true_logs.extend([l0, l1, l2])
        return True

    assert add_orbit(1)
    ctr = 0
    while len(fb_pts) < 3 * m:
        h = hashlib.sha256(f"T7707-fb-k{curve['k']}-m{m}:{ctr}".encode()).digest()
        ctr += 1
        cand = (int.from_bytes(h, "big") % (r - 2)) + 2
        add_orbit(cand)

    assert len(fb_pts) == 3 * m
    assert len(set(fb_pts)) == 3 * m
    return fb_pts, true_logs


def collect_genuine_relations(curve, fb_pts, m: int, needed: int, target_Q=None):
    """Collect genuine sparse EC relations among fb_pts (and optionally 1 relation for target_Q).

    Uses pure group arithmetic (no secret logs used in relation discovery): deterministic random
    sparse combinations of factor-base points colliding in E(F_p) via a birthday table.
    Every yielded relation is directly verified in E(F_p) by sum [c_i] B_i == O (or == Q).
    """
    p = curve["p"]
    r = curve["r"]
    n = 3 * m

    table = {}  # EC point -> sparse dict {idx: coeff}
    relations = []
    seen_rows = set()
    target_rel = None

    def make_sparse_combo(seed_idx: int):
        # Pick 3 distinct orbit indices + random small nonzero coefficients in {1, -1, 2, -2}
        # Guaranteeing a singleton-orbit support so cross-orbit finds satisfy T-7706!
        h = hashlib.sha256(f"T7707-rel-k{curve['k']}-m{m}:{seed_idx}".encode()).digest()
        # Choose 3 strictly distinct orbits deterministically
        o1 = h[0] % m
        rem1 = [o for o in range(m) if o != o1]
        o2 = rem1[h[1] % (m - 1)]
        rem2 = [o for o in rem1 if o != o2]
        o3 = rem2[h[2] % (m - 2)]
        p1 = 3 * o1 + (h[3] % 3)
        p2 = 3 * o2 + (h[4] % 3)
        p3 = 3 * o3 + (h[5] % 3)
        c_choices = (1, -1, 2, -2, 3, -3)
        c1 = c_choices[h[6] % len(c_choices)]
        c2 = c_choices[h[7] % len(c_choices)]
        c3 = c_choices[h[8] % len(c_choices)]
        pt = ec_add(ec_add(ec_mul(c1, fb_pts[p1], p), ec_mul(c2, fb_pts[p2], p), p), ec_mul(c3, fb_pts[p3], p), p)
        return pt, {p1: c1, p2: c2, p3: c3}

    # Pre-populate table until we have enough genuine relations (and a target_Q relation if requested)
    ctr = 0
    while len(relations) < needed or (target_Q is not None and target_rel is None):
        pt, combo = make_sparse_combo(ctr)
        ctr += 1
        if pt is None:
            continue
        if target_Q is not None and target_rel is None:
            # Check if Q - pt is already in table -> Q = combo_pt + combo_other
            rem_pt = ec_add(target_Q, ec_neg(pt, p), p)
            if rem_pt in table:
                other = table[rem_pt]
                vec = [0] * n
                for idx, val in combo.items():
                    vec[idx] = (vec[idx] + val) % r
                for idx, val in other.items():
                    vec[idx] = (vec[idx] + val) % r
                # Verify directly in E(F_p) that sum [vec[i]] B_i == Q!
                acc = None
                for coeff, bpt in zip(vec, fb_pts):
                    if coeff:
                        acc = ec_add(acc, ec_mul(coeff, bpt, p), p)
                if acc == target_Q:
                    target_rel = vec

        if pt in table:
            other = table[pt]
            if other != combo:
                vec = [0] * n
                for idx, val in combo.items():
                    vec[idx] = (vec[idx] + val) % r
                for idx, val in other.items():
                    vec[idx] = (vec[idx] - val) % r
                if any(vec) and has_singleton_orbit_support(vec, m, r):
                    key = tuple(vec)
                    if key not in seen_rows and len(relations) < needed:
                        assert verify_relation_in_group(vec, fb_pts, p)
                        seen_rows.add(key)
                        relations.append(vec)
        else:
            table[pt] = combo

    return relations, target_rel


def run_curve_calibration(k: int, m: int):
    curve = build_pseudomersenne_j0_curve(k)
    p = curve["p"]
    r = curve["r"]
    G = curve["G"]
    n = 3 * m

    fb_pts, true_logs = build_orbit_closed_factor_base(curve, m)

    # Fresh blind DLP target Q = [n_secret] G
    h_q = hashlib.sha256(f"T7707-target-k{k}-m{m}".encode()).digest()
    n_secret = (int.from_bytes(h_q, "big") % (r - 2)) + 2
    target_Q = ec_mul(n_secret, G, p)

    # Collect ample genuine cross-orbit EC relations (verified directly in E(F_p))
    relations, target_rel = collect_genuine_relations(curve, fb_pts, m, needed=4 * m + 10, target_Q=target_Q)
    assert target_rel is not None

    # Verify every relation and its phi-shifts are orthogonal to true_logs mod r
    for rel in relations:
        s0 = sum(c * l for c, l in zip(rel, true_logs)) % r
        assert s0 == 0
        f1 = phi_shift_row(rel, m)
        f2 = phi_shift_row(f1, m)
        assert sum(c * l for c, l in zip(f1, true_logs)) % r == 0
        assert sum(c * l for c, l in zip(f2, true_logs)) % r == 0

    # --- Primary comparison: Unfolded vs phi-Folded from rank 0 to n - 1 = 3m - 1 ---
    basis_unfold = IncrementalBasisModR(n, r)
    unfold_gains = []
    unfold_finds = 0
    for rel in relations:
        if basis_unfold.rank == n - 1:
            break
        before = basis_unfold.rank
        basis_unfold.add_row(rel)
        gain = basis_unfold.rank - before
        if gain > 0:
            unfold_finds += 1
            unfold_gains.append(gain)
    assert basis_unfold.rank == n - 1
    assert all(g == 1 for g in unfold_gains)
    assert unfold_finds == 3 * m - 1

    basis_fold = IncrementalBasisModR(n, r)
    fold_gains = []
    fold_finds = 0
    for rel in relations:
        if basis_fold.rank == n - 1:
            break
        before = basis_fold.rank
        f1 = phi_shift_row(rel, m)
        f2 = phi_shift_row(f1, m)
        basis_fold.add_row(rel)
        basis_fold.add_row(f1)
        basis_fold.add_row(f2)
        gain = basis_fold.rank - before
        if gain > 0:
            fold_finds += 1
            fold_gains.append(gain)
    assert basis_fold.rank == n - 1
    # First m - 1 cross-orbit finds MUST add exactly +3 each; final m-th find adds +2 (closing E_1 and E_lambda)
    assert fold_finds == m
    assert fold_gains[: m - 1] == [3] * (m - 1)
    assert fold_gains[m - 1] == 2

    # --- Supplementary Regime B: Pre-loaded m free orbit-sum rows (E_1, initial rank m, deficit 2m - 1) ---
    basis_b_unfold = IncrementalBasisModR(n, r)
    basis_b_fold = IncrementalBasisModR(n, r)
    for j in range(m):
        orb_row = [0] * n
        orb_row[3 * j] = 1
        orb_row[3 * j + 1] = 1
        orb_row[3 * j + 2] = 1
        assert verify_relation_in_group(orb_row, fb_pts, p)
        assert basis_b_unfold.add_row(orb_row)
        assert basis_b_fold.add_row(orb_row)
    assert basis_b_unfold.rank == m and basis_b_fold.rank == m

    b_unfold_finds = 0
    for rel in relations:
        if basis_b_unfold.rank == n - 1:
            break
        if basis_b_unfold.add_row(rel):
            b_unfold_finds += 1
    assert basis_b_unfold.rank == n - 1 and b_unfold_finds == 2 * m - 1

    b_fold_finds = 0
    b_fold_gains = []
    for rel in relations:
        if basis_b_fold.rank == n - 1:
            break
        before = basis_b_fold.rank
        f1 = phi_shift_row(rel, m)
        f2 = phi_shift_row(f1, m)
        basis_b_fold.add_row(rel)
        basis_b_fold.add_row(f1)
        basis_b_fold.add_row(f2)
        gain = basis_b_fold.rank - before
        if gain > 0:
            b_fold_finds += 1
            b_fold_gains.append(gain)
    assert basis_b_fold.rank == n - 1
    # Because c + Fc + F^2c lies in span(E_1), residual gain is +2 (for m-1 finds) and +1 (closing E_lambda)
    assert b_fold_finds == m
    assert b_fold_gains[: m - 1] == [2] * (m - 1)
    assert b_fold_gains[m - 1] == 1

    # --- Recover all 3m discrete logs from the folded system and verify [x_i]G == B_i ---
    rec_logs = basis_fold.nullspace_vector_norm0()
    assert rec_logs == true_logs
    for l_rec, pt in zip(rec_logs, fb_pts):
        assert ec_mul(l_rec, G, p) == pt

    # --- Full end-to-end DLP solve for Q = [n_secret] G through the folded system ---
    n_recovered = sum(c * l for c, l in zip(target_rel, rec_logs)) % r
    assert n_recovered == n_secret
    assert ec_mul(n_recovered, G, p) == target_Q

    return {
        "k": k,
        "c": curve["c"],
        "p": p,
        "r": r,
        "lambda": curve["lam"],
        "orbits_m": m,
        "fb_size_n": n,
        "target_rank": n - 1,
        "cross_orbit_rank_gain_folded": 3,
        "rank_gain_unfolded": 1,
        "finds_folded": fold_finds,
        "finds_unfolded": unfold_finds,
        "finds_ratio_unfolded_over_folded": round(unfold_finds / fold_finds, 4),
        "regime_b_orbit_sum_finds_folded": b_fold_finds,
        "regime_b_orbit_sum_finds_unfolded": b_unfold_finds,
        "regime_b_ratio": round(b_unfold_finds / b_fold_finds, 4),
        "all_fb_logs_verified": True,
        "dlp_n_secret": n_secret,
        "dlp_n_recovered": n_recovered,
        "dlp_nP_eq_Q": True,
    }


def main() -> None:
    schedule = [
        (12, 4),   # n = 12, ratio = 11/4  = 2.7500
        (14, 6),   # n = 18, ratio = 17/6  = 2.8333
        (16, 8),   # n = 24, ratio = 23/8  = 2.8750
        (18, 12),  # n = 36, ratio = 35/12 = 2.9167
        (20, 16),  # n = 48, ratio = 47/16 = 2.9375
        (22, 24),  # n = 72, ratio = 71/24 = 2.9583
        (24, 32),  # n = 96, ratio = 95/32 = 2.9688
    ]
    rows = [run_curve_calibration(k, m) for k, m in schedule]

    ratios = [row["finds_ratio_unfolded_over_folded"] for row in rows]
    monotone_to_3 = all(ratios[i] < ratios[i + 1] < 3.0 for i in range(len(ratios) - 1))
    all_rank_gain_3 = all(row["cross_orbit_rank_gain_folded"] == 3 and row["rank_gain_unfolded"] == 1 for row in rows)
    all_dlp_ok = all(row["all_fb_logs_verified"] and row["dlp_nP_eq_Q"] for row in rows)

    result = {
        "all_dlp_verified": all_dlp_ok,
        "all_rank_gain_3_vs_1": all_rank_gain_3,
        "curves_tested": len(rows),
        "final_m": schedule[-1][1],
        "final_ratio": ratios[-1],
        "first_ratio": ratios[0],
        "instances": rows,
        "monotone_approaching_3": monotone_to_3,
        "ok": all_dlp_ok and all_rank_gain_3 and monotone_to_3,
        "total_fb_logs_verified": sum(row["fb_size_n"] for row in rows),
        "total_end_to_end_dlps_verified": len(rows),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
