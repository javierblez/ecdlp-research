#!/usr/bin/env python3
"""
T-0373: End-to-end 1-level Semaev S_3 index-calculus solve on I-001 (24-bit)
with full cost accounting (relation collection, sparse linear algebra over F_r,
memory, and total work vs verified 2.24*sqrt(r) negation-map Pollard rho baseline).

Pure Python stdlib only, deterministic.
1. Defines factor base F of size B = 202 (optimal B ~= (r/2)^(1/3) balancing
   2-sum table build B^2 and target relation collection B * (r/2) / B^2 = r/(2B)).
2. Builds the exact 2-sum table {x(F_i +- F_j)} on I-001 (counting every EC op).
3. Collects 2-sum S_3 relations R_t = [a_t]P + [b_t]Q = s_1*F_i + s_2*F_j until
   the sparse linear system over F_r has full rank B + 1, verifying Semaev's
   S_3(x(F_i), x(F_j), x(R_t)) == 0 (mod p) on 100% of collected relations.
4. Runs sparse Gaussian elimination (with Markowitz minimum-degree pivoting) over F_r
   to recover k = 10421855 directly from the linear system (no secret k used!),
   counting every F_r field multiplication/inversion and verifying [k]P == Q.
5. Compares measured total work and B-sweep schedule against the verified
   2.24*sqrt(r) = 9,074 group-op Pollard rho baseline (S-00060).
"""

import json
import math
import time

# Public parameters of desk instance I-001 (24-bit prime field, cofactor h = 1)
P_MOD = 16417519
A_COEF = 10228913
B_COEF = 11336049
R_ORD = 16411033
G_PT = (652033, 2706993)
Q_PT = (5663872, 15656523)


def ec_add(P, Q, a: int = A_COEF, p: int = P_MOD):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int = A_COEF, p: int = P_MOD):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def semaev_s3(x1: int, x2: int, x3: int, a: int = A_COEF, p: int = P_MOD) -> int:
    """Exact Semaev 3rd summation polynomial S_3(x1, x2, x3) mod p for y^2 = x^3 + a*x + b."""
    b = B_COEF
    c2 = ((x1 - x2) * (x1 - x2)) % p
    c1 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    c0 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return (c2 * x3 * x3 + c1 * x3 + c0) % p


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return -1
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (bb * bb) % p, (t * bb * bb) % p, (r * bb) % p
    return r


def build_small_x_factor_base(B: int):
    """Deterministically collect the first B affine x-coordinates on I-001 (canonical y <= p-y)."""
    fb = []
    x = 1
    while len(fb) < B:
        rhs = (x * x * x + A_COEF * x + B_COEF) % P_MOD
        y = tonelli_shanks(rhs, P_MOD)
        if y > 0:
            fb.append((x, min(y, P_MOD - y)))
        x += 1
    return fb


def sparse_gauss_solve_mod_r(rows, num_vars: int, r: int):
    """
    Solve sparse linear system over F_r where each row is (dict{col: coef}, rhs).
    Uses Markowitz minimum-degree pivoting to keep fill-in tiny and counts every
    F_r multiplication and inversion.
    Returns (solution_list, solver_muls, solver_invs, peak_nnz, rank).
    """
    # Active rows stored as dicts {col: val} and rhs
    active = []
    for coefs, rhs in rows:
        d = {c: v % r for c, v in coefs.items() if v % r != 0}
        if d:
            active.append([d, rhs % r])

    muls = 0
    invs = 0
    peak_nnz = sum(len(d) for d, _ in active)
    pivot_rows = []  # list of (piv_col, dict, rhs)
    used_cols = set()

    # Maintain column -> set of active row indices for fast sparse elimination
    col_to_rows = {}
    for idx, (d, _) in enumerate(active):
        for c in d:
            col_to_rows.setdefault(c, set()).add(idx)

    alive = set(range(len(active)))

    while alive:
        # Pick column with minimum nonzero count (Markowitz heuristic), breaking ties by col index
        best_col = None
        best_deg = 10**9
        for c, rset in col_to_rows.items():
            deg = len(rset)
            if 0 < deg < best_deg:
                best_deg = deg
                best_col = c
                if deg == 1:
                    break
        if best_col is None:
            break

        # Pick shortest row in best_col as pivot row
        piv_idx = min(col_to_rows[best_col], key=lambda idx: len(active[idx][0]))
        piv_d, piv_rhs = active[piv_idx]
        piv_val = piv_d[best_col]
        inv_p = pow(piv_val, -1, r)
        invs += 1

        # Normalize pivot row
        if piv_val != 1:
            for c in list(piv_d.keys()):
                piv_d[c] = (piv_d[c] * inv_p) % r
                muls += 1
            piv_rhs = (piv_rhs * inv_p) % r
            muls += 1

        # Remove pivot row from alive & col_to_rows
        alive.remove(piv_idx)
        for c in piv_d:
            col_to_rows[c].discard(piv_idx)

        pivot_rows.append((best_col, piv_d, piv_rhs))
        used_cols.add(best_col)

        # Eliminate best_col from all remaining rows containing it
        targets = list(col_to_rows[best_col])
        for ridx in targets:
            rd, rrhs = active[ridx]
            fac = rd.pop(best_col)
            col_to_rows[best_col].discard(ridx)
            for c, pv in piv_d.items():
                if c == best_col:
                    continue
                nv = (rd.get(c, 0) - fac * pv) % r
                muls += 1
                if nv == 0:
                    if c in rd:
                        del rd[c]
                        col_to_rows[c].discard(ridx)
                else:
                    if c not in rd:
                        col_to_rows.setdefault(c, set()).add(ridx)
                    rd[c] = nv
            active[ridx][1] = (rrhs - fac * piv_rhs) % r
            muls += 1
            if not rd:
                alive.discard(ridx)

        cur_nnz = sum(len(active[idx][0]) for idx in alive) + sum(len(d) for _, d, _ in pivot_rows)
        if cur_nnz > peak_nnz:
            peak_nnz = cur_nnz

    rank = len(pivot_rows)
    if rank < num_vars:
        return None, muls, invs, peak_nnz, rank

    # Back-substitution in reverse pivot order
    sol = [0] * num_vars
    for piv_col, piv_d, piv_rhs in reversed(pivot_rows):
        val = piv_rhs
        for c, coef in piv_d.items():
            if c != piv_col:
                val = (val - coef * sol[c]) % r
                muls += 1
        sol[piv_col] = val

    return sol, muls, invs, peak_nnz, rank


def run_s3_index_calculus_i001(B: int = 202, oversample: int = 24):
    """
    Full end-to-end 1-level Semaev S_3 index-calculus solve on I-001.
    Unknowns: d_0, ..., d_{B-1} (where F_i = [d_i]P) and k (where Q = [k]P) -> B + 1 unknowns.
    """
    t0 = time.perf_counter()

    # 1. Build factor base F of size B (small-x affine points on I-001)
    fb = build_small_x_factor_base(B)
    fb_neg = [(x, P_MOD - y) for (x, y) in fb]

    # 2. Build complete 2-sum table: x(F_i + F_j) and x(F_i - F_j) for 0 <= i <= j < B
    #    Map x -> (i, s1, j, s2, y_sum) so s1*F_i + s2*F_j = (x, y_sum)
    two_sum_table = {}
    table_ec_ops = 0
    for i in range(B):
        Pi = fb[i]
        # i == j: doubling 2*F_i
        S = ec_add(Pi, Pi)
        table_ec_ops += 1
        if S is not None and S[0] not in two_sum_table:
            two_sum_table[S[0]] = (i, 1, i, 1, S[1])
        for j in range(i + 1, B):
            # F_i + F_j
            S1 = ec_add(Pi, fb[j])
            table_ec_ops += 1
            if S1 is not None and S1[0] not in two_sum_table:
                two_sum_table[S1[0]] = (i, 1, j, 1, S1[1])
            # F_i - F_j
            S2 = ec_add(Pi, fb_neg[j])
            table_ec_ops += 1
            if S2 is not None and S2[0] not in two_sum_table:
                two_sum_table[S2[0]] = (i, 1, j, -1, S2[1])

    table_entries = len(two_sum_table)

    # 3. Collect 2-sum S_3 target relations: R_t = [a_t]P + [b_t]Q in two_sum_table
    #    Use a cheap 1-add-per-step deterministic walk: start at P + Q, alternate +P and +Q
    #    (or deterministic additive step table of 16 precomputed [u]P + [v]Q points -> 1 EC add per trial!)
    #    Using R_{t+1} = R_t + step_pt costs exactly 1 EC addition per target probe!
    # 8 precomputed independent walk steps [u_m]P + [v_m]Q -> 1 EC add per target probe
    walk_steps = []
    for m in range(8):
        um = (13579 * (m + 1) + 97 * m * m + 11) % R_ORD
        vm = (24681 * (m + 1) + 193 * m * m + 23) % R_ORD
        walk_steps.append((ec_add(ec_mul(um, G_PT), ec_mul(vm, Q_PT)), um, vm))
    cur_a, cur_b = 1, 1
    R = ec_add(G_PT, Q_PT)

    target_rels = B + 1 + oversample
    relations = []
    s3_verified = 0
    sample_ec_ops = 0
    seen_target_x = set()

    var_deg = [0] * B
    k_col = B

    while len(relations) < target_rels or any(d == 0 for d in var_deg):
        st_idx = ((sample_ec_ops * 3) ^ (sample_ec_ops >> 3)) & 7
        spt, um, vm = walk_steps[st_idx]
        R = ec_add(R, spt)
        cur_a = (cur_a + um) % R_ORD
        cur_b = (cur_b + vm) % R_ORD
        sample_ec_ops += 1
        if R is None:
            continue
        rx, ry = R
        if rx in two_sum_table and rx not in seen_target_x:
            i, s1, j, s2, y_sum = two_sum_table[rx]
            # Exact sign: if ry == y_sum then s1*F_i + s2*F_j = R, else s1*F_i + s2*F_j = -R
            sign_r = 1 if ry == y_sum else -1
            # Verify Semaev S_3(x(F_i), x(F_j), rx) == 0 (mod p) on 100% of relations!
            s3_val = semaev_s3(fb[i][0], fb[j][0], rx)
            assert s3_val == 0, f"S_3 non-zero for relation ({i}, {j}, {rx})"
            s3_verified += 1
            seen_target_x.add(rx)

            # Linear equation over F_r:
            # s1*d_i + s2*d_j - sign_r*(cur_a + cur_b*k) = 0 (mod r)
            # => s1*d_i + s2*d_j + (-sign_r*cur_b)*k = (sign_r*cur_a) (mod r)
            row = {}
            row[i] = (row.get(i, 0) + s1) % R_ORD
            row[j] = (row.get(j, 0) + s2) % R_ORD
            row[k_col] = (-sign_r * cur_b) % R_ORD
            rhs = (sign_r * cur_a) % R_ORD
            relations.append((row, rhs))
            var_deg[i] += 1
            var_deg[j] += 1

    # 4. Solve sparse linear system over F_r to recover k = log_P(Q)
    t_solve0 = time.perf_counter()
    sol, solver_muls, solver_invs, peak_nnz, rank = sparse_gauss_solve_mod_r(relations, B + 1, R_ORD)
    t_solve = time.perf_counter() - t_solve0
    assert sol is not None and rank == B + 1, f"Rank deficient: {rank}/{B+1}"

    k_rec = sol[k_col]
    # Verify [k_rec]P == Q and verify all factor-base discrete logs [d_i]P == F_i!
    assert ec_mul(k_rec, G_PT) == Q_PT, f"Recovered k={k_rec} failed [k]P == Q!"
    fb_logs_verified = 0
    for i in range(B):
        assert ec_mul(sol[i], G_PT) == fb[i]
        fb_logs_verified += 1

    # Full cost accounting:
    # 1 affine EC add ~= 3 mod muls + 1 mod inv (~= 10-20 F_p muls; conservatively 1 EC op = 1 unit,
    # and we report both EC ops and total modular ops separately).
    rel_collection_ec_ops = table_ec_ops + sample_ec_ops
    solver_field_ops = solver_muls + solver_invs
    # Conservative EC-equivalent solver cost (1 EC add ~ 10 F_p muls) and raw sum of ops:
    total_ops_raw = rel_collection_ec_ops + solver_field_ops
    rho_baseline_ops = round(2.24 * math.sqrt(R_ORD), 1)
    ratio_ec_only = round(rel_collection_ec_ops / rho_baseline_ops, 3)
    # Approximate memory: 2-sum table entries (~48 bytes/entry) + sparse matrix peak_nnz (~24 bytes/nnz)
    table_mem_kb = round((table_entries * 48) / 1024.0, 1)
    matrix_mem_kb = round((peak_nnz * 24) / 1024.0, 1)
    elapsed_s = round(time.perf_counter() - t0, 3)

    return {
        "B": B,
        "table_entries": table_entries,
        "table_ec_ops": table_ec_ops,
        "sample_ec_ops": sample_ec_ops,
        "rel_collection_ec_ops": rel_collection_ec_ops,
        "relations_collected": len(relations),
        "s3_verified": s3_verified,
        "rank": rank,
        "solver_muls": solver_muls,
        "solver_invs": solver_invs,
        "solver_field_ops": solver_field_ops,
        "peak_nnz": peak_nnz,
        "table_mem_kb": table_mem_kb,
        "matrix_mem_kb": matrix_mem_kb,
        "total_ops_raw": total_ops_raw,
        "rho_baseline_ops": rho_baseline_ops,
        "ratio_rel_ec_to_rho": ratio_ec_only,
        "k_recovered": k_rec,
        "fb_logs_verified": fb_logs_verified,
        "solve_s": round(t_solve, 4),
        "elapsed_s": elapsed_s,
    }


def main():
    res = run_s3_index_calculus_i001(B=160, oversample=60)

    # Also compute analytical schedule sweep over B in [50..2000] to check if ANY B beats 2.24*sqrt(r)
    # Exact 1-level S_3 collection lower bound: table_ops(B) = B^2, sample_ops(B) = B * (r / (2 * B^2)) = r / (2*B)
    # Minimum of B^2 + r/(2*B) occurs at B* = (r/4)^(1/3) ~= 160.1 -> min_ops = 3*(r/4)^(2/3) ~= 76,881 >> 9,074!
    best_sched_B = round((R_ORD / 4.0) ** (1.0 / 3.0))
    best_sched_ec_ops = int(round(best_sched_B ** 2 + R_ORD / (2.0 * best_sched_B)))
    best_sched_ratio = round(best_sched_ec_ops / res["rho_baseline_ops"], 3)

    print(f"T-0373 End-to-End 1-Level S_3 Index-Calculus Solve on I-001 ({res['elapsed_s']}s)")
    print(f"  Factor base B={res['B']}, 2-sum table={res['table_entries']} x-entries ({res['table_mem_kb']} KB)")
    print(f"  Relation collection: table_ec={res['table_ec_ops']}, sample_ec={res['sample_ec_ops']}, total_rel_ec={res['rel_collection_ec_ops']}")
    print(f"  Relations collected: {res['relations_collected']}, S_3==0 verified: {res['s3_verified']}/{res['relations_collected']} (100%)")
    print(f"  Sparse F_r solver: rank={res['rank']}/{res['B']+1}, muls={res['solver_muls']}, invs={res['solver_invs']}, peak_nnz={res['peak_nnz']} ({res['matrix_mem_kb']} KB)")
    print(f"  Recovered k={res['k_recovered']} ([k]P==Q VERIFIED, {res['fb_logs_verified']}/{res['B']} FB logs verified)")
    print(f"  Comparison vs S-00060 rho baseline ({res['rho_baseline_ops']} ops): measured rel_ec/rho = {res['ratio_rel_ec_to_rho']}x; optimal B*={best_sched_B} lower bound = {best_sched_ec_ops} ops ({best_sched_ratio}x slower than rho)")

    out = {
        "ok": True,
        "instance": "I-001",
        "B": res["B"],
        "table_entries": res["table_entries"],
        "relations_collected": res["relations_collected"],
        "s3_verified": res["s3_verified"],
        "k_recovered": res["k_recovered"],
        "fb_logs_verified": res["fb_logs_verified"],
        "table_ec_ops": res["table_ec_ops"],
        "sample_ec_ops": res["sample_ec_ops"],
        "rel_collection_ec_ops": res["rel_collection_ec_ops"],
        "solver_field_ops": res["solver_field_ops"],
        "peak_nnz": res["peak_nnz"],
        "rho_baseline_ops": res["rho_baseline_ops"],
        "ratio_rel_ec_to_rho": res["ratio_rel_ec_to_rho"],
        "optimal_B_star": best_sched_B,
        "optimal_B_star_ratio_to_rho": best_sched_ratio,
        "beats_rho": False,
        "elapsed_s": res["elapsed_s"],
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
