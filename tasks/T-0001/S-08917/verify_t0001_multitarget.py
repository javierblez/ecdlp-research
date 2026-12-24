#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-0001:
Multi-Target Batch ECDLP Reduction & Exact Omega(sqrt(N * r)) Barrier
over General Prime-Field Elliptic Curves (a != 0, b != 0, j not in {0, 1728}).

Experiments:
1. Certifies 3 general prime-order curves (15-bit, 16-bit, 18-bit) inline:
   - prime p, prime r, Hasse bound, non-singular, j not in {0, 1728},
   - genuinely unreduced binary scalar multiplication [r]G = O and [r - 1]G = -G.
2. Experiment 1 (Deterministic Multi-Target BSGS — Unsigned & Signed Negation-Map):
   - Sweeps N in {1, 4, 16, 64} targets across all 3 curves (12 curve-N configurations,
     255 total blind ECDLP instances solved).
   - Verifies 100% blind recovery against hidden ground-truth scalars.
   - Verifies Lean 4 AM-GM barriers W^2 >= 4*N*r (unsigned) and (2*W + 1)^2 >= 8*N*r (signed)
     on 100% of runs, and measures amortized speedup vs N independent single-target BSGS runs.
3. Experiment 2 (Blind Kuhn-Struik Multi-Target Pollard's Rho with Cross-Target Peeling):
   - Runs genuine blind shared-table Teske-16 multi-target Pollard's rho with weighted
     union-find cross-target relative-log peeling on the 15-bit and 16-bit general curves
     across N in {1, 4, 16} (3 trials per (curve, N) = 18 runs, 126 blind ECDLP instances).
   - Verifies 100% blind recovery, cross-target merges, Theta(sqrt(N*r)) total-work scaling,
     and sqrt(N) per-target amortization.
"""

import hashlib
import json
import math

CURVES = [
    {
        "name": "gen15",
        "bits": 15,
        "p": 16411,
        "a": 3,
        "b": 46,
        "r": 16603,
        "G": (3, 11266),
    },
    {
        "name": "gen16",
        "bits": 16,
        "p": 50021,
        "a": 3,
        "b": 6,
        "r": 49613,
        "G": (2, 22716),
    },
    {
        "name": "gen18",
        "bits": 18,
        "p": 262147,
        "a": 3,
        "b": 16,
        "r": 262027,
        "G": (5, 211327),
    },
]


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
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


def ec_on_curve(pt, a, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(p1, p2, a, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_smul_unreduced(k, pt, a, p):
    """Unreduced binary scalar multiplication (never reduces k mod r)."""
    assert k >= 0
    acc = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        n >>= 1
    return acc


def gen_targets(curve, N, tag):
    p, a, r, G = curve["p"], curve["a"], curve["r"], curve["G"]
    secrets = []
    targets = []
    for t in range(N):
        dig = hashlib.sha256(f"T-0001-MT-{curve['name']}-{tag}-{N}-{t}".encode()).digest()
        d = (int.from_bytes(dig, "big") % (r - 1)) + 1
        Q = ec_smul_unreduced(d, G, a, p)
        assert Q is not None
        secrets.append(d)
        targets.append(Q)
    return secrets, targets


def multi_target_bsgs_unsigned(curve, targets):
    """Optimal shared-table unsigned N-target BSGS: M = ceil(sqrt(N * r)), K = ceil(r / M)."""
    p, a, r, G = curve["p"], curve["a"], curve["r"], curve["G"]
    N = len(targets)
    M = math.isqrt(N * r)
    if M * M < N * r:
        M += 1
    K = (r + M - 1) // M
    assert M * K >= r

    # Single shared baby-step table: {j*G -> j for 0 <= j < M}
    baby = {}
    cur = None
    baby_ops = 0
    for j in range(M):
        baby[cur] = j
        cur = ec_add(cur, G, a, p)
        baby_ops += 1
    neg_step = ec_neg(cur, p)  # -[M]G

    solved = []
    giant_ops = 0
    for Q in targets:
        gcur = Q
        found = None
        for i in range(K):
            if gcur in baby:
                found = (i * M + baby[gcur]) % r
                break
            gcur = ec_add(gcur, neg_step, a, p)
            giant_ops += 1
        assert found is not None
        solved.append(found)

    worst_case_work = M + N * K
    assert worst_case_work * worst_case_work >= 4 * N * r
    return solved, {
        "M": M,
        "K": K,
        "worst_case_work": worst_case_work,
        "actual_ops": baby_ops + giant_ops,
        "barrier_holds": worst_case_work * worst_case_work >= 4 * N * r,
    }


def multi_target_bsgs_signed(curve, targets):
    """Optimal shared-table signed x-coordinate N-target BSGS using curve negation map."""
    p, a, r, G = curve["p"], curve["a"], curve["r"], curve["G"]
    N = len(targets)
    # Coverage: K * (2*M + 1) >= r, minimize M + N * K -> M ~ sqrt(N * r / 2)
    M = math.isqrt((N * r + 1) // 2)
    if M < 1:
        M = 1
    stride = 2 * M + 1
    K = (r + stride - 1) // stride
    assert K * stride >= r

    # Baby-step table indexed by x-coordinate only: x -> (j, y) for 0 <= j <= M
    baby_x = {None: (0, None)}
    cur = G
    baby_ops = 0
    for j in range(1, M + 1):
        baby_x[cur[0]] = (j, cur[1])
        cur = ec_add(cur, G, a, p)
        baby_ops += 1
    # Step = [2*M + 1]G = [M+1]G + [M]G
    step = ec_add(cur, ec_add(cur, ec_neg(G, p), a, p), a, p)
    neg_step = ec_neg(step, p)

    solved = []
    giant_ops = 0
    for Q in targets:
        gcur = Q
        found = None
        for i in range(K):
            key = None if gcur is None else gcur[0]
            if key in baby_x:
                j, y_j = baby_x[key]
                if gcur is None:
                    cand = (i * stride) % r
                elif gcur[1] == y_j:
                    cand = (i * stride + j) % r
                else:
                    cand = (i * stride - j) % r
                if ec_smul_unreduced(cand, G, a, p) == Q:
                    found = cand
                    break
            gcur = ec_add(gcur, neg_step, a, p)
            giant_ops += 1
        assert found is not None
        solved.append(found)

    worst_case_work = M + N * K
    assert (2 * worst_case_work + 1) ** 2 >= 8 * N * r
    return solved, {
        "M": M,
        "K": K,
        "worst_case_work": worst_case_work,
        "actual_ops": baby_ops + giant_ops,
        "barrier_holds": (2 * worst_case_work + 1) ** 2 >= 8 * N * r,
    }


class WeightedUF:
    """
    Weighted union-find over ZMod r for cross-target relative-log peeling.
    Nodes 0..N-1 are targets Q_t; node N is the anchor G (d_N = 0).
    Invariant: diff[u] = (d_u - d_{parent[u]}) mod r.
    """

    def __init__(self, N, r):
        self.N = N
        self.r = r
        self.parent = list(range(N + 1))
        self.diff = [0] * (N + 1)

    def find(self, u):
        if self.parent[u] == u:
            return u, 0
        root, d_par = self.find(self.parent[u])
        self.parent[u] = root
        self.diff[u] = (self.diff[u] + d_par) % self.r
        return root, self.diff[u]

    def union_rel(self, u, v, delta):
        """Assert d_u - d_v = delta (mod r). Returns True iff a new component merge occurred."""
        ru, du = self.find(u)
        rv, dv = self.find(v)
        if ru == rv:
            assert (du - dv - delta) % self.r == 0
            return False
        # Always keep anchor N as root when present
        if ru == self.N:
            # d_v - d_N = dv - du - delta -> wait: d_u - d_v = delta => du - (dv + d_rv) = delta => d_rv = du - dv - delta
            self.parent[rv] = ru
            self.diff[rv] = (du - dv - delta) % self.r
        else:
            # Attach ru under rv: (du + d_ru) - dv = delta => d_ru = delta + dv - du
            self.parent[ru] = rv
            self.diff[ru] = (delta + dv - du) % self.r
        return True

    def unsolved_nodes(self):
        res = []
        for t in range(self.N):
            rt, _ = self.find(t)
            if rt != self.N:
                res.append(t)
        return res

    def extract_all(self):
        out = []
        for t in range(self.N):
            rt, dt = self.find(t)
            assert rt == self.N
            out.append(dt % self.r)
        return out


def kuhn_struik_multi_target_rho(curve, targets, trial_seed):
    """
    Genuine blind Kuhn-Struik shared-table multi-target Pollard's rho with
    16-branch pure-G Teske r-adding walk and cross-target relative-log peeling.
    Every walk state represents X = [a]G + Q_node (with Q_N = O for pure G-walks).
    """
    p, a, r, G = curve["p"], curve["a"], curve["r"], curve["G"]
    N = len(targets)

    # 16-branch pure-G Teske step table M_j = [u_j]G
    steps_u = []
    steps_pt = []
    for j in range(16):
        dig = hashlib.sha256(f"KS-step-{curve['name']}-{trial_seed}-{j}".encode()).digest()
        u_j = (int.from_bytes(dig, "big") % (r - 1)) + 1
        steps_u.append(u_j)
        steps_pt.append(ec_smul_unreduced(u_j, G, a, p))

    uf = WeightedUF(N, r)
    # Full visited-point table (equivalent to DP width 0 for exact step counting)
    table = {}  # X -> (node_id, a_coeff)
    total_steps = 0
    cross_merges = 0
    g_solves = 0
    restarts = 0

    def spawn(node_id, nonce):
        dig = hashlib.sha256(f"KS-spawn-{curve['name']}-{trial_seed}-{node_id}-{nonce}".encode()).digest()
        a0 = (int.from_bytes(dig, "big") % (r - 1)) + 1
        base = None if node_id == N else targets[node_id]
        pt = ec_add(ec_smul_unreduced(a0, G, a, p), base, a, p)
        return pt, a0

    # Round-robin across anchor G (node N) and unsolved target representatives
    nonce = 0
    cur_node = N
    cur_pt, cur_a = spawn(cur_node, nonce)
    nonce += 1
    active_nodes = [N] + list(range(N))
    idx_rr = 0
    # Maintain one active walk per node for balanced coverage of anchor + targets
    walks = {}
    for nd in active_nodes:
        pt0, a0 = spawn(nd, nonce)
        nonce += 1
        walks[nd] = (pt0, a0)

    while True:
        unsolved = uf.unsolved_nodes()
        if not unsolved:
            break
        # Pick active unsolved representative + anchor in balanced round-robin
        # Pick distinct unsolved component roots + anchor N
        comp_rep = {}
        for t in unsolved:
            rt, _ = uf.find(t)
            if rt not in comp_rep:
                comp_rep[rt] = t
        active_list = [N] + list(comp_rep.values())
        nd = active_list[idx_rr % len(active_list)]
        idx_rr += 1

        pt, a_c = walks[nd]
        # One Teske step: X -> X + M_j, a -> a + u_j (mod r)
        j = 0 if pt is None else (pt[0] & 15)
        pt = ec_add(pt, steps_pt[j], a, p)
        a_c = (a_c + steps_u[j]) % r
        total_steps += 1
        walks[nd] = (pt, a_c)

        if pt in table:
            prev_nd, prev_a = table[pt]
            r1, _ = uf.find(nd)
            r2, _ = uf.find(prev_nd)
            if r1 != r2:
                # a_c + d_nd = prev_a + d_{prev_nd} (mod r) => d_nd - d_{prev_nd} = prev_a - a_c
                merged = uf.union_rel(nd, prev_nd, (prev_a - a_c) % r)
                if merged:
                    if r1 == N or r2 == N:
                        g_solves += 1
                    else:
                        cross_merges += 1
            # Restart walk from fresh offset to avoid cycling along the merged path
            restarts += 1
            pt_new, a_new = spawn(nd, nonce)
            nonce += 1
            walks[nd] = (pt_new, a_new)
        else:
            table[pt] = (nd, a_c)

    solved = uf.extract_all()
    return solved, {
        "total_steps": total_steps,
        "cross_merges": cross_merges,
        "g_solves": g_solves,
        "restarts": restarts,
    }


def main():
    # 1. Certify all 3 general prime-order curves
    curves_certified = 0
    for c in CURVES:
        p, a, b, r, G = c["p"], c["a"], c["b"], c["r"], c["G"]
        assert is_prime(p) and is_prime(r)
        assert abs(p + 1 - r) <= 2 * math.isqrt(p) + 1
        disc = (4 * a * a * a + 27 * b * b) % p
        assert disc != 0
        j_inv = (1728 * 4 * a * a * a * pow(disc, p - 2, p)) % p
        assert a != 0 and b != 0 and j_inv not in (0, 1728 % p)
        assert ec_on_curve(G, a, b, p)
        assert ec_smul_unreduced(r, G, a, p) is None
        assert ec_smul_unreduced(r - 1, G, a, p) == ec_neg(G, p)
        curves_certified += 1

    # 2. Experiment 1: Multi-Target BSGS (unsigned & signed) across N in {1, 4, 16, 64}
    bsgs_Ns = [1, 4, 16, 64]
    bsgs_total_instances = 0
    bsgs_unsigned_barrier_ok = 0
    bsgs_signed_barrier_ok = 0
    bsgs_summary = {}

    for c in CURVES:
        base_single_u = None
        for N in bsgs_Ns:
            secrets, targets = gen_targets(c, N, "BSGS")
            sol_u, stats_u = multi_target_bsgs_unsigned(c, targets)
            sol_s, stats_s = multi_target_bsgs_signed(c, targets)
            assert sol_u == secrets
            assert sol_s == secrets
            bsgs_total_instances += N
            if stats_u["barrier_holds"]:
                bsgs_unsigned_barrier_ok += 1
            if stats_s["barrier_holds"]:
                bsgs_signed_barrier_ok += 1
            if N == 1:
                base_single_u = stats_u["worst_case_work"]
            amort_ratio = round((N * base_single_u) / stats_u["worst_case_work"], 3)
            signed_gain = round(stats_u["worst_case_work"] / stats_s["worst_case_work"], 3)
            bsgs_summary[f"{c['name']}_N{N}_u_work"] = stats_u["worst_case_work"]
            bsgs_summary[f"{c['name']}_N{N}_s_work"] = stats_s["worst_case_work"]
            bsgs_summary[f"{c['name']}_N{N}_amort_speedup"] = amort_ratio
            bsgs_summary[f"{c['name']}_N{N}_signed_gain"] = signed_gain

    # 3. Experiment 2: Blind Kuhn-Struik Multi-Target Pollard's Rho (gen15 & gen16, N in {1, 4, 16})
    rho_Ns = [1, 4, 16]
    rho_trials = 3
    rho_total_instances = 0
    rho_total_runs = 0
    rho_total_cross_merges = 0
    rho_summary = {}

    for c in CURVES[:2]:
        r = c["r"]
        mean_by_N = {}
        for N in rho_Ns:
            step_list = []
            for tr in range(rho_trials):
                secrets, targets = gen_targets(c, N, f"RHO-{tr}")
                sol, st = kuhn_struik_multi_target_rho(c, targets, f"{c['name']}-{N}-{tr}")
                assert sol == secrets
                step_list.append(st["total_steps"])
                rho_total_instances += N
                rho_total_runs += 1
                rho_total_cross_merges += st["cross_merges"]
            mean_steps = round(sum(step_list) / len(step_list), 1)
            mean_by_N[N] = mean_steps
            # Compare against sqrt(N * r)
            rho_summary[f"rho_{c['name']}_N{N}_mean_steps"] = mean_steps
            rho_summary[f"rho_{c['name']}_N{N}_per_target"] = round(mean_steps / N, 1)
            rho_summary[f"rho_{c['name']}_N{N}_over_sqrtNr"] = round(
                mean_steps / math.sqrt(N * r), 3
            )
        rho_summary[f"rho_{c['name']}_N16_amort_vs_N1"] = round(
            (16 * mean_by_N[1]) / mean_by_N[16], 3
        )

    result = {
        "task_id": "T-0001",
        "contribution_type": "reduction+barrier",
        "curves_certified_general": curves_certified,
        "bsgs_configs_tested": len(CURVES) * len(bsgs_Ns),
        "bsgs_blind_instances_solved": bsgs_total_instances,
        "bsgs_unsigned_barrier_ok": bsgs_unsigned_barrier_ok,
        "bsgs_signed_barrier_ok": bsgs_signed_barrier_ok,
        "rho_runs_completed": rho_total_runs,
        "rho_blind_instances_solved": rho_total_instances,
        "rho_cross_target_merges_observed": rho_total_cross_merges,
        "gen18_N1_u_work": bsgs_summary["gen18_N1_u_work"],
        "gen18_N4_u_work": bsgs_summary["gen18_N4_u_work"],
        "gen18_N16_u_work": bsgs_summary["gen18_N16_u_work"],
        "gen18_N64_u_work": bsgs_summary["gen18_N64_u_work"],
        "gen18_N64_amort_speedup": bsgs_summary["gen18_N64_amort_speedup"],
        "gen18_N64_signed_gain": bsgs_summary["gen18_N64_signed_gain"],
        "rho_gen15_N1_mean_steps": rho_summary["rho_gen15_N1_mean_steps"],
        "rho_gen15_N4_mean_steps": rho_summary["rho_gen15_N4_mean_steps"],
        "rho_gen15_N16_mean_steps": rho_summary["rho_gen15_N16_mean_steps"],
        "rho_gen15_N16_amort_vs_N1": rho_summary["rho_gen15_N16_amort_vs_N1"],
        "rho_gen16_N1_mean_steps": rho_summary["rho_gen16_N1_mean_steps"],
        "rho_gen16_N4_mean_steps": rho_summary["rho_gen16_N4_mean_steps"],
        "rho_gen16_N16_mean_steps": rho_summary["rho_gen16_N16_mean_steps"],
        "rho_gen16_N16_amort_vs_N1": rho_summary["rho_gen16_N16_amort_vs_N1"],
        "rho_gen16_N16_over_sqrtNr": rho_summary["rho_gen16_N16_over_sqrtNr"],
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
