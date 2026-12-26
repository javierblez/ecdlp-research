#!/usr/bin/env python3
"""
T-9657 (Wave R1079): Deterministic pure-stdlib census & competing-hazard model
for fixed-jump-index 2-cycles in min-branch x-only Pollard-rho walks.

- 6 certified general prime-order short-Weierstrass curves E_c / F_p : y^2 = x^3 + a*x + b
  (a != 0, b != 0, exact discriminant 4*a^3 + 27*b^2 != 0 mod p, j not in {0, 1728},
  exact Legendre point count r = #E(F_p) prime, unreduced [r]G = O & [r-1]G = -G).
- Hash-collision pair census on N_CENSUS = 4000 distinct genuine curve x-coordinates
  per curve across J in {32, 256, 1024, 4096}.
- 1,200 min-branch x-only walks (50 walks/curve x 6 curves x 4 J values), verifying every
  observed 2-cycle against the Lean 4 fixed-jump-index algebraic condition and quantifying
  visited-set size V = mu + lambda and threshold J*(r, V).
- Exact zero-parameter order-statistic competing-hazard model:
    * Step 1 hazard: h_2(1) = 1 / (2*J) (initial state S_0 uniform)
    * Step t >= 2 hazard: h_2(t) = 2 / (3*J), because S_{t-1} = min(U_1, U_2) has
      density 2*(1 - u) on [0, 1] and P(min(U_1, U_2) < V) = 2/3!
    * Birthday collision hazard with visited min-branch states:
      h_bday(t, M) = min(1, (4/3) * t / M), since integral_0^1 (2*(1-u))^2 du = 4/3,
      where M = (r - 1) / 2 is the number of canonical x-coordinates.
- Finite census & constant-factor collision model only; no asymptotic o(sqrt(r)) claim.
- Emits flat, timing-free ECDLP_RESULT_JSON on last stdout line; timings on stderr only.
"""
import json
import math
import random
import sys
import time

SEED = 9657
PRIMES = [40009, 52009, 65537, 78007, 91009, 104729]
J_LIST = [32, 256, 1024, 4096]
N_CENSUS = 4000
N_WALKS = 50
MAX_STEPS = 4000
MASK64 = (1 << 64) - 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n % sp == 0:
            return n == sp
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
        if a >= n:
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


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced scalar multiplication (NO k %= r)."""
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def canon_pt(P, p: int):
    if P is None:
        return None
    x, y = P
    return (x, y if y <= p - y else p - y)


def splitmix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def find_prime_order_curve(p: int, curve_idx: int):
    """Find a deterministic general (a != 0, b != 0, j not in {0, 1728}) prime-order curve over F_p."""
    assert is_prime(p)
    # Build canonical square-root lookup table sq[rhs] = min(y, p-y)
    sq = [0] * p
    is_qr = bytearray(p)
    half = (p - 1) // 2
    for y in range(1, half + 1):
        r2 = (y * y) % p
        is_qr[r2] = 1
        sq[r2] = y

    rng = random.Random(SEED * 1009 + curve_idx * 97)
    for _ in range(5000):
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        disc = (4 * a * a * a + 27 * b * b) % p
        if disc == 0:
            continue
        # Count #E(F_p) exactly
        cnt = 1
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs == 0:
                cnt += 1
            elif is_qr[rhs]:
                cnt += 2
        if cnt != p and is_prime(cnt):
            # Collect all canonical affine points (x, min(y, p-y))
            canon_pts = []
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                if rhs == 0:
                    canon_pts.append((x, 0))
                elif is_qr[rhs]:
                    canon_pts.append((x, sq[rhs]))
            assert 2 * len(canon_pts) + 1 == cnt  # odd prime order => no 2-torsion
            G = canon_pts[0]
            assert ec_on_curve(G, a, b, p)
            assert ec_mul_unreduced(cnt, G, a, p) is None
            assert ec_mul_unreduced(cnt - 1, G, a, p) == ec_neg(G, p)
            return {
                "idx": curve_idx,
                "p": p,
                "a": a,
                "b": b,
                "r": cnt,
                "disc": disc,
                "G": G,
                "canon_pts": canon_pts,
            }
    raise RuntimeError(f"Failed to find prime-order curve for p={p}")


def min_branch_step(S, jumps, J: int, a: int, p: int, salt: int = 0):
    """Execute one canonical x-only min-branch step; return (next_canon_S, idx, branch_sign)."""
    i = splitmix64(S[0] ^ salt) % J
    Pi = jumps[i]
    cp = ec_add(S, Pi, a, p)
    cm = ec_add(S, ec_neg(Pi, p), a, p)
    if cp is None and cm is None:
        return None, i, 0
    if cp is None:
        return canon_pt(cm, p), i, -1
    if cm is None:
        return canon_pt(cp, p), i, +1
    if cp[0] < cm[0]:
        return canon_pt(cp, p), i, +1
    if cm[0] < cp[0]:
        return canon_pt(cm, p), i, -1
    # Tie (only possible if cp = +-cm, i.e., 2*Pi = O, impossible for odd prime r)
    return canon_pt(cp, p), i, +1


def competing_hazard_predict(r: int, J: int):
    """
    Zero-parameter discrete-time competing-hazard survival model on M = (r - 1) / 2
    canonical x-coordinates:
      - Step 1: S_0 is uniform, so return prob given index collision is 1/2 -> h_2(1) = 1/(2J).
      - Step t >= 2: S_{t-1} is a min-branch output (density 2(1-u)), so
        P(x(S_{t-1}) < x(S_t +- P_i)) = 2/3 -> h_2(t) = 2/(3J).
      - Birthday collision with t previously visited min-branch states (density 2(1-u)):
        integral_0^1 (2(1-u))^2 du = 4/3 -> h_bday(t) = min(1, 4*t / (3*M)).
    Returns (p_two_cycle, exp_visited_V, exp_tail_mu, j_star_50).
    """
    M = (r - 1) / 2.0
    surv = 1.0
    p_2cyc = 0.0
    exp_stop = 0.0
    exp_mu_2 = 0.0
    exp_mu_b = 0.0
    p_bday_tot = 0.0
    t = 1
    while surv > 1e-12 and t <= 50000:
        h2 = (1.0 / (2.0 * J)) if t == 1 else (2.0 / (3.0 * J))
        p2 = surv * h2
        hb = min(1.0, (4.0 * t) / (3.0 * M))
        pb = surv * (1.0 - h2) * hb
        p_2cyc += p2
        p_bday_tot += pb
        # If 2-cycle triggers at step t (S_t -> S_{t-1}), visited distinct states = t+1, tail mu = t-1
        exp_stop += (t + 1) * p2 + (t + 1) * pb
        exp_mu_2 += (t - 1) * p2
        # For a uniform birthday collision with one of the t prior states, expected tail mu = t / 2
        exp_mu_b += (0.5 * t) * pb
        surv -= (p2 + pb)
        t += 1
    exp_mu = exp_mu_2 + exp_mu_b
    j_star = math.sqrt(math.pi * M / 6.0)
    return p_2cyc, exp_stop, exp_mu, j_star


def wilson_ci95(k: int, n: int):
    z = 1.959963984540054
    p_hat = k / n
    denom = 1.0 + z * z / n
    center = (p_hat + z * z / (2.0 * n)) / denom
    half = z * math.sqrt((p_hat * (1.0 - p_hat) + z * z / (4.0 * n)) / n) / denom
    return max(0.0, center - half), min(1.0, center + half)


def binom_predictive_95(n: int, p: float):
    """Exact 95% predictive interval [lo, hi] for Binomial(n, p)."""
    if p <= 0.0:
        return 0, 0
    if p >= 1.0:
        return n, n
    # Compute PMF iteratively in log space for numerical stability
    log_p = math.log(p)
    log_q = math.log(1.0 - p)
    log_n_fact = math.lgamma(n + 1)
    cdf = 0.0
    lo = 0
    hi = n
    found_lo = False
    for k in range(n + 1):
        lp = log_n_fact - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * log_p + (n - k) * log_q
        cdf += math.exp(lp)
        if not found_lo and cdf >= 0.025:
            lo = k
            found_lo = True
        if cdf >= 0.975:
            hi = k
            break
    return lo, hi


def main():
    t0 = time.perf_counter()
    curves = [find_prime_order_curve(p, idx) for idx, p in enumerate(PRIMES)]
    t_curves = time.perf_counter() - t0
    print(f"[timing] 6 certified prime-order curves found in {t_curves:.3f}s", file=sys.stderr)

    violations = 0
    neg_equiv_checks = 0
    lean_2cyc_checks = 0

    # 1. Verify negation-equivariance theorem (minBranchX_neg) on 120 random states across curves
    rng_neg = random.Random(SEED + 101)
    for c in curves:
        p, a, r, G = c["p"], c["a"], c["r"], c["G"]
        jumps = [ec_mul_unreduced(rng_neg.randrange(1, r), G, a, p) for _ in range(32)]
        for _ in range(20):
            S = ec_mul_unreduced(rng_neg.randrange(1, r), G, a, p)
            nS = ec_neg(S, p)
            s1, i1, _ = min_branch_step(S, jumps, 32, a, p)
            s2, i2, _ = min_branch_step(nS, jumps, 32, a, p)
            if i1 != i2 or s1 is None or s2 is None or s1[0] != s2[0]:
                violations += 1
            neg_equiv_checks += 1

    # 2. Hash-collision pair census on N_CENSUS distinct genuine canonical curve x-coordinates
    census_by_J = {J: {"obs_pairs": 0, "exp_pairs": 0.0, "max_abs_z": 0.0} for J in J_LIST}
    max_census_abs_z = 0.0
    C_pairs = N_CENSUS * (N_CENSUS - 1) // 2

    for c in curves:
        rng_c = random.Random(SEED * 10007 + c["idx"] * 313)
        sampled_pts = rng_c.sample(c["canon_pts"], N_CENSUS)
        for pt in sampled_pts:
            if not ec_on_curve(pt, c["a"], c["b"], c["p"]):
                violations += 1
        xs = [pt[0] for pt in sampled_pts]
        assert len(set(xs)) == N_CENSUS  # distinct genuine curve x-coordinates
        for J in J_LIST:
            freq = [0] * J
            for x in xs:
                freq[splitmix64(x) % J] += 1
            pairs = sum(f * (f - 1) // 2 for f in freq)
            p_coll = 1.0 / J
            exp_p = C_pairs * p_coll
            sd_p = math.sqrt(C_pairs * p_coll * (1.0 - p_coll))
            z = (pairs - exp_p) / sd_p
            census_by_J[J]["obs_pairs"] += pairs
            census_by_J[J]["exp_pairs"] += exp_p
            census_by_J[J]["max_abs_z"] = max(census_by_J[J]["max_abs_z"], abs(z))
            max_census_abs_z = max(max_census_abs_z, abs(z))

    # 3. Min-branch walk 2-cycle census & order-statistic return-rate verification
    walk_stats = {
        J: {
            "walks": 0,
            "completed": 0,
            "two_cycles": 0,
            "fixed_idx_two_cycles": 0,
            "same_jump_diff_idx_two_cycles": 0,
            "bday_two_cycles": 0,
            "sum_mu": 0,
            "sum_visited": 0,
            "pred_p_sum": 0.0,
            "pred_V_sum": 0.0,
            "pred_mu_sum": 0.0,
            "idx_coll_events_tge2": 0,
            "idx_coll_returns_tge2": 0,
        }
        for J in J_LIST
    }

    j_star_list = [math.sqrt(math.pi * ((c["r"] - 1) / 2.0) / 6.0) for c in curves]

    for c in curves:
        p, a, r, G = c["p"], c["a"], c["r"], c["G"]
        for J in J_LIST:
            # Deterministic jump table P_i = [k_i]G via unreduced ec_mul
            rng_j = random.Random(SEED * 65537 + c["idx"] * 1009 + J)
            jumps = [ec_mul_unreduced(rng_j.randrange(1, r), G, a, p) for _ in range(J)]
            p_pred, v_pred, mu_pred, _ = competing_hazard_predict(r, J)
            ws = walk_stats[J]
            ws["pred_p_sum"] += p_pred
            ws["pred_V_sum"] += v_pred
            ws["pred_mu_sum"] += mu_pred

            for w in range(N_WALKS):
                # Independent hash salt per walk -> independent functional graph (eliminates
                # giant-component pseudo-replication across walks on the same curve).
                salt = splitmix64((c["idx"] + 1) * 0x9E3779B97F4A7C15 ^ (J << 16) ^ w)
                k0 = rng_j.randrange(1, r)
                S = canon_pt(ec_mul_unreduced(k0, G, a, p), p)
                seen = {S[0]: 0}
                path = [S]
                prev_S = None
                prev_i = -1
                completed = False
                for step in range(1, MAX_STEPS + 1):
                    nxt, cur_i, _br = min_branch_step(S, jumps, J, a, p, salt)
                    if nxt is None:
                        break
                    # Track empirical return probability on step >= 2 when index collides
                    if step >= 2 and cur_i == prev_i and prev_S is not None:
                        ws["idx_coll_events_tge2"] += 1
                        if nxt[0] == prev_S[0]:
                            ws["idx_coll_returns_tge2"] += 1
                    if nxt[0] in seen:
                        mu = seen[nxt[0]]
                        lam = step - mu
                        visited_V = step  # exact number of distinct canonical x visited = mu + lam
                        completed = True
                        ws["completed"] += 1
                        ws["sum_mu"] += mu
                        ws["sum_visited"] += visited_V
                        if lam == 2:
                            ws["two_cycles"] += 1
                            S0 = path[mu]
                            S1 = path[mu + 1]
                            i0 = splitmix64(S0[0] ^ salt) % J
                            i1 = splitmix64(S1[0] ^ salt) % J
                            if i0 == i1:
                                ws["fixed_idx_two_cycles"] += 1
                                # Verify Lean fixed-jump-index 2-cycle theorem conditions explicitly
                                P_i = jumps[i0]
                                c0p = ec_add(S0, P_i, a, p)
                                c0m = ec_add(S0, ec_neg(P_i, p), a, p)
                                c1p = ec_add(S1, P_i, a, p)
                                c1m = ec_add(S1, ec_neg(P_i, p), a, p)
                                # S1 must match the min-x of {S0+P_i, S0-P_i} AND S0 must match min-x of {S1+P_i, S1-P_i}
                                if (
                                    S0[0] == S1[0]
                                    or c0p is None or c0m is None or c1p is None or c1m is None
                                    or min(c0p[0], c0m[0]) != S1[0]
                                    or min(c1p[0], c1m[0]) != S0[0]
                                ):
                                    violations += 1
                                lean_2cyc_checks += 1
                            elif jumps[i0][0] == jumps[i1][0]:
                                ws["same_jump_diff_idx_two_cycles"] += 1
                            else:
                                ws["bday_two_cycles"] += 1
                        break
                    seen[nxt[0]] = step
                    path.append(nxt)
                    prev_S = S
                    prev_i = cur_i
                    S = nxt
                ws["walks"] += 1
                if not completed:
                    violations += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] full T-9657 census finished in {elapsed:.3f}s", file=sys.stderr)

    print("=== T-9657: FIXED-JUMP-INDEX 2-CYCLE CENSUS & COMPETING-HAZARD MODEL ===")
    print(f"6 certified prime-order curves: p in [{min(PRIMES)}, {max(PRIMES)}], "
          f"r in [{min(c['r'] for c in curves)}, {max(c['r'] for c in curves)}], "
          f"mean J*(50%) = {sum(j_star_list)/len(j_star_list):.1f}")

    total_idx_coll = sum(walk_stats[J]["idx_coll_events_tge2"] for J in J_LIST)
    total_idx_ret = sum(walk_stats[J]["idx_coll_returns_tge2"] for J in J_LIST)
    emp_ret_prob = total_idx_ret / total_idx_coll if total_idx_coll > 0 else 0.0
    ret_ci_lo, ret_ci_hi = wilson_ci95(total_idx_ret, total_idx_coll)
    print(
        f"Order-statistic return prob P(min(U1,U2) < V | idx coll, t>=2): "
        f"{total_idx_ret}/{total_idx_coll} = {emp_ret_prob:.4f} "
        f"(95% Wilson CI [{ret_ci_lo:.4f}, {ret_ci_hi:.4f}] vs exact theory 2/3 = 0.6667)"
    )

    all_in_pred_ci = True
    chi2_gof = 0.0
    result = {
        "ok": False,
        "seed": SEED,
        "violations": violations,
        "curves_tested": len(curves),
        "n_census_per_curve": N_CENSUS,
        "walks_per_J": N_WALKS * len(curves),
        "total_walks": N_WALKS * len(curves) * len(J_LIST),
        "neg_equiv_checks": neg_equiv_checks,
        "lean_2cyc_checks": lean_2cyc_checks,
        "max_census_abs_z": round(max_census_abs_z, 6),
        "mean_j_star_50": round(sum(j_star_list) / len(j_star_list), 3),
        "order_stat_idx_coll_events": total_idx_coll,
        "order_stat_return_count": total_idx_ret,
        "order_stat_return_prob": round(emp_ret_prob, 6),
        "order_stat_return_ci95_lo": round(ret_ci_lo, 6),
        "order_stat_return_ci95_hi": round(ret_ci_hi, 6),
        "order_stat_theory_two_thirds_in_ci": (ret_ci_lo <= (2.0 / 3.0) <= ret_ci_hi),
    }

    print(
        "\n   J | census_pairs (exp)       | 2-cyc / fixed | obs_p [95% Wilson CI]   "
        "| pred_p (pred95 cnt) | mean_V (pred_V) | mean_mu (pred_mu)"
    )
    for J in J_LIST:
        ws = walk_stats[J]
        n_w = ws["walks"]
        k_fix = ws["fixed_idx_two_cycles"]
        k_2 = ws["two_cycles"]
        obs_p = k_fix / n_w
        w_lo, w_hi = wilson_ci95(k_fix, n_w)
        pred_p = ws["pred_p_sum"] / len(curves)
        pred_V = ws["pred_V_sum"] / len(curves)
        pred_mu = ws["pred_mu_sum"] / len(curves)
        mean_V = ws["sum_visited"] / n_w
        mean_mu = ws["sum_mu"] / n_w
        pred_lo, pred_hi = binom_predictive_95(n_w, pred_p)
        in_pred = (pred_lo <= k_fix <= pred_hi)
        if not in_pred:
            all_in_pred_ci = False
        # Binomial Pearson chi-square contribution
        exp_k = n_w * pred_p
        chi2_gof += ((k_fix - exp_k) ** 2) / (n_w * pred_p * (1.0 - pred_p))

        print(
            f"{J:4d} | {census_by_J[J]['obs_pairs']:8d} ({census_by_J[J]['exp_pairs']:10.1f}) "
            f"| {k_2:3d} / {k_fix:3d}     | {obs_p:.4f} [{w_lo:.4f}, {w_hi:.4f}] "
            f"| {pred_p:.4f} ([{pred_lo:3d}, {pred_hi:3d}])  "
            f"| {mean_V:6.2f} ({pred_V:6.2f}) | {mean_mu:6.2f} ({pred_mu:6.2f})"
        )

        result[f"J{J}_census_pairs"] = census_by_J[J]["obs_pairs"]
        result[f"J{J}_census_expected"] = round(census_by_J[J]["exp_pairs"], 3)
        result[f"J{J}_census_max_abs_z"] = round(census_by_J[J]["max_abs_z"], 6)
        result[f"J{J}_two_cycles"] = k_2
        result[f"J{J}_fixed_idx_two_cycles"] = k_fix
        result[f"J{J}_same_jump_diff_idx_two_cycles"] = ws["same_jump_diff_idx_two_cycles"]
        result[f"J{J}_bday_two_cycles"] = ws["bday_two_cycles"]
        result[f"J{J}_obs_prob"] = round(obs_p, 6)
        result[f"J{J}_wilson95_lo"] = round(w_lo, 6)
        result[f"J{J}_wilson95_hi"] = round(w_hi, 6)
        result[f"J{J}_model_pred_prob"] = round(pred_p, 6)
        result[f"J{J}_model_pred_cnt_lo"] = pred_lo
        result[f"J{J}_model_pred_cnt_hi"] = pred_hi
        result[f"J{J}_in_pred95"] = in_pred
        result[f"J{J}_mean_visited_V"] = round(mean_V, 3)
        result[f"J{J}_model_pred_V"] = round(pred_V, 3)
        result[f"J{J}_mean_tail_mu"] = round(mean_mu, 3)
        result[f"J{J}_model_pred_mu"] = round(pred_mu, 3)

    result["all_J_in_pred95"] = all_in_pred_ci
    result["chi2_gof_df4"] = round(chi2_gof, 6)
    total_fixed_idx = sum(walk_stats[J]["fixed_idx_two_cycles"] for J in J_LIST)
    result["total_fixed_idx_two_cycles"] = total_fixed_idx
    result["total_same_jump_diff_idx_two_cycles"] = sum(
        walk_stats[J]["same_jump_diff_idx_two_cycles"] for J in J_LIST
    )
    result["total_bday_two_cycles"] = sum(walk_stats[J]["bday_two_cycles"] for J in J_LIST)
    for i, c in enumerate(curves):
        result[f"curve_{i+1}_p"] = c["p"]
        result[f"curve_{i+1}_r"] = c["r"]

    # chi2_gof_df4 < 9.488 is the 95% critical value for df=4 (zero fitted parameters!)
    ok = (
        violations == 0
        and all_in_pred_ci
        and lean_2cyc_checks == total_fixed_idx
        and result["order_stat_theory_two_thirds_in_ci"]
        and chi2_gof < 9.488
        and max_census_abs_z < 3.5
    )
    result["ok"] = ok
    print(f"\nZero-parameter competing-hazard Pearson chi^2 (df=4): {chi2_gof:.4f} (< 9.488 => good fit)")
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
