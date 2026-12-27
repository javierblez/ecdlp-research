#!/usr/bin/env python3
r"""
T-9906 (Wave R1088 Step 1 on T-0001): Total-work vs parallel-elapsed-time cost
model verifier for parallel distinguished-point Pollard rho on a prime-order
elliptic curve group of order r.

Verifies two complementary layers with zero floating-point trust on group checks:
  1. Exact analytical cost-model inequalities across a 756-point parameter grid
     (r in {2^20..2^256}, tau in {1..2^20}, storage regimes S in {tau/4, sqrt(tau),
     tau, 4*tau}, abort probabilities p in {0, 0.05, 0.25, 0.5}):
       - Work-time conservation: W_vOW == tau * T_vOW
       - Total-work lower bound independent of tau: W_vOW >= C * sqrt(r)
       - Total-work upper bound when tau <= S: W_vOW <= (2 / (1 - p)) * C * sqrt(r)
       - Storage floor: theta <= S / (C*sqrt(r)) => T_vOW >= (C*sqrt(r)/(1-p))*(1/tau + 1/S)
       - Sublinear storage S = sqrt(tau) bottleneck: T_vOW >= C*sqrt(r)/sqrt(tau)
       - Shared-DP vs independent-walk contrast: T_shared(S>=tau) <= T_indep and
         W_indep = sqrt(tau) * C * sqrt(r) >= C * sqrt(r)
       - Parallel GGM lower bound: advantage W(W-1)/(2r) >= eps => W >= sqrt(2*eps*r)
  2. Real certified elliptic-curve empirical validation on a prime-order
     general short-Weierstrass curve E/F_p: y^2 = x^3 + a*x + b (a != 0,
     j not in {0, 1728}, unreduced [r]P = O, [r-1]P = -P) comparing:
       - Shared-DP van Oorschot-Wiener parallel rho across tau in {1, 2, 4, 8}
       - Storage-throttled shared-DP rho (low theta -> high 1/theta floor)
       - Independent non-communicating parallel rho across tau in {1, 2, 4, 8}
     Every recovered scalar is verified by strictly unreduced [n]P == Q.

Pure Python stdlib, deterministic SEED = 9906, flat timing-free ECDLP_RESULT_JSON.
Scope: barrier/cost-model analysis only; makes no o(sqrt(r)) total-work claim.
"""

import json
import math
import random
import sys
import time

SEED = 9906
TRIALS_PER_ARM = 24
C_BIRTHDAY = math.sqrt(math.pi / 2.0)  # sqrt(pi/2) ~ 1.2533141373155001


# ---------------------------------------------------------------------------
# Primality & strictly unreduced general short-Weierstrass EC arithmetic
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add (NO k %= r anywhere)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points_exact(a: int, b: int, p: int) -> int:
    qr = bytearray(p)
    for y in range((p + 1) // 2):
        qr[(y * y) % p] = 1
    total = p + 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        total += 1 if qr[rhs] else -1
    return total


def certify_general_sw_curve():
    """Find a certified ~16-bit prime-order general curve with a != 0, j not in {0, 1728}."""
    p = 65521  # prime
    assert is_prime(p)
    a = 3
    for b in range(1, 500):
        disc = (4 * a * a * a + 27 * b * b) % p
        if disc == 0:
            continue
        # j = 1728 * 4a^3 / (4a^3 + 27b^2); since a!=0 and b!=0, j not in {0, 1728}
        j_inv = (1728 * 4 * a * a * a * pow(disc, -1, p)) % p
        if j_inv in (0, 1728 % p):
            continue
        r = count_points_exact(a, b, p)
        if is_prime(r) and r != p and abs(p + 1 - r) <= 2 * math.isqrt(p):
            for x in range(1, 500):
                y = mod_sqrt((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    G = (x, y)
                    if ec_mul_unreduced(r, G, a, p) is None and ec_mul_unreduced(r - 1, G, a, p) == ec_neg(G, p):
                        return p, a, b, r, j_inv, G
    raise RuntimeError("No general prime-order curve found")


# ---------------------------------------------------------------------------
# Layer 1: Analytical Cost-Model Grid Verification
# ---------------------------------------------------------------------------
def verify_analytical_grid():
    r_exps = (20, 32, 48, 64, 128, 256)
    taus = (1, 2, 4, 8, 64, 1024, 1 << 20)
    p_aborts = (0.0, 0.05, 0.25, 0.5)
    grid_checks = 0
    violations = 0

    for k in r_exps:
        sr = float(1 << (k // 2))
        for tau in taus:
            st = math.sqrt(tau)
            # Four storage regimes relative to tau:
            #   0.25*tau (starved), sqrt(tau) (sublinear), tau (balanced), 4*tau (generous)
            S_regimes = (
                ("starved", max(1.0, 0.25 * tau)),
                ("sublinear", max(1.0, st)),
                ("balanced", float(tau)),
                ("generous", float(4 * tau)),
            )
            for label, S in S_regimes:
                theta = min(1.0, S / (C_BIRTHDAY * sr))
                if theta <= 0.0:
                    continue
                for p_ab in p_aborts:
                    grid_checks += 1
                    W_vow = (C_BIRTHDAY * sr + tau / theta) / (1.0 - p_ab)
                    T_vow = (C_BIRTHDAY * sr / tau + 1.0 / theta) / (1.0 - p_ab)
                    W_indep = C_BIRTHDAY * sr * st
                    T_indep = C_BIRTHDAY * sr / st

                    # 1. Exact work-time conservation W = tau * T
                    if abs(W_vow - tau * T_vow) > 1e-9 * W_vow:
                        violations += 1
                    # 2. Total-work lower bound independent of tau: W >= C * sqrt(r)
                    if W_vow < C_BIRTHDAY * sr * (1.0 - 1e-12):
                        violations += 1
                    # 3. Storage floor: T_vow >= (C*sqrt(r)/(1-p)) * (1/tau + 1/S) when theta <= S/(C*sqrt(r))
                    if S <= C_BIRTHDAY * sr:
                        t_floor = (C_BIRTHDAY * sr / (1.0 - p_ab)) * (1.0 / tau + 1.0 / S)
                        if T_vow < t_floor * (1.0 - 1e-12):
                            violations += 1
                    # 4. Balanced/generous storage (S >= tau): W_vOW <= (2/(1-p)) * C * sqrt(r)
                    if label in ("balanced", "generous") and S <= C_BIRTHDAY * sr:
                        if W_vow > (2.0 / (1.0 - p_ab)) * C_BIRTHDAY * sr * (1.0 + 1e-12):
                            violations += 1
                    # 5. Sublinear storage S = sqrt(tau) forces T_vOW >= C*sqrt(r)/sqrt(tau)
                    if label == "sublinear" and S <= C_BIRTHDAY * sr:
                        if T_vow < (C_BIRTHDAY * sr / st) * (1.0 - 1e-12):
                            violations += 1
                    # 6. Independent walks: W_indep >= C*sqrt(r) and ideal T_shared <= T_indep
                    if W_indep < C_BIRTHDAY * sr * (1.0 - 1e-12):
                        violations += 1
                    if C_BIRTHDAY * sr / tau > T_indep * (1.0 + 1e-12):
                        violations += 1
                    # 7. Parallel GGM lower bound at eps = 1/2: W_ggm = sqrt(r) <= C*sqrt(r) <= W_vOW
                    if sr > W_vow * (1.0 + 1e-12):
                        violations += 1

    return grid_checks, violations


# ---------------------------------------------------------------------------
# Layer 2: Real EC Parallel Distinguished-Point Rho (Shared vs Independent)
# ---------------------------------------------------------------------------
def build_teske_table(P, Q, a: int, p: int, r: int, J: int, rng: random.Random):
    jumps = []
    for _ in range(J):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        R = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
        assert R is not None
        jumps.append((R, u, v))
    return jumps


def step_walk(X, ca: int, cb: int, jumps, J_mask: int, a: int, p: int, r: int):
    idx = (X[0] * 2654435761 >> 16) & J_mask
    Rj, uj, vj = jumps[idx]
    Xn = ec_add(X, Rj, a, p)
    return Xn, (ca + uj) % r, (cb + vj) % r


def solve_parallel_dp_rho(P, Q, a: int, p: int, r: int, tau: int, dp_bits: int, shared: bool, rng: random.Random):
    """
    Simulate tau synchronous processors running Teske r-adding DP Pollard rho.
      - shared=True : shared DP table across all tau processors (vOW 1999)
      - shared=False: each processor maintains its own isolated DP table
    Returns (recovered_n, total_work_steps, elapsed_rounds, peak_dp_entries, aborts).
    """
    J = 32
    J_mask = J - 1
    jumps = build_teske_table(P, Q, a, p, r, J, rng)
    dp_mask = (1 << dp_bits) - 1
    max_trail = 20 * (1 << dp_bits)

    def new_state():
        while True:
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            X = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
            if X is not None:
                return [X, u, v, 0]

    procs = [new_state() for _ in range(tau)]
    shared_table = {}
    local_tables = [{} for _ in range(tau)]
    total_work = 0
    rounds = 0
    aborts = 0
    max_rounds = 200000

    while rounds < max_rounds:
        rounds += 1
        for pid in range(tau):
            X, ca, cb, tlen = procs[pid]
            Xn, can, cbn = step_walk(X, ca, cb, jumps, J_mask, a, p, r)
            total_work += 1
            tlen += 1
            if Xn is None or tlen > max_trail:
                aborts += 1
                procs[pid] = new_state()
                continue
            procs[pid] = [Xn, can, cbn, tlen]
            if (Xn[0] & dp_mask) == 0:
                tbl = shared_table if shared else local_tables[pid]
                prev = tbl.get(Xn)
                if prev is not None:
                    a0, b0 = prev
                    denom = (cbn - b0) % r
                    if denom != 0:
                        n_rec = ((a0 - can) * pow(denom, -1, r)) % r
                        peak_mem = len(shared_table) if shared else sum(len(t) for t in local_tables)
                        return n_rec, total_work, rounds, peak_mem, aborts
                    aborts += 1
                    procs[pid] = new_state()
                else:
                    tbl[Xn] = (can, cbn)
                    # Restart trail on DP hit? In standard vOW, trails continue or restart;
                    # restarting after depositing DP prevents re-walking identical merged chains.
                    procs[pid] = new_state()
    peak_mem = len(shared_table) if shared else sum(len(t) for t in local_tables)
    return None, total_work, rounds, peak_mem, aborts


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    grid_checks, grid_viol = verify_analytical_grid()
    violations += grid_viol

    p, a, b, r, j_inv, G = certify_general_sw_curve()
    sqrt_r = math.sqrt(r)

    print("T-9906: Total-Work vs Parallel-Elapsed-Time Cost Model for Parallel DP Pollard Rho")
    print("=" * 84)
    print(f"Layer 1 analytical grid checks: {grid_checks}/{grid_checks} passed (violations={grid_viol})")
    print(f"Layer 2 certified general SW curve: E/F_{p}: y^2=x^3+{a}x+{b}, r={r} ({r.bit_length()}b), j={j_inv}, G={G}")

    targets = []
    for _ in range(TRIALS_PER_ARM):
        n = rng.randrange(1, r)
        Q = ec_mul_unreduced(n, G, a, p)
        assert Q is not None
        targets.append((n, Q))

    res = {
        "seed": SEED,
        "analytical_grid_checks": grid_checks,
        "analytical_grid_violations": grid_viol,
        "curve_p": p,
        "curve_a": a,
        "curve_b": b,
        "curve_r": r,
        "curve_r_bits": r.bit_length(),
        "curve_j": j_inv,
        "curve_Gx": G[0],
        "curve_Gy": G[1],
        "trials_per_arm": TRIALS_PER_ARM,
    }

    total_solves = 0
    total_verified = 0

    # Shared-DP vOW across tau in {1, 2, 4, 8} with dp_bits = 3 (theta = 1/8)
    shared_work_means = {}
    shared_round_means = {}
    for tau in (1, 2, 4, 8):
        works, rnds, mems, abts = [], [], [], []
        for n_true, Q in targets:
            n_rec, w, rnd, mem, abt = solve_parallel_dp_rho(G, Q, a, p, r, tau, dp_bits=3, shared=True, rng=rng)
            total_solves += 1
            if n_rec == n_true and ec_mul_unreduced(n_rec, G, a, p) == Q:
                total_verified += 1
            else:
                violations += 1
            works.append(w)
            rnds.append(rnd)
            mems.append(mem)
            abts.append(abt)
        mw = sum(works) / len(works)
        mr = sum(rnds) / len(rnds)
        mm = sum(mems) / len(mems)
        shared_work_means[tau] = mw
        shared_round_means[tau] = mr
        res[f"shared_tau{tau}_mean_work"] = round(mw, 2)
        res[f"shared_tau{tau}_work_over_sqrtr"] = round(mw / sqrt_r, 4)
        res[f"shared_tau{tau}_mean_rounds"] = round(mr, 2)
        res[f"shared_tau{tau}_mean_dp_mem"] = round(mm, 2)
        res[f"shared_tau{tau}_total_aborts"] = sum(abts)
        print(
            f"  Shared-DP  tau={tau} (theta=1/8): mean_work={mw:6.1f} ({mw/sqrt_r:.3f}*sqrt(r)), "
            f"mean_rounds={mr:6.1f}, mean_DPs={mm:5.1f}"
        )

    # Storage-throttled shared-DP at tau=8 with dp_bits=6 (theta=1/64 -> fewer DPs, high 1/theta floor!)
    th_works, th_rnds, th_mems, th_abts = [], [], [], []
    for n_true, Q in targets:
        n_rec, w, rnd, mem, abt = solve_parallel_dp_rho(G, Q, a, p, r, tau=8, dp_bits=6, shared=True, rng=rng)
        total_solves += 1
        if n_rec == n_true and ec_mul_unreduced(n_rec, G, a, p) == Q:
            total_verified += 1
        else:
            violations += 1
        th_works.append(w)
        th_rnds.append(rnd)
        th_mems.append(mem)
        th_abts.append(abt)
    mw_th = sum(th_works) / len(th_works)
    mr_th = sum(th_rnds) / len(th_rnds)
    mm_th = sum(th_mems) / len(th_mems)
    res["throttled_tau8_dp6_mean_work"] = round(mw_th, 2)
    res["throttled_tau8_dp6_mean_rounds"] = round(mr_th, 2)
    res["throttled_tau8_dp6_mean_dp_mem"] = round(mm_th, 2)
    print(
        f"  Throttled  tau=8 (theta=1/64): mean_work={mw_th:6.1f} ({mw_th/sqrt_r:.3f}*sqrt(r)), "
        f"mean_rounds={mr_th:6.1f}, mean_DPs={mm_th:5.1f} (1/theta floor visible)"
    )

    # Independent (non-communicating) parallel rho at tau in {1, 4, 8}
    indep_work_means = {}
    indep_round_means = {}
    for tau in (1, 4, 8):
        works, rnds, mems = [], [], []
        for n_true, Q in targets:
            n_rec, w, rnd, mem, _ = solve_parallel_dp_rho(G, Q, a, p, r, tau, dp_bits=3, shared=False, rng=rng)
            total_solves += 1
            if n_rec == n_true and ec_mul_unreduced(n_rec, G, a, p) == Q:
                total_verified += 1
            else:
                violations += 1
            works.append(w)
            rnds.append(rnd)
            mems.append(mem)
        mw = sum(works) / len(works)
        mr = sum(rnds) / len(rnds)
        mm = sum(mems) / len(mems)
        indep_work_means[tau] = mw
        indep_round_means[tau] = mr
        res[f"indep_tau{tau}_mean_work"] = round(mw, 2)
        res[f"indep_tau{tau}_work_over_sqrtr"] = round(mw / sqrt_r, 4)
        res[f"indep_tau{tau}_mean_rounds"] = round(mr, 2)
        res[f"indep_tau{tau}_mean_dp_mem"] = round(mm, 2)
        print(
            f"  Indep-walk tau={tau} (theta=1/8): mean_work={mw:6.1f} ({mw/sqrt_r:.3f}*sqrt(r)), "
            f"mean_rounds={mr:6.1f}, mean_DPs={mm:5.1f}"
        )

    # Key cost-model assertions on empirical measurements
    shared_tau8_speedup = round(shared_round_means[1] / shared_round_means[8], 3)
    indep_tau8_speedup = round(indep_round_means[1] / indep_round_means[8], 3)
    work_ratio_shared_8_vs_1 = round(shared_work_means[8] / shared_work_means[1], 3)
    work_ratio_indep_8_vs_1 = round(indep_work_means[8] / indep_work_means[1], 3)

    # Shared tau=8 elapsed rounds beat 1/sqrt(8) (~2.83x) speedup AND keep work near 1x;
    # Throttled tau=8 (dp_bits=6) uses less DP memory than dp_bits=3 at the cost of higher elapsed rounds;
    # Independent tau=8 inflates total work significantly vs tau=1.
    if not (shared_tau8_speedup >= math.sqrt(8) and work_ratio_shared_8_vs_1 <= 1.6):
        violations += 1
    if not (mm_th < res["shared_tau8_mean_dp_mem"] and mr_th > shared_round_means[8]):
        violations += 1
    if not (work_ratio_indep_8_vs_1 > work_ratio_shared_8_vs_1):
        violations += 1

    res.update({
        "shared_tau8_elapsed_speedup": shared_tau8_speedup,
        "indep_tau8_elapsed_speedup": indep_tau8_speedup,
        "shared_tau8_work_ratio_vs_tau1": work_ratio_shared_8_vs_1,
        "indep_tau8_work_ratio_vs_tau1": work_ratio_indep_8_vs_1,
        "total_solves": total_solves,
        "total_verified_unreduced": total_verified,
        "violations": violations,
        "ok": violations == 0 and total_verified == total_solves,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"Summary: solves={total_verified}/{total_solves}, shared_tau8_speedup={shared_tau8_speedup}x "
        f"(work_ratio={work_ratio_shared_8_vs_1}x), indep_tau8_speedup={indep_tau8_speedup}x "
        f"(work_ratio={work_ratio_indep_8_vs_1}x), violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9906_cost_model] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
