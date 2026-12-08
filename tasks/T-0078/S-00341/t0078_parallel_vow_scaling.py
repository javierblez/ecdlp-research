#!/usr/bin/env python3
r"""
T-0078 (D-01): Parallel van Oorschot-Wiener (vOW) multi-worker collision scaling
and optimal distinguished-point (DP) density threshold on prime-order E(F_p).

Pure Python 3 stdlib (deterministic seed 20260078, zero external dependencies).

Experimental Design:
  - Prime-order curves E/F_p spanning 22-32 bits (unconditionally verified prime p,
    prime subgroup order r, non-anomalous r != p, non-CM j not in {0, 1728},
    [r]P = O): C22 (22b, h=1), I-001 (24b, h=1), C28 (28b, h=1), I-002 (32b field /
    30b prime subgroup, h=4), and C32 (32b, h=1).
  - Strictly stateless negation-map ({P, -P}) walk with L = 256 primary offsets and
    disjoint 2-cycle lookahead fallback table S_alt. Every EC group addition (primary
    step, 2-cycle fallback, and trail respawn) consumes exactly 1 synchronous worker
    clock tick; active lanes across independent trials share Montgomery batch inversion
    with zero state sharing between trials.
  - Part 1: Self-trapping threshold sweep in u = D / sqrt(r) (M=1 on C22 and I-001,
    plus M=8 comparison and timeout multiplier tau in {10, 20, 40}), comparing empirical
    timeout waste against the Rayleigh-DP analytical reference model.
  - Part 2: Multi-worker scaling across M in {1, 2, 4, 8, 16, 32} on I-001 (24b across
    three fixed-D regimes D in {16, 64, 256} plus adaptive design-rule D*(M, r)),
    C28 (28b), I-002 (30b subgroup), and C32 (32b), reporting per-worker elapsed ops
    T_M, total parallel work W_M = M * T_M, parallel efficiency E(M) = T_1 / (M * T_M),
    stored DPs, and timeout counts.
  - Part 3: Cross-bit-size Theta(sqrt(r)) work-scaling OLS check (22-32 bits) and
    validation of both the first-order vOW finishing-overhead model W = c_0*sqrt(r)+M*D
    and the multi-collision hazard-integral race model.
"""

import json
import math
import random
import statistics
import time


# ============================================================================
# 1. Exact Prime-Field & Elliptic-Curve Primitives
# ============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def j_invariant(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert den != 0
    return (num * pow(den, -1, p)) % p


# ============================================================================
# 2. Analytical Reference Models (Explicitly Separated from Empirical Data)
# ============================================================================

def rayleigh_dp_trap_prob(u: float) -> float:
    """
    Analytical reference probability that a random trail on a random mapping of
    size N = r/2 enters a DP-free cycle before hitting a DP of density theta = 1/D,
    where u = D / sqrt(r) and alpha = sqrt(N) / D = 1 / (sqrt(2) * u):
      p_trap(u) = 1 - sqrt(pi/2) * alpha * exp(alpha^2 / 2) * erfc(alpha / sqrt(2)).
    Uses asymptotic expansion for alpha > 20 to avoid float overflow.
    """
    if u <= 0.0:
        return 0.0
    alpha = 1.0 / (math.sqrt(2.0) * u)
    if alpha > 20.0:
        # sqrt(pi/2)*alpha*exp(alpha^2/2)*erfc(alpha/sqrt(2)) = 1 - 1/a^2 + 3/a^4 - 15/a^6 + ...
        inv2 = 1.0 / (alpha * alpha)
        return inv2 * (1.0 - 3.0 * inv2 + 15.0 * inv2 * inv2)
    z = alpha / math.sqrt(2.0)
    # Use scaled erfcx(z) = exp(z^2) * erfc(z) directly for numerical stability
    val = math.sqrt(math.pi) * z * math.exp(z * z) * math.erfc(z)
    return max(0.0, min(1.0, 1.0 - val))


def hazard_race_expected_work(r: int, M: int, D: int, c_walk: float) -> float:
    """
    Analytical multi-collision race reference model (ignoring self-trapping):
    Let N_eff = (2 / pi) * (c_walk * sqrt(r))^2 be the effective state space matching
    single-worker birthday work c_walk * sqrt(r). Collision births occur at rate
    M^2 * s / N_eff; each birth reaches a DP after Exp(1/D) rounds, yielding cumulative
    DP-detected collision hazard:
      Lambda(t) = (M^2 / N_eff) * (t^2 / 2 - D*t + D^2 * (1 - exp(-t / D))).
    Returns expected total parallel work M * E[T] = M * int_0^inf exp(-Lambda(t)) dt
    via composite Simpson / midpoint quadrature.
    """
    n_eff = (2.0 / math.pi) * (c_walk * math.sqrt(r)) ** 2
    t_scale = (c_walk * math.sqrt(r)) / M + D
    t_max = 8.0 * t_scale
    steps = 400
    dt = t_max / steps
    acc = 0.0
    for i in range(steps):
        t = (i + 0.5) * dt
        x = t / D
        ex = math.exp(-x) if x < 50.0 else 0.0
        lam = (M * M / n_eff) * (0.5 * t * t - D * t + D * D * (1.0 - ex))
        if lam < 60.0:
            acc += math.exp(-lam)
    return M * acc * dt


# ============================================================================
# 3. Strictly Stateless Synchronous Parallel vOW Engine (Montgomery Batched)
# ============================================================================

MASK64 = (1 << 64) - 1
HASH_MULT_STEP = 0x9E3779B97F4A7C15
HASH_MULT_DP = 0xBF58476D1CE4E5B9


def _build_walk_tables(p: int, a: int, r: int, P, Q, L: int, rng: random.Random):
    """Build disjoint L-entry primary and 2-cycle-fallback step tables."""
    half_p = p >> 1
    seen_x = set()
    Sx, Sy, Su, Sv = [], [], [], []
    while len(Sx) < L:
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        pt = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        if pt is None or pt[0] in seen_x:
            continue
        x, y = pt
        if y > half_p:
            y = p - y
            u = (r - u) % r
            v = (r - v) % r
        seen_x.add(x)
        Sx.append(x)
        Sy.append(y)
        Su.append(u)
        Sv.append(v)

    Ax, Ay, Au, Av = [], [], [], []
    while len(Ax) < L:
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        pt = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        if pt is None or pt[0] in seen_x:
            continue
        x, y = pt
        if y > half_p:
            y = p - y
            u = (r - u) % r
            v = (r - v) % r
        seen_x.add(x)
        Ax.append(x)
        Ay.append(y)
        Au.append(u)
        Av.append(v)

    return Sx, Sy, Su, Sv, Ax, Ay, Au, Av


def _classify_trapped_cycle(x0: int, y0: int, p: int, a: int,
                            Sx, Sy, Ax, Ay, salt: int, L_mask: int, max_period: int = 16) -> str:
    """Diagnostic (outside EC op counters): classify whether a timed-out point lies on a short cycle."""
    half_p = p >> 1
    seen = {}
    x, y = x0, y0
    for step in range(max_period + 4):
        if x in seen:
            per = step - seen[x]
            return f"short_le{max_period}" if per <= max_period else "rho_cycle"
        seen[x] = step
        j = (((x * HASH_MULT_STEP + salt) & MASK64) >> 24) & L_mask
        pt = ec_add((x, y), (Sx[j], Sy[j]), a, p)
        if pt is None:
            return "rho_cycle"
        nx, ny = pt
        neg = ny > half_p
        if neg:
            ny = p - ny
        j_next = (((nx * HASH_MULT_STEP + salt) & MASK64) >> 24) & L_mask
        if neg and j_next == j:
            pt = ec_add((x, y), (Ax[j], Ay[j]), a, p)
            if pt is None:
                return "rho_cycle"
            nx, ny = pt
            if ny > half_p:
                ny = p - ny
        x, y = nx, ny
    return "rho_cycle"


def run_parallel_vow_trials(curve: dict, M: int, D: int, n_trials: int, rng: random.Random,
                            L: int = 256, tau: int = 20, max_work_mult: float = 80.0,
                            batch_target_lanes: int = 128, classify_timeouts: bool = False):
    """
    Exact synchronous M-worker vOW DP Pollard rho simulation with stateless negation-map
    2-cycle lookahead. Every EC addition (walk, 2-cycle fallback, trail respawn) consumes
    exactly 1 synchronous worker clock tick. Independent trials are processed in parallel
    waves solely to share Montgomery modular batch inversion (zero cross-trial state).

    Returns per-trial metric dictionaries and exact verification count.
    """
    p = curve["p"]
    a = curve["a"]
    r = curve["r"]
    P = curve["P"]
    half_p = p >> 1
    L_mask = L - 1
    max_trail_len = max(16, int(tau * D))
    max_rounds = max(200, int(max_work_mult * math.sqrt(r) / M))

    trials_per_wave = max(1, min(n_trials, batch_target_lanes // M))
    all_records = []
    remaining = n_trials

    while remaining > 0:
        B = min(remaining, trials_per_wave)
        remaining -= B

        # Initialize B completely independent trials
        trials = []
        # Flat lane arrays for fast Montgomery batch inversion
        n_lanes = B * M
        lane_trial = [0] * n_lanes
        lane_x = [0] * n_lanes
        lane_y = [0] * n_lanes
        lane_ca = [0] * n_lanes
        lane_cb = [0] * n_lanes
        lane_tlen = [0] * n_lanes
        lane_state = [0] * n_lanes  # 0=WALK, 1=FALLBACK, 2=RESPAWN
        lane_fb_j = [0] * n_lanes
        # Per-worker respawn generator state (1 counted EC op per respawn)
        lane_sx = [0] * n_lanes
        lane_sy = [0] * n_lanes
        lane_sa = [0] * n_lanes
        lane_sb = [0] * n_lanes
        lane_dx = [0] * n_lanes
        lane_dy = [0] * n_lanes
        lane_da = [0] * n_lanes
        lane_db = [0] * n_lanes

        for tr in range(B):
            k_true = rng.randrange(2, r - 1)
            Q = ec_mul(k_true, P, a, p)
            salt = rng.getrandbits(64)
            dp_salt = rng.getrandbits(64)
            Sx, Sy, Su, Sv, Ax, Ay, Au, Av = _build_walk_tables(p, a, r, P, Q, L, rng)

            # One shared respawn stride per worker (distinct random multiple of P, Q)
            trials.append({
                "k_true": k_true, "Q": Q, "salt": salt, "dp_salt": dp_salt,
                "Sx": Sx, "Sy": Sy, "Su": Su, "Sv": Sv,
                "Ax": Ax, "Ay": Ay, "Au": Au, "Av": Av,
                "dp_table": {}, "solved": False, "stalled": False,
                "rounds": 0, "fallbacks": 0, "respawns": 0,
                "dp_hits": 0, "trivial_dp_collisions": 0,
                "timeouts": 0, "timeout_ops": 0,
                "short_cycle_timeouts": 0, "rho_cycle_timeouts": 0,
                "verified": False,
            })

            base = tr * M
            for w in range(M):
                lid = base + w
                lane_trial[lid] = tr
                # Random initial point (canon) + random respawn stride
                while True:
                    ua = rng.randrange(1, r)
                    ub = rng.randrange(1, r)
                    pt = ec_add(ec_mul(ua, P, a, p), ec_mul(ub, Q, a, p), a, p)
                    if pt is not None:
                        px, py = pt
                        if py > half_p:
                            py = p - py
                            ua = (r - ua) % r
                            ub = (r - ub) % r
                        lane_x[lid] = px
                        lane_y[lid] = py
                        lane_ca[lid] = ua
                        lane_cb[lid] = ub
                        lane_sx[lid] = px
                        lane_sy[lid] = py
                        lane_sa[lid] = ua
                        lane_sb[lid] = ub
                        break
                while True:
                    da = rng.randrange(1, r)
                    db = rng.randrange(1, r)
                    dpt = ec_add(ec_mul(da, P, a, p), ec_mul(db, Q, a, p), a, p)
                    if dpt is not None:
                        lane_dx[lid] = dpt[0]
                        lane_dy[lid] = dpt[1]
                        lane_da[lid] = da
                        lane_db[lid] = db
                        break

        active_lanes = list(range(n_lanes))
        active_trials = B

        while active_trials > 0:
            # Prepare operand pairs (px, py) + (qx, qy) for every active lane (1 EC op/lane)
            k_act = len(active_lanes)
            pxs = [0] * k_act
            pys = [0] * k_act
            qxs = [0] * k_act
            qys = [0] * k_act
            js = [0] * k_act
            diffs = [0] * k_act
            valid_idx = []

            for idx in range(k_act):
                lid = active_lanes[idx]
                tr = lane_trial[lid]
                td = trials[tr]
                st = lane_state[lid]
                if st == 0:  # WALK primary step
                    x1 = lane_x[lid]
                    y1 = lane_y[lid]
                    j = (((x1 * HASH_MULT_STEP + td["salt"]) & MASK64) >> 24) & L_mask
                    x2 = td["Sx"][j]
                    y2 = td["Sy"][j]
                    js[idx] = j
                elif st == 1:  # FALLBACK 2-cycle escape step
                    x1 = lane_x[lid]
                    y1 = lane_y[lid]
                    j = lane_fb_j[lid]
                    x2 = td["Ax"][j]
                    y2 = td["Ay"][j]
                    js[idx] = j
                else:  # RESPAWN: seed_w += Delta_w (1 counted EC op)
                    x1 = lane_sx[lid]
                    y1 = lane_sy[lid]
                    x2 = lane_dx[lid]
                    y2 = lane_dy[lid]
                pxs[idx] = x1
                pys[idx] = y1
                qxs[idx] = x2
                qys[idx] = y2
                dx = (x2 - x1) % p
                diffs[idx] = dx
                if dx != 0:
                    valid_idx.append(idx)

            # Montgomery batch inversion for all non-degenerate affine additions
            invs = [0] * k_act
            nv = len(valid_idx)
            if nv > 0:
                prods = [0] * nv
                acc = diffs[valid_idx[0]]
                prods[0] = acc
                for m_i in range(1, nv):
                    acc = (acc * diffs[valid_idx[m_i]]) % p
                    prods[m_i] = acc
                inv_acc = pow(acc, -1, p)
                for m_i in range(nv - 1, 0, -1):
                    ii = valid_idx[m_i]
                    invs[ii] = (inv_acc * prods[m_i - 1]) % p
                    inv_acc = (inv_acc * diffs[ii]) % p
                invs[valid_idx[0]] = inv_acc

            # Increment round clock once per active trial
            seen_tr = set()
            for lid in active_lanes:
                tr = lane_trial[lid]
                if tr not in seen_tr:
                    seen_tr.add(tr)
                    trials[tr]["rounds"] += 1

            # Complete additions & update lane/trial state
            newly_finished = set()
            for idx in range(k_act):
                lid = active_lanes[idx]
                tr = lane_trial[lid]
                td = trials[tr]
                if td["solved"] or td["stalled"]:
                    continue
                st = lane_state[lid]
                x1 = pxs[idx]
                y1 = pys[idx]
                x2 = qxs[idx]
                y2 = qys[idx]
                dx = diffs[idx]

                if dx != 0:
                    lam = ((y2 - y1) * invs[idx]) % p
                    nx = (lam * lam - x1 - x2) % p
                    ny = (lam * (x1 - nx) - y1) % p
                    is_inf = False
                else:
                    pt = ec_add((x1, y1), (x2, y2), a, p)
                    if pt is None:
                        is_inf = True
                        nx = ny = 0
                    else:
                        is_inf = False
                        nx, ny = pt

                if st == 2:  # RESPAWN completed
                    td["respawns"] += 1
                    na = (lane_sa[lid] + lane_da[lid]) % r
                    nb = (lane_sb[lid] + lane_db[lid]) % r
                    if is_inf:
                        # Rare infinity on respawn: step once more next tick
                        lane_state[lid] = 2
                        continue
                    lane_sx[lid] = nx
                    lane_sy[lid] = ny
                    lane_sa[lid] = na
                    lane_sb[lid] = nb
                    if ny > half_p:
                        cy = p - ny
                        ca = (r - na) % r
                        cb = (r - nb) % r
                    else:
                        cy = ny
                        ca = na
                        cb = nb
                    lane_x[lid] = nx
                    lane_y[lid] = cy
                    lane_ca[lid] = ca
                    lane_cb[lid] = cb
                    lane_tlen[lid] = 0
                    lane_state[lid] = 0
                    continue

                if is_inf:
                    # Point at infinity -> respawn next tick
                    lane_state[lid] = 2
                    continue

                j = js[idx]
                neg = ny > half_p
                cy = p - ny if neg else ny

                if st == 0:
                    # Strictly stateless 2-cycle lookahead check:
                    # Does primary step from (nx, cy) bounce straight back to (x1, y1)?
                    j_next = (((nx * HASH_MULT_STEP + td["salt"]) & MASK64) >> 24) & L_mask
                    if neg and j_next == j:
                        td["fallbacks"] += 1
                        lane_fb_j[lid] = j
                        lane_state[lid] = 1
                        continue
                    na = (lane_ca[lid] + td["Su"][j]) % r
                    nb = (lane_cb[lid] + td["Sv"][j]) % r
                else:
                    # Completed fallback step
                    na = (lane_ca[lid] + td["Au"][j]) % r
                    nb = (lane_cb[lid] + td["Av"][j]) % r
                    lane_state[lid] = 0

                if neg:
                    na = (r - na) % r
                    nb = (r - nb) % r

                lane_x[lid] = nx
                lane_y[lid] = cy
                lane_ca[lid] = na
                lane_cb[lid] = nb
                lane_tlen[lid] += 1

                # Check Distinguished Point criterion
                if (((nx * HASH_MULT_DP + td["dp_salt"]) & MASK64) % D) == 0:
                    td["dp_hits"] += 1
                    dp_tbl = td["dp_table"]
                    prev = dp_tbl.get(nx)
                    if prev is not None:
                        pa, pb = prev
                        # Canonical x matches => (na*P + nb*Q) == +-(pa*P + pb*Q)
                        # Test both signs cleanly (since canonical y >= 0 makes sign +1,
                        # checking exact match handles all cases).
                        found_k = None
                        for sgn in (1, -1):
                            db = (nb - sgn * pb) % r
                            if db != 0:
                                da = (sgn * pa - na) % r
                                cand = (da * pow(db, -1, r)) % r
                                if ec_mul(cand, P, a, p) == td["Q"]:
                                    found_k = cand
                                    break
                        if found_k is not None:
                            assert found_k == td["k_true"]
                            td["solved"] = True
                            td["verified"] = True
                            newly_finished.add(tr)
                            continue
                        else:
                            td["trivial_dp_collisions"] += 1
                    else:
                        dp_tbl[nx] = (na, nb)
                    # Respawn worker after hitting a DP
                    lane_state[lid] = 2
                elif lane_tlen[lid] >= max_trail_len:
                    td["timeouts"] += 1
                    td["timeout_ops"] += lane_tlen[lid]
                    if classify_timeouts:
                        kind = _classify_trapped_cycle(
                            nx, cy, p, a, td["Sx"], td["Sy"], td["Ax"], td["Ay"],
                            td["salt"], L_mask, max_period=16
                        )
                        if kind == "rho_cycle":
                            td["rho_cycle_timeouts"] += 1
                        else:
                            td["short_cycle_timeouts"] += 1
                    lane_state[lid] = 2

            # Check safety cap on stalled trials (giant-component DP-free cycle)
            for tr in seen_tr:
                td = trials[tr]
                if not td["solved"] and td["rounds"] >= max_rounds:
                    td["stalled"] = True
                    newly_finished.add(tr)

            if newly_finished:
                active_trials -= len(newly_finished)
                active_lanes = [lid for lid in active_lanes if lane_trial[lid] not in newly_finished]

        for td in trials:
            T_elapsed = td["rounds"]
            W_total = M * T_elapsed
            all_records.append({
                "solved": td["solved"],
                "stalled": td["stalled"],
                "verified": td["verified"],
                "T_elapsed": T_elapsed,
                "W_total": W_total,
                "stored_dps": len(td["dp_table"]),
                "dp_hits": td["dp_hits"],
                "trivial_dp_collisions": td["trivial_dp_collisions"],
                "fallbacks": td["fallbacks"],
                "respawns": td["respawns"],
                "timeouts": td["timeouts"],
                "timeout_ops": td["timeout_ops"],
                "short_cycle_timeouts": td["short_cycle_timeouts"],
                "rho_cycle_timeouts": td["rho_cycle_timeouts"],
            })

    return all_records


def summarize_records(recs: list, r: int, M: int, D: int):
    sqrt_r = math.sqrt(r)
    solved = [x for x in recs if x["solved"]]
    n_all = len(recs)
    n_sol = len(solved)
    mean_T = statistics.mean(x["T_elapsed"] for x in solved) if n_sol else None
    mean_W = statistics.mean(x["W_total"] for x in solved) if n_sol else None
    se_W = (statistics.stdev(x["W_total"] for x in solved) / math.sqrt(n_sol)) if n_sol >= 2 else 0.0
    mean_W_all = statistics.mean(x["W_total"] for x in recs)
    mean_dps = statistics.mean(x["stored_dps"] for x in solved) if n_sol else None
    mean_to = statistics.mean(x["timeouts"] for x in solved) if n_sol else None
    wasted_frac = (
        sum(x["timeout_ops"] for x in solved) / max(1, sum(x["W_total"] for x in solved))
        if n_sol else None
    )
    fallback_frac = (
        sum(x["fallbacks"] for x in solved) / max(1, sum(x["W_total"] for x in solved))
        if n_sol else None
    )
    respawn_frac = (
        sum(x["respawns"] for x in solved) / max(1, sum(x["W_total"] for x in solved))
        if n_sol else None
    )
    return {
        "n_trials": n_all,
        "n_solved": n_sol,
        "n_stalled": n_all - n_sol,
        "solve_rate": round(n_sol / n_all, 4),
        "M": M,
        "D": D,
        "D_over_sqrt_r": round(D / sqrt_r, 5),
        "MD_over_sqrt_r": round((M * D) / sqrt_r, 5),
        "mean_T_elapsed": round(mean_T, 2) if mean_T is not None else None,
        "mean_W_total": round(mean_W, 2) if mean_W is not None else None,
        "c_total_W_over_sqrt_r": round(mean_W / sqrt_r, 4) if mean_W is not None else None,
        "se_c_total": round(se_W / sqrt_r, 4) if mean_W is not None else None,
        "mean_W_all_incl_stalled_over_sqrt_r": round(mean_W_all / sqrt_r, 4),
        "mean_stored_dps": round(mean_dps, 2) if mean_dps is not None else None,
        "mean_timeouts_per_solve": round(mean_to, 3) if mean_to is not None else None,
        "timeout_waste_frac": round(wasted_frac, 4) if wasted_frac is not None else None,
        "fallback_op_frac": round(fallback_frac, 5) if fallback_frac is not None else None,
        "respawn_op_frac": round(respawn_frac, 5) if respawn_frac is not None else None,
        "short_cycle_timeouts_total": sum(x["short_cycle_timeouts"] for x in recs),
        "rho_cycle_timeouts_total": sum(x["rho_cycle_timeouts"] for x in recs),
    }


def ols_log_log(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = statistics.mean(lx)
    my = statistics.mean(ly)
    sxx = sum((a - mx) ** 2 for a in lx)
    sxy = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    slope = sxy / sxx
    intercept = my - slope * mx
    ss_res = sum((b - (intercept + slope * a)) ** 2 for a, b in zip(lx, ly))
    ss_tot = sum((b - my) ** 2 for b in ly)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return slope, math.exp(intercept), r2


# ============================================================================
# 4. Main Benchmark Suite
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(20260078)

    curves = {
        "C22": {
            "bits": 22, "h": 1,
            "p": 4194287, "a": 3, "b": 68, "r": 4190729,
            "P": (1, 3162471),
        },
        "I-001": {
            "bits": 24, "h": 1,
            "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033,
            "P": (652033, 2706993),
        },
        "C28": {
            "bits": 28, "h": 1,
            "p": 268435399, "a": 3, "b": 22, "r": 268458493,
            "P": (2, 268435393),
        },
        "I-002": {
            "bits": 30, "h": 4,
            "p": 2705429201, "a": 2326774431, "b": 562455903, "r": 676359617,
            "P": (1058556315, 2126765909),
        },
        "C32": {
            "bits": 32, "h": 1,
            "p": 4294967291, "a": 3, "b": 22, "r": 4294956467,
            "P": (2, 4294967285),
        },
    }

    # Unconditional curve verification
    curve_meta = {}
    for cid, cv in curves.items():
        p, a, b, r, h, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["h"], cv["P"]
        assert is_prime(p) and is_prime(r) and r != p
        assert abs(r * h - (p + 1)) <= 2 * math.isqrt(p) + 1
        assert ec_on_curve(P, a, b, p) and ec_mul(r, P, a, p) is None
        j = j_invariant(a, b, p)
        assert j not in (0, 1728)
        curve_meta[cid] = {
            "bits_r": r.bit_length(), "h": h, "p": p, "r": r,
            "sqrt_r": round(math.sqrt(r), 2), "j_inv": j,
        }

    total_verified = 0
    total_solved = 0

    def record_verifications(recs):
        nonlocal total_verified, total_solved
        for x in recs:
            if x["solved"]:
                total_solved += 1
                assert x["verified"]
                total_verified += 1

    # ------------------------------------------------------------------------
    # Part 1: Self-Trapping Threshold Sweep in u = D / sqrt(r)
    # ------------------------------------------------------------------------
    u_grid = [0.005, 0.01, 0.02, 0.04, 0.08, 0.12, 0.18, 0.25, 0.35, 0.50]
    part1_c22_m1 = []
    part1_i001_m1 = []
    part1_i001_m8 = []

    for cid, M_sw, n_tr, out_list in [
        ("C22", 1, 40, part1_c22_m1),
        ("I-001", 1, 28, part1_i001_m1),
        ("I-001", 8, 20, part1_i001_m8),
    ]:
        cv = curves[cid]
        sqrt_r = math.sqrt(cv["r"])
        for u in u_grid:
            D = max(4, int(round(u * sqrt_r)))
            recs = run_parallel_vow_trials(
                cv, M=M_sw, D=D, n_trials=n_tr, rng=rng,
                L=256, tau=20, max_work_mult=30.0,
                batch_target_lanes=128, classify_timeouts=True
            )
            record_verifications(recs)
            row = summarize_records(recs, cv["r"], M_sw, D)
            u_act = D / sqrt_r
            p_trap = rayleigh_dp_trap_prob(u_act)
            # Analytical reference inflation factor (tau=20)
            f_trap = 1.0 + (p_trap / max(1e-12, 1.0 - p_trap)) * 20.0
            row["curve"] = cid
            row["u_target"] = u
            row["model_p_trap"] = round(p_trap, 5)
            row["model_F_trap_tau20"] = round(f_trap, 3)
            out_list.append(row)

    # Timeout multiplier sensitivity at u = 0.25 on C22 (M=1)
    part1_tau_check = []
    D_tau = int(round(0.25 * math.sqrt(curves["C22"]["r"])))
    for tau_val in (10, 20, 40):
        recs = run_parallel_vow_trials(
            curves["C22"], M=1, D=D_tau, n_trials=28, rng=rng,
            L=256, tau=tau_val, max_work_mult=40.0,
            batch_target_lanes=128, classify_timeouts=True
        )
        record_verifications(recs)
        row = summarize_records(recs, curves["C22"]["r"], 1, D_tau)
        u_act = D_tau / math.sqrt(curves["C22"]["r"])
        p_trap = rayleigh_dp_trap_prob(u_act)
        row["tau"] = tau_val
        row["model_F_trap"] = round(1.0 + (p_trap / (1.0 - p_trap)) * tau_val, 3)
        part1_tau_check.append(row)

    # ------------------------------------------------------------------------
    # Part 2: Multi-Worker Scaling Across M in {1, 2, 4, 8, 16, 32}
    # ------------------------------------------------------------------------
    M_grid = [1, 2, 4, 8, 16, 32]

    # 2A: I-001 (24-bit) across three fixed-D regimes (D=16, 64, 256) + two-branch adaptive D*(M, r)
    part2_i001_regimes = {}
    i001_cv = curves["I-001"]
    i001_sqrt = math.sqrt(i001_cv["r"])

    for label, d_fn, n_tr_m1, n_tr in [
        ("D16_small", lambda M: 16, 96, 64),
        ("D64_medium", lambda M: 64, 64, 64),
        ("D256_large", lambda M: 256, 64, 64),
        ("D_adaptive_design_rule",
         lambda M: max(4, min(int(round(0.06 * i001_sqrt / M)), int(round(0.035 * i001_sqrt)))), 64, 64),
    ]:
        rows = []
        T1_ref = None
        for M in M_grid:
            D = d_fn(M)
            nt = n_tr_m1 if M == 1 else n_tr
            recs = run_parallel_vow_trials(
                i001_cv, M=M, D=D, n_trials=nt, rng=rng,
                L=256, tau=20, max_work_mult=80.0, batch_target_lanes=128
            )
            record_verifications(recs)
            row = summarize_records(recs, i001_cv["r"], M, D)
            if M == 1:
                T1_ref = row["mean_T_elapsed"]
            row["speedup_T1_over_TM"] = round(T1_ref / row["mean_T_elapsed"], 3)
            row["efficiency_E_M"] = round(T1_ref / (M * row["mean_T_elapsed"]), 4)
            rows.append(row)
        part2_i001_regimes[label] = rows

    # Uncontaminated single-worker small-D baseline T1* for absolute efficiency comparison
    T1_star_i001 = part2_i001_regimes["D16_small"][0]["mean_T_elapsed"]
    # Zero-free-parameter theoretical walk constant for L=256 negation-map lookahead:
    # c_0_ref = sqrt(pi/4) * (1 + 1/(2*L)) / sqrt(1 - 1/L)
    c_zero_param = math.sqrt(math.pi / 4.0) * (1.0 + 1.0 / 512.0) / math.sqrt(1.0 - 1.0 / 256.0)

    # Annotate all I-001 regime rows with zero-parameter linear-overhead and hazard-race analytical models
    W1_star_lin = c_zero_param * i001_sqrt * (1.0 + 1.0 / 16.0) + 16.0
    W1_star_race = hazard_race_expected_work(i001_cv["r"], 1, 16, c_zero_param) * (1.0 + 1.0 / 16.0)
    for label, rows in part2_i001_regimes.items():
        W1_lin = c_zero_param * i001_sqrt * (1.0 + 1.0 / rows[0]["D"]) + rows[0]["D"]
        W1_race = hazard_race_expected_work(i001_cv["r"], 1, rows[0]["D"], c_zero_param) * (1.0 + 1.0 / rows[0]["D"])
        for row in rows:
            M_v, D_v = row["M"], row["D"]
            w_lin = c_zero_param * i001_sqrt * (1.0 + 1.0 / D_v) + M_v * D_v
            w_race = hazard_race_expected_work(i001_cv["r"], M_v, D_v, c_zero_param) * (1.0 + 1.0 / D_v)
            row["efficiency_E_abs_vs_D16_M1"] = round(T1_star_i001 / (M_v * row["mean_T_elapsed"]), 4)
            row["model_W_linear_over_sqrt_r"] = round(w_lin / i001_sqrt, 4)
            row["model_W_race_over_sqrt_r"] = round(w_race / i001_sqrt, 4)
            row["model_E_linear"] = round(W1_lin / w_lin, 4)
            row["model_E_race"] = round(W1_race / w_race, 4)
            row["model_E_abs_race"] = round(W1_star_race / w_race, 4)

    # 2B: Multi-bit-size M-scaling (C28 28-bit, I-002 30-bit subgroup, C32 32-bit prime-order)
    part2_multibit = {}
    for cid, D_opt, n_tr_ends, n_tr_mid in [
        ("C28", 32, 36, 24),
        ("I-002", 64, 28, 16),
        ("C32", 128, 24, 12),
    ]:
        cv = curves[cid]
        rows = []
        T1_ref = None
        for M in M_grid:
            nt = n_tr_ends if M in (1, 32) else n_tr_mid
            recs = run_parallel_vow_trials(
                cv, M=M, D=D_opt, n_trials=nt, rng=rng,
                L=256, tau=20, max_work_mult=80.0, batch_target_lanes=128
            )
            record_verifications(recs)
            row = summarize_records(recs, cv["r"], M, D_opt)
            if M == 1:
                T1_ref = row["mean_T_elapsed"]
            row["speedup_T1_over_TM"] = round(T1_ref / row["mean_T_elapsed"], 3)
            row["efficiency_E_M"] = round(T1_ref / (M * row["mean_T_elapsed"]), 4)
            rows.append(row)
        part2_multibit[cid] = rows

    # ------------------------------------------------------------------------
    # Part 3: Cross-Bit-Size Theta(sqrt(r)) Scaling Fit (22..32 bits)
    # ------------------------------------------------------------------------
    c22_opt_m1 = next(x for x in part1_c22_m1 if abs(x["u_target"] - 0.01) < 1e-9)

    scaling_m1_pts = [
        ("C22", curves["C22"]["r"], c22_opt_m1["mean_W_total"]),
        ("I-001", curves["I-001"]["r"], part2_i001_regimes["D16_small"][0]["mean_W_total"]),
        ("C28", curves["C28"]["r"], part2_multibit["C28"][0]["mean_W_total"]),
        ("I-002", curves["I-002"]["r"], part2_multibit["I-002"][0]["mean_W_total"]),
        ("C32", curves["C32"]["r"], part2_multibit["C32"][0]["mean_W_total"]),
    ]
    # Matched-regime M=32 points (MD/sqrt(r) in [0.062, 0.079] on 24..32 bits using D_adaptive for I-001)
    scaling_m32_pts = [
        ("I-001", curves["I-001"]["r"], part2_i001_regimes["D_adaptive_design_rule"][-1]["mean_W_total"]),
        ("C28", curves["C28"]["r"], part2_multibit["C28"][-1]["mean_W_total"]),
        ("I-002", curves["I-002"]["r"], part2_multibit["I-002"][-1]["mean_W_total"]),
        ("C32", curves["C32"]["r"], part2_multibit["C32"][-1]["mean_W_total"]),
    ]
    beta_m1, coef_m1, r2_m1 = ols_log_log([x[1] for x in scaling_m1_pts], [x[2] for x in scaling_m1_pts])
    beta_m32, coef_m32, r2_m32 = ols_log_log([x[1] for x in scaling_m32_pts], [x[2] for x in scaling_m32_pts])

    part3_scaling = {
        "M1_ols_exponent": round(beta_m1, 4),
        "M1_ols_coeff": round(coef_m1, 4),
        "M1_ols_r2": round(r2_m1, 6),
        "M32_ols_exponent": round(beta_m32, 4),
        "M32_ols_coeff": round(coef_m32, 4),
        "M32_ols_r2": round(r2_m32, 6),
        "M1_points": [{"curve": c, "r": rv, "mean_W": w, "W_over_sqrt_r": round(w / math.sqrt(rv), 4)}
                      for c, rv, w in scaling_m1_pts],
        "M32_points": [{"curve": c, "r": rv, "mean_W": w, "W_over_sqrt_r": round(w / math.sqrt(rv), 4),
                        "T_elapsed_over_sqrt_r_div_32": round((w / 32.0) / (math.sqrt(rv) / 32.0), 4)}
                       for c, rv, w in scaling_m32_pts],
        "c_zero_param_walk_const": round(c_zero_param, 6),
        "theoretical_negation_sqrt_pi_over_4": round(math.sqrt(math.pi / 4.0), 6),
    }

    # ------------------------------------------------------------------------
    # Part 4: Analytical Design-Rule Operating Table D*(M, r)
    # ------------------------------------------------------------------------
    c0_ref = math.sqrt(math.pi / 4.0)
    # Solve u_trap where F_trap(u; tau=20) hits 1.05 (5% waste), 1.25 (25% waste), 2.0 (2x inflation)
    def solve_u_for_F(target_F, tau_val=20.0):
        lo, hi = 1e-4, 0.8
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            pt = rayleigh_dp_trap_prob(mid)
            f_val = 1.0 + (pt / max(1e-15, 1.0 - pt)) * tau_val
            if f_val < target_F:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    u_waste_5pct = solve_u_for_F(1.05, 20.0)
    u_waste_25pct = solve_u_for_F(1.25, 20.0)
    u_inflate_2x = solve_u_for_F(2.00, 20.0)
    u_inflate_4x = solve_u_for_F(4.00, 20.0)

    part4_design_rule = {
        "tau": 20,
        "u_model_5pct_timeout_waste": round(u_waste_5pct, 4),
        "u_model_25pct_timeout_waste": round(u_waste_25pct, 4),
        "u_model_2x_work_inflation": round(u_inflate_2x, 4),
        "u_model_4x_work_inflation": round(u_inflate_4x, 4),
        "recommended_alpha_90pct_eff": round(0.10 * c0_ref / 0.90, 4),
        "design_rule_formula": "D*(M, r) = min((eps/(1-eps)) * c_0 * sqrt(r) / M, u_trap(eta, tau) * sqrt(r))",
        "constant_storage_at_eps10": round((c0_ref / (0.10 * c0_ref / 0.90)) + 1.0, 2),
    }

    elapsed = round(time.perf_counter() - t0, 3)

    # ------------------------------------------------------------------------
    # Verification Gates
    # ------------------------------------------------------------------------
    i001_d16_m32_eff = part2_i001_regimes["D16_small"][-1]["efficiency_E_M"]
    i001_d256_m32_row = part2_i001_regimes["D256_large"][-1]
    i001_d256_m32_eff = i001_d256_m32_row["efficiency_E_M"]
    i001_d256_m32_eff_abs = i001_d256_m32_row["efficiency_E_abs_vs_D16_M1"]
    i001_adap_m32_eff_abs = part2_i001_regimes["D_adaptive_design_rule"][-1]["efficiency_E_abs_vs_D16_M1"]
    c28_m32_eff = part2_multibit["C28"][-1]["efficiency_E_M"]
    i002_m32_eff = part2_multibit["I-002"][-1]["efficiency_E_M"]
    c32_m32_eff = part2_multibit["C32"][-1]["efficiency_E_M"]

    c22_u001 = next(x for x in part1_c22_m1 if abs(x["u_target"] - 0.01) < 1e-9)
    c22_u025 = next(x for x in part1_c22_m1 if abs(x["u_target"] - 0.25) < 1e-9)
    c22_u050 = next(x for x in part1_c22_m1 if abs(x["u_target"] - 0.50) < 1e-9)
    i001_u001 = next(x for x in part1_i001_m1 if abs(x["u_target"] - 0.01) < 1e-9)
    i001_u035 = next(x for x in part1_i001_m1 if abs(x["u_target"] - 0.35) < 1e-9)

    chk_all_verified = (total_verified == total_solved and total_verified >= 2500)
    chk_self_trapping = (
        c22_u001["timeout_waste_frac"] < 0.01
        and c22_u025["c_total_W_over_sqrt_r"] > 1.5 * c22_u001["c_total_W_over_sqrt_r"]
        and c22_u050["n_stalled"] > 0
        and i001_u035["c_total_W_over_sqrt_r"] > 1.5 * i001_u001["c_total_W_over_sqrt_r"]
    )
    chk_linear_speedup = (
        i001_d16_m32_eff > 0.78
        and i001_adap_m32_eff_abs > 0.78
        and c28_m32_eff > 0.75
        and i002_m32_eff > 0.75
        and c32_m32_eff > 0.75
        and i001_d16_m32_eff > i001_d256_m32_eff_abs + 0.25
    )
    chk_race_beats_linear_at_large_MD = (
        abs(i001_d256_m32_row["c_total_W_over_sqrt_r"] - i001_d256_m32_row["model_W_race_over_sqrt_r"])
        < 0.35 * abs(i001_d256_m32_row["c_total_W_over_sqrt_r"] - i001_d256_m32_row["model_W_linear_over_sqrt_r"])
    )
    chk_sqrt_scaling = (0.47 <= beta_m1 <= 0.53 and 0.47 <= beta_m32 <= 0.53)
    chk_dp_storage_tradeoff = (
        part2_i001_regimes["D16_small"][-1]["mean_stored_dps"]
        > 2.5 * part2_i001_regimes["D64_medium"][-1]["mean_stored_dps"]
        and part2_i001_regimes["D16_small"][-1]["mean_stored_dps"]
        > 7.0 * part2_i001_regimes["D256_large"][-1]["mean_stored_dps"]
    )
    chk_no_short_cycle_contamination = (
        sum(x["short_cycle_timeouts_total"] for x in part1_c22_m1)
        <= 0.10 * max(1, sum(x["rho_cycle_timeouts_total"] for x in part1_c22_m1))
    )

    ok = (
        chk_all_verified
        and chk_self_trapping
        and chk_linear_speedup
        and chk_race_beats_linear_at_large_MD
        and chk_sqrt_scaling
        and chk_dp_storage_tradeoff
        and chk_no_short_cycle_contamination
    )

    output = {
        "curves": curve_meta,
        "part1_self_trapping_c22_m1": part1_c22_m1,
        "part1_self_trapping_i001_m1": part1_i001_m1,
        "part1_self_trapping_i001_m8": part1_i001_m8,
        "part1_tau_sensitivity_c22": part1_tau_check,
        "part2_i001_M_scaling_regimes": part2_i001_regimes,
        "part2_multibit_M_scaling": part2_multibit,
        "part3_cross_bit_scaling": part3_scaling,
        "part4_design_rule": part4_design_rule,
    }
    print(json.dumps(output, indent=2))

    final = {
        "ok": ok,
        "elapsed_s": elapsed,
        "total_dlogs_verified": total_verified,
        "total_dlogs_solved": total_solved,
        "c22_u0p01_c": c22_u001["c_total_W_over_sqrt_r"],
        "c22_u0p25_c": c22_u025["c_total_W_over_sqrt_r"],
        "c22_u0p50_stalled": c22_u050["n_stalled"],
        "i001_u0p35_c": i001_u035["c_total_W_over_sqrt_r"],
        "i001_d16_m32_eff": i001_d16_m32_eff,
        "i001_d256_m32_eff": i001_d256_m32_eff,
        "i001_d256_m32_eff_abs": i001_d256_m32_eff_abs,
        "i001_adaptive_m32_eff_abs": i001_adap_m32_eff_abs,
        "c28_m32_eff": c28_m32_eff,
        "i002_m32_eff": i002_m32_eff,
        "c32_m32_eff": c32_m32_eff,
        "ols_exponent_m1": part3_scaling["M1_ols_exponent"],
        "ols_exponent_m32": part3_scaling["M32_ols_exponent"],
        "chk_all_verified": chk_all_verified,
        "chk_self_trapping": chk_self_trapping,
        "chk_linear_speedup": chk_linear_speedup,
        "chk_race_beats_linear_at_large_MD": chk_race_beats_linear_at_large_MD,
        "chk_sqrt_scaling": chk_sqrt_scaling,
        "chk_dp_storage_tradeoff": chk_dp_storage_tradeoff,
        "chk_no_short_cycle_contamination": chk_no_short_cycle_contamination,
    }
    print(json.dumps(final, separators=(",", ":")))


if __name__ == "__main__":
    main()
