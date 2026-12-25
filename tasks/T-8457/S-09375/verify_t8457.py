#!/usr/bin/env python3
"""Self-contained pure-stdlib experiment for T-8457:
Locating the true Pollard Kangaroo cost constant across jump-table laws
(32-entry power-of-two multiset vs. broad non-power-of-two integer table)
and start conventions (tame start at W vs. floor(W/2)) on the inline 40-bit
curve E: y^2 = x^3 + 2 over F_p (p = 1099511626771, r = 1099510182553).
"""

import json
import math
import random
import sys
import time

# Inline 40-bit prime-order curve parameters from T-8457
P = 1099511626771
A_COEF = 0
B_COEF = 2
R = 1099510182553
G = (4, 1034432963889)

W_BITS_LIST = (16, 18, 20)
MU_SPECS = (
    ("mu_s8", 1, 8),   # sqrt(W) / 8
    ("mu_s2", 1, 2),   # sqrt(W) / 2
    ("mu_2s", 2, 1),   # 2 * sqrt(W)
)
STARTS = ("endW", "midW")
FAMILIES = ("pow2", "broad")
TRIALS_PER_CELL = 40
CAP_MULT = 12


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


def on_curve(pt: tuple[int, int] | None) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A_COEF * x + B_COEF)) % P == 0


def ec_add_aff(
    p1: tuple[int, int] | None, p2: tuple[int, int] | None
) -> tuple[int, int] | None:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt: tuple[int, int] | None) -> tuple[int, int] | None:
    """Unreduced binary double-and-add (never reduces k mod R)."""
    assert k >= 0
    if k == 0 or pt is None:
        return None
    acc: tuple[int, int] | None = None
    base = pt
    while k > 0:
        if k & 1:
            acc = ec_add_aff(acc, base)
        base = ec_add_aff(base, base)
        k >>= 1
    return acc


def build_pow2_table(mu: int) -> list[int]:
    """Deterministic 32-entry multiset of powers of two with exact mean = mu and gcd = 1."""
    assert mu >= 16 and (mu & (mu - 1)) == 0
    m = mu.bit_length() - 1
    # Include all powers 2^0 .. 2^{m+1} once so gcd = 1 (parity coverage) and full span
    base = [1 << j for j in range(m + 2)]
    target_sum = 32 * mu
    rem_slots = 32 - len(base)
    rem_sum = target_sum - sum(base)
    assert rem_slots > 0 and rem_sum >= rem_slots
    # Greedily fill remaining slots with powers of two in {2^0 .. 2^{m+2}} so exact sum == 32*mu
    max_pow = 1 << (m + 2)
    extra: list[int] = []
    for slots_left in range(rem_slots, 0, -1):
        # Need extra_i + (slots_left - 1) * 1 <= rem_sum and extra_i <= max_pow
        val = max_pow
        while val > 1 and (val + (slots_left - 1) > rem_sum):
            val >>= 1
        extra.append(val)
        rem_sum -= val
    assert rem_sum == 0, f"pow2 table remainder {rem_sum} for mu={mu}"
    tbl = sorted(base + extra)
    assert len(tbl) == 32 and sum(tbl) == 32 * mu
    assert all((v & (v - 1)) == 0 for v in tbl)
    assert math.gcd(*tbl) == 1
    return tbl


def build_broad_table(mu: int) -> list[int]:
    """Deterministic 32-entry broad non-power-of-two integer table around mu with exact mean = mu."""
    assert mu >= 16
    # Construct 16 symmetric pairs (mu - d, mu + d) in [3, 2*mu - 3] avoiding powers of two
    used: set[int] = set()
    tbl: list[int] = []
    for i in range(1, 17):
        delta = max(1, (i * (mu - 3)) // 16)
        # Adjust delta slightly to ensure both mu-delta and mu+delta are non-pow2 and unused
        found = False
        for shift in range(mu):
            for sign in (1, -1):
                cand_d = delta + sign * shift
                if cand_d <= 0 or cand_d >= mu - 1:
                    continue
                lo = mu - cand_d
                hi = mu + cand_d
                if lo in used or hi in used:
                    continue
                if (lo & (lo - 1)) == 0 or (hi & (hi - 1)) == 0:
                    continue
                used.add(lo)
                used.add(hi)
                tbl.append(lo)
                tbl.append(hi)
                found = True
                break
            if found:
                break
        assert found, f"Could not construct broad table pair {i} for mu={mu}"
    tbl.sort()
    assert len(tbl) == 32 and sum(tbl) == 32 * mu
    assert all((v & (v - 1)) != 0 for v in tbl)
    assert math.gcd(*tbl) == 1
    return tbl


def table_cv(tbl: list[int]) -> float:
    mean = sum(tbl) / len(tbl)
    var = sum((x - mean) ** 2 for x in tbl) / len(tbl)
    return math.sqrt(var) / mean


def run_sequential_single(
    Q: tuple[int, int],
    tame_start_pt: tuple[int, int],
    tame_start_dist: int,
    jump_dists: list[int],
    jump_pts: list[tuple[int, int]],
    dp_mask: int,
    cap: int,
    salt: int,
) -> tuple[bool, int | None, int]:
    """Exact sequential affine reference kangaroo for cross-checking batch inversion."""
    tx, ty = tame_start_pt
    td = tame_start_dist
    wx, wy = Q
    wd = 0
    dp_tame: dict[int, int] = {}
    dp_wild: dict[int, int] = {}
    if (tx & dp_mask) == 0:
        dp_tame[tx] = td
    if (wx & dp_mask) == 0:
        if wx in dp_tame:
            return True, dp_tame[wx] - wd, 0
        dp_wild[wx] = wd

    steps = 0
    while steps < cap:
        # Tame step
        j = (((tx ^ salt) * 0x9E3779B97F4A7C15) >> 48) & 31
        nxt = ec_add_aff((tx, ty), jump_pts[j])
        steps += 1
        td += jump_dists[j]
        if nxt is not None:
            tx, ty = nxt
            if (tx & dp_mask) == 0:
                if tx in dp_wild:
                    return True, td - dp_wild[tx], steps
                dp_tame[tx] = td
        if steps >= cap:
            break
        # Wild step
        j = (((wx ^ salt) * 0x9E3779B97F4A7C15) >> 48) & 31
        nxt = ec_add_aff((wx, wy), jump_pts[j])
        steps += 1
        wd += jump_dists[j]
        if nxt is not None:
            wx, wy = nxt
            if (wx & dp_mask) == 0:
                if wx in dp_tame:
                    return True, dp_tame[wx] - wd, steps
                dp_wild[wx] = wd
    return False, None, steps


def run_cell_batched(
    W: int,
    start_kind: str,
    jump_dists: list[int],
    jump_pts: list[tuple[int, int]],
    dp_mask: int,
    cap: int,
    keys: list[int],
    Q_pts: list[tuple[int, int]],
    salts: list[int],
) -> tuple[list[bool], list[int | None], list[int]]:
    """Run all trials in a cell simultaneously using exact Montgomery batch inversion
    (100% bit-for-bit identical to sequential affine alternating tame/wild steps)."""
    m = len(keys)
    tame_start_dist = W if start_kind == "endW" else (W // 2)
    tame_start_pt = ec_mul_unreduced(tame_start_dist, G)
    assert tame_start_pt is not None

    jx_arr = [pt[0] for pt in jump_pts]
    jy_arr = [pt[1] for pt in jump_pts]

    tx = [tame_start_pt[0]] * m
    ty = [tame_start_pt[1]] * m
    td = [tame_start_dist] * m

    wx = [pt[0] for pt in Q_pts]
    wy = [pt[1] for pt in Q_pts]
    wd = [0] * m

    dp_tame: list[dict[int, int]] = [{} for _ in range(m)]
    dp_wild: list[dict[int, int]] = [{} for _ in range(m)]
    solved = [False] * m
    cand_k: list[int | None] = [None] * m
    steps = [0] * m
    active: list[int] = []

    for i in range(m):
        if (tx[i] & dp_mask) == 0:
            dp_tame[i][tx[i]] = td[i]
        if (wx[i] & dp_mask) == 0:
            if wx[i] in dp_tame[i]:
                solved[i] = True
                cand_k[i] = dp_tame[i][wx[i]] - wd[i]
                continue
            dp_wild[i][wx[i]] = wd[i]
        active.append(i)

    p = P
    mul_const = 0x9E3779B97F4A7C15

    def batch_step(
        cur_x: list[int],
        cur_y: list[int],
        cur_d: list[int],
        my_dp: list[dict[int, int]],
        other_dp: list[dict[int, int]],
        is_tame: bool,
        act: list[int],
    ) -> list[int]:
        if not act:
            return act
        # Select jumps and collect dx for Montgomery batch inversion
        n_act = len(act)
        chosen_j = [0] * n_act
        dxs = [0] * n_act
        normal_pos: list[int] = []
        prefix = [1] * (n_act + 1)
        prod = 1
        for pos, i in enumerate(act):
            xi = cur_x[i]
            j = (((xi ^ salts[i]) * mul_const) >> 48) & 31
            chosen_j[pos] = j
            dx = (jx_arr[j] - xi) % p
            dxs[pos] = dx
            if dx != 0:
                normal_pos.append(pos)
                prefix[pos] = prod
                prod = (prod * dx) % p

        inv_prod = pow(prod, -1, p) if normal_pos else 0
        invs = [0] * n_act
        for pos in reversed(normal_pos):
            invs[pos] = (inv_prod * prefix[pos]) % p
            inv_prod = (inv_prod * dxs[pos]) % p

        next_act: list[int] = []
        for pos, i in enumerate(act):
            j = chosen_j[pos]
            steps[i] += 1
            cur_d[i] += jump_dists[j]
            xi = cur_x[i]
            yi = cur_y[i]
            jxi = jx_arr[j]
            jyi = jy_arr[j]
            dx = dxs[pos]
            if dx != 0:
                lam = ((jyi - yi) * invs[pos]) % p
                x3 = (lam * lam - xi - jxi) % p
                y3 = (lam * (xi - x3) - yi) % p
            else:
                nxt = ec_add_aff((xi, yi), jump_pts[j])
                if nxt is None:
                    if steps[i] < cap:
                        next_act.append(i)
                    continue
                x3, y3 = nxt
            cur_x[i] = x3
            cur_y[i] = y3
            if (x3 & dp_mask) == 0:
                if x3 in other_dp[i]:
                    solved[i] = True
                    cand_k[i] = (cur_d[i] - other_dp[i][x3]) if is_tame else (other_dp[i][x3] - cur_d[i])
                    continue
                my_dp[i][x3] = cur_d[i]
            if steps[i] < cap:
                next_act.append(i)
        return next_act

    while active:
        active = batch_step(tx, ty, td, dp_tame, dp_wild, True, active)
        if not active:
            break
        active = batch_step(wx, wy, wd, dp_wild, dp_tame, False, active)

    return solved, cand_k, steps


def main() -> None:
    t0 = time.perf_counter()

    # 1. Certify inline 40-bit prime-order curve with UNREDUCED [r]G = O & [r-1]G = -G
    assert is_prime(P) and is_prime(R)
    assert on_curve(G)
    assert ec_mul_unreduced(R, G) is None
    assert ec_mul_unreduced(R - 1, G) == (G[0], (-G[1]) % P)

    # Precompute jump tables & jump curve points for every (W, mu, family)
    # and run the full 36-cell experiment (40 trials/cell = 1,440 trials)
    rng = random.Random(8457)

    # Generate shared deterministic keys, target points Q, and per-trial salts per W
    # (pairing across start conventions and jump-table families for low-variance comparison!)
    keys_by_W: dict[int, list[int]] = {}
    Q_by_W: dict[int, list[tuple[int, int]]] = {}
    salts_by_W: dict[int, list[int]] = {}
    for wb in W_BITS_LIST:
        W = 1 << wb
        ks = [rng.randrange(1, W) for _ in range(TRIALS_PER_CELL)]
        Qs: list[tuple[int, int]] = []
        for k in ks:
            pt = ec_mul_unreduced(k, G)
            assert pt is not None
            Qs.append(pt)
        keys_by_W[wb] = ks
        Q_by_W[wb] = Qs
        salts_by_W[wb] = [rng.getrandbits(64) for _ in range(TRIALS_PER_CELL)]

    res: dict[str, int | float | str] = {
        "seed": 8457,
        "p": P,
        "r": R,
        "Gx": G[0],
        "Gy": G[1],
        "cert_unreduced_rG_is_O": 1,
        "cert_unreduced_rm1G_is_negG": 1,
        "trials_per_cell": TRIALS_PER_CELL,
        "cap_mult": CAP_MULT,
        "cells_total": len(W_BITS_LIST) * len(MU_SPECS) * len(STARTS) * len(FAMILIES),
    }

    total_trials = 0
    total_solved = 0
    total_verified = 0
    batch_seq_cross_checks = 0

    for wb in W_BITS_LIST:
        W = 1 << wb
        sqrt_W = 1 << (wb // 2)
        d_dp = max(1, (wb // 2) - 5)
        dp_mask = (1 << d_dp) - 1
        cap = CAP_MULT * sqrt_W

        ks = keys_by_W[wb]
        Qs = Q_by_W[wb]
        salts = salts_by_W[wb]

        for mu_tag, num, den in MU_SPECS:
            mu = (sqrt_W * num) // den
            tables = {
                "pow2": build_pow2_table(mu),
                "broad": build_broad_table(mu),
            }
            for fam in FAMILIES:
                jd = tables[fam]
                jpts: list[tuple[int, int]] = []
                for dist in jd:
                    pt = ec_mul_unreduced(dist, G)
                    assert pt is not None
                    jpts.append(pt)
                cv_val = table_cv(jd)

                for st_kind in STARTS:
                    solved_arr, cand_arr, steps_arr = run_cell_batched(
                        W, st_kind, jd, jpts, dp_mask, cap, ks, Qs, salts
                    )

                    # Cross-check first trial of W=2^16 cells against sequential affine reference
                    if wb == 16:
                        tame_dist = W if st_kind == "endW" else (W // 2)
                        tame_pt = ec_mul_unreduced(tame_dist, G)
                        assert tame_pt is not None
                        s_ok, s_k, s_st = run_sequential_single(
                            Qs[0], tame_pt, tame_dist, jd, jpts, dp_mask, cap, salts[0]
                        )
                        assert (s_ok, s_k, s_st) == (solved_arr[0], cand_arr[0], steps_arr[0])
                        batch_seq_cross_checks += 1

                    solved_steps: list[int] = []
                    verified_cnt = 0
                    for i in range(TRIALS_PER_CELL):
                        total_trials += 1
                        if solved_arr[i]:
                            total_solved += 1
                            k_cand = cand_arr[i]
                            assert k_cand is not None
                            # Normalize candidate into [0, R-1] and verify k_cand * G == Q and k_cand == k_true
                            k_norm = k_cand % R
                            if ec_mul_unreduced(k_norm, G) == Qs[i] and k_norm == ks[i]:
                                verified_cnt += 1
                                total_verified += 1
                            else:
                                raise AssertionError(
                                    f"Verification failed at W=2^{wb} {mu_tag} {fam} {st_kind} trial {i}: "
                                    f"k_cand={k_cand}, k_true={ks[i]}"
                                )
                            solved_steps.append(steps_arr[i])

                    n_solved = len(solved_steps)
                    mean_all = (sum(steps_arr) / TRIALS_PER_CELL) / sqrt_W
                    mean_solved = (sum(solved_steps) / n_solved) / sqrt_W if n_solved > 0 else 0.0
                    succ_rate = n_solved / TRIALS_PER_CELL

                    cell_key = f"w{wb}_{mu_tag}_{fam}_{st_kind}"
                    res[f"{cell_key}_solved"] = n_solved
                    res[f"{cell_key}_verified"] = verified_cnt
                    res[f"{cell_key}_succ_rate"] = round(succ_rate, 4)
                    res[f"{cell_key}_mean_all"] = round(mean_all, 4)
                    res[f"{cell_key}_mean_solved"] = round(mean_solved, 4)
                    res[f"{cell_key}_cv"] = round(cv_val, 4)

    # Summary ratios at optimal mu = sqrt(W)/2 across W in {2^16, 2^18, 2^20}
    for wb in W_BITS_LIST:
        for fam in FAMILIES:
            end_v = float(res[f"w{wb}_mu_s2_{fam}_endW_mean_all"])
            mid_v = float(res[f"w{wb}_mu_s2_{fam}_midW_mean_all"])
            res[f"w{wb}_mu_s2_{fam}_end_over_mid"] = round(end_v / mid_v, 4)
        for st_kind in STARTS:
            p2_v = float(res[f"w{wb}_mu_s2_pow2_{st_kind}_mean_all"])
            br_v = float(res[f"w{wb}_mu_s2_broad_{st_kind}_mean_all"])
            res[f"w{wb}_mu_s2_{st_kind}_pow2_over_broad"] = round(p2_v / br_v, 4)

    res["batch_seq_cross_checks"] = batch_seq_cross_checks
    res["total_trials"] = total_trials
    res["total_solved"] = total_solved
    res["total_verified"] = total_verified
    res["verified_fraction"] = round(total_verified / total_solved, 6)
    res["violations"] = 0

    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8457 36-cell Kangaroo experiment ({total_trials} trials, "
        f"{total_solved} solved, {total_verified}/{total_solved} verified, "
        f"{batch_seq_cross_checks}/12 batch==seq checks, 0 violations) in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
