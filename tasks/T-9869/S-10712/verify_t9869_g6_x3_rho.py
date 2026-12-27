#!/usr/bin/env python3
r"""
T-9869 (Wave R989 Step 2 on T-0104):
Certified prime-order j = 0 pseudo-Mersenne instance generator (k in {16, 20, 24})
and Montgomery-batched distinguished-point Pollard-rho benchmark comparing:
  1. plain : standard Teske r-adding DP Pollard rho (control, J = 32);
  2. g6_x  : G_6-orbit DP Pollard rho using canonical-x representative hash;
  3. g6_x3 : G_6-orbit DP Pollard rho using the G_6-invariant quotient coordinate
             q_b(x, y) = x^3 mod p (identical G_6 orbit definition and jump set).

Pure Python stdlib, deterministic seeding (SEED = 9869), strictly unreduced
scalar multiplication (NO k %= r anywhere), 100% [n]P == Q verification,
flat timing-free ECDLP_RESULT_JSON on last stdout line (raw wall timings on stderr).
Scope: empirical constant-factor benchmark within Theta(sqrt(r)) classical rho;
no o(sqrt(r)) general ECDLP claim.
"""

import csv
import json
import math
import random
import statistics
import sys
import time

SEED = 9869
KS = (16, 20, 24)
TRIALS = 60
J_JUMPS = 256
SQRT6 = math.sqrt(6.0)
# Distinguished-point bit widths tuned so E[trail] = 2^dp_bits << 2 * J_JUMPS = 512
DP_BITS = {16: 3, 20: 4, 24: 6}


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


def cornacchia_3(p: int):
    s = mod_sqrt(-3, p)
    assert s is not None
    if (s & 1) == 0:
        s = p - s
    a, b = 2 * p, s
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert y * y * 3 == rem
    return b, y


def cube_root_of_unity(mod: int) -> int:
    """Smallest primitive cube root of unity beta != 1 with beta^2 + beta + 1 = 0 mod p."""
    assert mod % 3 == 1
    for g in range(2, mod):
        b = pow(g, (mod - 1) // 3, mod)
        if b != 1:
            b2 = (b * b) % mod
            ans = min(b, b2)
            assert (ans * ans + ans + 1) % mod == 0
            return ans
    raise RuntimeError("No cube root of unity")


# ---------------------------------------------------------------------------
# Strictly unreduced a = 0 elliptic curve arithmetic (NO k %= r anywhere)
# ---------------------------------------------------------------------------
def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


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
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    """Strictly unreduced binary double-and-add; never reduces k mod order."""
    if k < 0:
        raise ValueError("negative scalar")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def certify_j0_pm_curve(k_bits: int):
    """
    Generate and certify a prime-order j = 0 curve E_b: y^2 = x^3 + b over
    pseudo-Mersenne prime p = 2^k - c (p = 1 mod 3, #E = r prime, cofactor 1).
    Certifies p, r prime, |t| <= 2*sqrt(p), 2r > p + 1 + 2*sqrt(p),
    beta^2+beta+1=0 mod p, lam^2+lam+1=0 mod r, unreduced [r]P=O, [r-1]P=-P,
    and phi(P) = (beta*x, y) == [lam]P.
    """
    base = 1 << k_bits
    for c in range(1, 5000, 2):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        A, Y = cornacchia_3(p)
        traces = (
            A, -A,
            (A + 3 * Y) // 2, -(A + 3 * Y) // 2,
            (A - 3 * Y) // 2, -(A - 3 * Y) // 2,
        )
        candidates = []
        for t in traces:
            r = p + 1 - t
            if r != p and r > 3 and r % 3 == 1 and is_prime(r):
                if abs(t) <= 2 * math.isqrt(p) and 2 * r > p + 1 + 2 * math.isqrt(p):
                    candidates.append((r, t))
        if not candidates:
            continue
        beta = cube_root_of_unity(p)
        for b in range(1, 30):
            if b % p == 0:
                continue
            P = None
            for x in range(1, 300):
                yy = mod_sqrt((x * x * x + b) % p, p)
                if yy is not None and yy != 0:
                    P = (x, yy)
                    break
            if P is None:
                continue
            for r, t in candidates:
                if ec_mul_unreduced(r, P, p) is None and ec_mul_unreduced(r - 1, P, p) == ec_neg(P, p):
                    lam0 = cube_root_of_unity(r)
                    lam1 = (lam0 * lam0) % r
                    phiP = ((beta * P[0]) % p, P[1])
                    if ec_mul_unreduced(lam0, P, p) == phiP:
                        lam = lam0
                    elif ec_mul_unreduced(lam1, P, p) == phiP:
                        lam = lam1
                    else:
                        continue
                    assert (beta * beta + beta + 1) % p == 0
                    assert (lam * lam + lam + 1) % r == 0
                    return {
                        "k": k_bits,
                        "c": c,
                        "p": p,
                        "b": b,
                        "r": r,
                        "t": t,
                        "beta": beta,
                        "beta2": (beta * beta) % p,
                        "lam": lam,
                        "lam2": (lam * lam) % r,
                        "P": P,
                    }
    raise RuntimeError(f"Failed to certify j=0 pseudo-Mersenne curve for k={k_bits}")


def mix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return z ^ (z >> 31)


def batch_invert(vals, p: int):
    """Montgomery batch modular inversion over F_p (all vals nonzero)."""
    n = len(vals)
    if n == 0:
        return []
    prods = [0] * n
    acc = 1
    for i, v in enumerate(vals):
        acc = (acc * v) % p
        prods[i] = acc
    inv_all = pow(acc, -1, p)
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = (inv_all * prods[i - 1]) % p
        inv_all = (inv_all * vals[i]) % p
    out[0] = inv_all
    return out


def canon_g6_point(x: int, y: int, u: int, v: int, beta: int, beta2: int, lam: int, lam2: int, p: int, r: int):
    """
    Canonicalize (x, y) and its scalar coordinates (u, v) (where (x, y) = [u]P + [v]Q)
    under the order-6 automorphism group G_6 = <-1, phi>:
      - pick x_c = min(x, beta*x, beta^2*x) mod p and scale (u, v) by 1, lam, or lam^2;
      - pick y_c = min(y, p - y) and negate (u, v) if y > p - y.
    """
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        xc = x
    elif x1 <= x and x1 <= x2:
        xc = x1
        u = (u * lam) % r
        v = (v * lam) % r
    else:
        xc = x2
        u = (u * lam2) % r
        v = (v * lam2) % r
    neg_y = (p - y) if y else 0
    if neg_y < y:
        yc = neg_y
        u = (r - u) % r
        v = (r - v) % r
    else:
        yc = y
    return xc, yc, u, v


def run_batched_rho_arm(curve, targets, arm: str, seed_base: int):
    """
    Run Montgomery-batched distinguished-point Pollard rho across all len(targets)
    independent ECDLP instances in parallel for a given arm:
      - 'plain' : standard Teske r-adding DP rho on E_b(F_p)
      - 'g6_x'  : G_6-orbit DP rho hashing canonical-x representative
      - 'g6_x3' : G_6-orbit DP rho hashing G_6-invariant quotient x^3 mod p
    Both G_6 arms share the EXACT same G_6 orbit canonicalization, jump set,
    seeded starting states, DP rate, and fruitless-cycle detection/escape rules.
    """
    t0 = time.perf_counter()
    p = curve["p"]
    r = curve["r"]
    P = curve["P"]
    beta = curve["beta"]
    beta2 = curve["beta2"]
    lam = curve["lam"]
    lam2 = curve["lam2"]
    k_bits = curve["k"]

    dp_bits = DP_BITS[k_bits]
    dp_mask = (1 << dp_bits) - 1
    trail_cap = 20 * (1 << dp_bits)
    max_ops_per_trial = int(40 * math.sqrt(r))
    use_g6 = (arm != "plain")

    # Build J = 256 Teske r-adding steps: half [a_j]P, half [a_j]P + Q (shared base [a_j]P
    # per curve for fast setup, distinct per-trial Q shifts, identical across all 3 arms)
    N = len(targets)
    base_rng = random.Random(seed_base)
    base_a = [base_rng.randrange(1, r) for _ in range(J_JUMPS)]
    base_pts = [ec_mul_unreduced(aj, P, p) for aj in base_a]
    trial_rngs = [random.Random(seed_base + 1009 * idx) for idx in range(N)]

    jumps_pts = []
    jumps_a = []
    jumps_b = []
    for idx, (n_true, Q) in enumerate(targets):
        ja, jb, jpts = [], [], []
        for j in range(J_JUMPS):
            aj = base_a[j]
            if j & 1:
                bj = 1
                Jpt = ec_add(base_pts[j], Q, p)
                if Jpt is None:
                    bj = 0
                    Jpt = base_pts[j]
            else:
                bj = 0
                Jpt = base_pts[j]
            ja.append(aj)
            jb.append(bj)
            jpts.append(Jpt)
        jumps_a.append(ja)
        jumps_b.append(jb)
        jumps_pts.append(jpts)

    # Per-trial state
    active = list(range(N))
    dp_tables = [{} for _ in range(N)]
    ops_cnt = [0] * N
    restarts = [0] * N
    fruitless_2 = [0] * N
    fruitless_short = [0] * N
    trivial_coll = [0] * N
    useful_coll = [0] * N
    solved_n = [None] * N
    trail_len = [0] * N
    # Track recent orbit keys for immediate 2-cycle / short-cycle detection
    prev_keys = [(-1, -1) for _ in range(N)]
    cur_x = [0] * N
    cur_y = [0] * N
    cur_u = [0] * N
    cur_v = [0] * N

    def spawn_walk(idx: int):
        tr = trial_rngs[idx]
        _, Q = targets[idx]
        while True:
            u = tr.randrange(1, r)
            v = tr.randrange(1, r)
            R = ec_add(ec_mul_unreduced(u, P, p), ec_mul_unreduced(v, Q, p), p)
            if R is not None:
                rx, ry = R
                if use_g6:
                    rx, ry, u, v = canon_g6_point(rx, ry, u, v, beta, beta2, lam, lam2, p, r)
                cur_x[idx] = rx
                cur_y[idx] = ry
                cur_u[idx] = u
                cur_v[idx] = v
                trail_len[idx] = 0
                prev_keys[idx] = (-1, -1)
                return

    for idx in range(N):
        spawn_walk(idx)

    while active:
        # 1. Choose jump index for each active walk and prepare batch inversion
        batch_idxs = []
        batch_dx = []
        batch_j = []
        single_fallbacks = []

        for idx in active:
            x = cur_x[idx]
            if arm == "plain":
                h = mix64(x ^ (cur_y[idx] & 1))
            elif arm == "g6_x":
                # cur_x[idx] is already the canonical G_6 x-representative
                h = mix64(x)
            else:
                # g6_x3: hash the G_6-invariant quotient coordinate x^3 mod p
                x3 = (x * x % p) * x % p
                h = mix64(x3)
            j = h & (J_JUMPS - 1)
            jx, jy = jumps_pts[idx][j]
            dx = (jx - x) % p
            if dx == 0:
                single_fallbacks.append((idx, j))
            else:
                batch_idxs.append(idx)
                batch_dx.append(dx)
                batch_j.append(j)

        invs = batch_invert(batch_dx, p)
        next_active = []

        # Process batched distinct-x additions
        for pos, idx in enumerate(batch_idxs):
            j = batch_j[pos]
            jx, jy = jumps_pts[idx][j]
            x1, y1 = cur_x[idx], cur_y[idx]
            slope = ((jy - y1) * invs[pos]) % p
            x3 = (slope * slope - x1 - jx) % p
            y3 = (slope * (x1 - x3) - y1) % p
            u = (cur_u[idx] + jumps_a[idx][j]) % r
            v = (cur_v[idx] + jumps_b[idx][j]) % r
            ops_cnt[idx] += 1
            trail_len[idx] += 1

            if use_g6:
                x3, y3, u, v = canon_g6_point(x3, y3, u, v, beta, beta2, lam, lam2, p, r)

            # Check immediate 2-cycle via recent orbit keys
            orb_key = x3 if use_g6 else (x3, y3)
            pk1, pk2 = prev_keys[idx]
            if orb_key == pk2:
                fruitless_2[idx] += 1
                restarts[idx] += 1
                spawn_walk(idx)
                if ops_cnt[idx] < max_ops_per_trial:
                    next_active.append(idx)
                continue
            prev_keys[idx] = (orb_key, pk1)

            cur_x[idx] = x3
            cur_y[idx] = y3
            cur_u[idx] = u
            cur_v[idx] = v

            # Distinguished point test
            if arm == "plain":
                dp_h = mix64(x3 ^ 0x517CC1B727220A95)
            elif arm == "g6_x":
                dp_h = mix64(x3 ^ 0x517CC1B727220A95)
            else:
                xcube = (x3 * x3 % p) * x3 % p
                dp_h = mix64(xcube ^ 0x517CC1B727220A95)

            if (dp_h & dp_mask) == 0:
                tbl = dp_tables[idx]
                dp_key = x3 if use_g6 else (x3, y3)
                prev = tbl.get(dp_key)
                if prev is not None:
                    u0, v0 = prev
                    dv = (v - v0) % r
                    if dv == 0:
                        trivial_coll[idx] += 1
                        restarts[idx] += 1
                        spawn_walk(idx)
                    else:
                        useful_coll[idx] += 1
                        solved_n[idx] = ((u0 - u) * pow(dv, -1, r)) % r
                        continue
                else:
                    tbl[dp_key] = (u, v)
                    trail_len[idx] = 0
            elif trail_len[idx] >= trail_cap:
                fruitless_short[idx] += 1
                restarts[idx] += 1
                spawn_walk(idx)

            if ops_cnt[idx] < max_ops_per_trial:
                next_active.append(idx)

        # Process rare dx == 0 fallbacks
        for idx, j in single_fallbacks:
            R = ec_add((cur_x[idx], cur_y[idx]), jumps_pts[idx][j], p)
            ops_cnt[idx] += 1
            if R is None:
                restarts[idx] += 1
                spawn_walk(idx)
            else:
                x3, y3 = R
                u = (cur_u[idx] + jumps_a[idx][j]) % r
                v = (cur_v[idx] + jumps_b[idx][j]) % r
                if use_g6:
                    x3, y3, u, v = canon_g6_point(x3, y3, u, v, beta, beta2, lam, lam2, p, r)
                cur_x[idx], cur_y[idx], cur_u[idx], cur_v[idx] = x3, y3, u, v
                trail_len[idx] += 1
            if ops_cnt[idx] < max_ops_per_trial:
                next_active.append(idx)

        active = next_active

    wall_s = time.perf_counter() - t0
    dp_sizes = [len(t) for t in dp_tables]
    return {
        "ops": ops_cnt,
        "dp_sizes": dp_sizes,
        "restarts": restarts,
        "fruitless_2": fruitless_2,
        "fruitless_short": fruitless_short,
        "trivial_coll": trivial_coll,
        "useful_coll": useful_coll,
        "solved_n": solved_n,
        "wall_s": wall_s,
    }


def main():
    t_start = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    res = {
        "seed": SEED,
        "trials_per_curve": TRIALS,
        "j_jumps": J_JUMPS,
        "theory_sqrt6": round(SQRT6, 6),
    }

    csv_rows = []
    total_solves = 0
    total_verified = 0
    ratios_plain_x = []
    ratios_plain_x3 = []
    ratios_x3_x = []

    print("T-9869: Certified j = 0 Pseudo-Mersenne Instances & G_6 x^3 vs x DP Pollard-Rho Benchmark")
    print("=" * 94)

    for k_bits in KS:
        curve = certify_j0_pm_curve(k_bits)
        p, b, r, c, t = curve["p"], curve["b"], curve["r"], curve["c"], curve["t"]
        P = curve["P"]
        sqrtr = math.sqrt(r)

        # Sample TRIALS uniform targets Q = [n]P and certify every instance
        targets = []
        for _ in range(TRIALS):
            n_val = rng.randrange(1, r)
            Q = ec_mul_unreduced(n_val, P, p)
            if Q is None or not ec_on_curve(Q, b, p):
                violations += 1
            targets.append((n_val, Q))

        tag = f"k{k_bits}"
        res[f"{tag}_k"] = k_bits
        res[f"{tag}_c"] = c
        res[f"{tag}_p"] = p
        res[f"{tag}_b"] = b
        res[f"{tag}_r"] = r
        res[f"{tag}_t"] = t
        res[f"{tag}_beta"] = curve["beta"]
        res[f"{tag}_lam"] = curve["lam"]
        res[f"{tag}_Px"] = P[0]
        res[f"{tag}_Py"] = P[1]
        res[f"{tag}_dp_bits"] = DP_BITS[k_bits]
        res[f"{tag}_sample_n0"] = targets[0][0]

        print(
            f"\nCurve {tag}: p = 2^{k_bits} - {c} = {p} (1 mod 3), b = {b}, "
            f"r = {r} (t = {t}), beta = {curve['beta']}, lam = {curve['lam']}, P = {P}"
        )

        arm_stats = {}
        for arm in ("plain", "g6_x", "g6_x3"):
            out = run_batched_rho_arm(curve, targets, arm, seed_base=SEED * 100 + k_bits * 10)
            solved_cnt = 0
            verified_cnt = 0
            for idx, (n_true, Q) in enumerate(targets):
                n_rec = out["solved_n"][idx]
                total_solves += 1
                if n_rec is not None:
                    solved_cnt += 1
                    # Strictly unreduced [n_rec]P == Q verification
                    if n_rec == n_true and ec_mul_unreduced(n_rec, P, p) == Q:
                        verified_cnt += 1
                        total_verified += 1
                    else:
                        violations += 1
                else:
                    violations += 1
                csv_rows.append({
                    "k": k_bits,
                    "c": c,
                    "p": p,
                    "b": b,
                    "r": r,
                    "trial": idx,
                    "n_true": n_true,
                    "arm": arm,
                    "ops": out["ops"][idx],
                    "dp_entries": out["dp_sizes"][idx],
                    "restarts": out["restarts"][idx],
                    "fruitless_2": out["fruitless_2"][idx],
                    "fruitless_short": out["fruitless_short"][idx],
                    "trivial_coll": out["trivial_coll"][idx],
                    "useful_coll": out["useful_coll"][idx],
                    "verified": 1 if (n_rec == n_true) else 0,
                })

            mean_ops = statistics.mean(out["ops"])
            med_ops = statistics.median(out["ops"])
            std_ops = statistics.stdev(out["ops"])
            mean_dp = statistics.mean(out["dp_sizes"])
            max_dp = max(out["dp_sizes"])
            tot_restarts = sum(out["restarts"])
            tot_f2 = sum(out["fruitless_2"])
            tot_fs = sum(out["fruitless_short"])
            tot_triv = sum(out["trivial_coll"])
            tot_use = sum(out["useful_coll"])

            arm_stats[arm] = {
                "mean_ops": mean_ops,
                "med_ops": med_ops,
                "std_ops": std_ops,
                "wall_s": out["wall_s"],
            }

            res[f"{tag}_{arm}_solved"] = solved_cnt
            res[f"{tag}_{arm}_verified"] = verified_cnt
            res[f"{tag}_{arm}_solve_rate"] = round(solved_cnt / TRIALS, 4)
            res[f"{tag}_{arm}_mean_ops"] = round(mean_ops, 2)
            res[f"{tag}_{arm}_median_ops"] = round(med_ops, 2)
            res[f"{tag}_{arm}_std_ops"] = round(std_ops, 2)
            res[f"{tag}_{arm}_ops_over_sqrtr"] = round(mean_ops / sqrtr, 4)
            res[f"{tag}_{arm}_mean_dp_mem"] = round(mean_dp, 2)
            res[f"{tag}_{arm}_max_dp_mem"] = max_dp
            res[f"{tag}_{arm}_restarts"] = tot_restarts
            res[f"{tag}_{arm}_fruitless_2cycles"] = tot_f2
            res[f"{tag}_{arm}_fruitless_short"] = tot_fs
            res[f"{tag}_{arm}_trivial_colls"] = tot_triv
            res[f"{tag}_{arm}_useful_colls"] = tot_use

            print(
                f"  [{arm:5s}] solved={solved_cnt}/{TRIALS} | mean_ops={mean_ops:8.2f} "
                f"(ops/sqrt(r)={mean_ops/sqrtr:.4f}) | mean_DP={mean_dp:6.1f} (max={max_dp:3d}) | "
                f"restarts={tot_restarts:3d} (2cyc={tot_f2}, short={tot_fs}, triv={tot_triv})"
            )
            print(f"  [timing {tag} {arm}] wall_s={out['wall_s']:.3f}s", file=sys.stderr)

        r_px = arm_stats["plain"]["mean_ops"] / arm_stats["g6_x"]["mean_ops"]
        r_px3 = arm_stats["plain"]["mean_ops"] / arm_stats["g6_x3"]["mean_ops"]
        r_x3_x = arm_stats["g6_x3"]["mean_ops"] / arm_stats["g6_x"]["mean_ops"]
        ratios_plain_x.append(r_px)
        ratios_plain_x3.append(r_px3)
        ratios_x3_x.append(r_x3_x)

        res[f"{tag}_ratio_plain_over_g6_x"] = round(r_px, 4)
        res[f"{tag}_ratio_plain_over_g6_x3"] = round(r_px3, 4)
        res[f"{tag}_ratio_g6_x3_over_g6_x"] = round(r_x3_x, 4)
        res[f"{tag}_g6_x_over_sqrt6_baseline"] = round(r_px / SQRT6, 4)
        res[f"{tag}_g6_x3_over_sqrt6_baseline"] = round(r_px3 / SQRT6, 4)

        print(
            f"  Ratios ({tag}): plain/g6_x={r_px:.4f} ({r_px/SQRT6:.3f}x sqrt(6)), "
            f"plain/g6_x3={r_px3:.4f} ({r_px3/SQRT6:.3f}x sqrt(6)), "
            f"g6_x3/g6_x={r_x3_x:.4f}"
        )

    # Optionally write CSV when invoked with --csv <path>
    if len(sys.argv) >= 3 and sys.argv[1] == "--csv":
        with open(sys.argv[2], "w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(csv_rows[0].keys()))
            writer.writeheader()
            writer.writerows(csv_rows)

    res.update({
        "mean_ratio_plain_over_g6_x": round(statistics.mean(ratios_plain_x), 4),
        "mean_ratio_plain_over_g6_x3": round(statistics.mean(ratios_plain_x3), 4),
        "mean_ratio_g6_x3_over_g6_x": round(statistics.mean(ratios_x3_x), 4),
        "total_solves": total_solves,
        "total_verified": total_verified,
        "violations": violations,
        "ok": (violations == 0 and total_verified == total_solves and total_solves == 3 * len(KS) * TRIALS),
    })

    elapsed = time.perf_counter() - t_start
    print(
        f"\nOverall ({total_verified}/{total_solves} verified, violations={violations}): "
        f"mean plain/g6_x={res['mean_ratio_plain_over_g6_x']}, "
        f"mean plain/g6_x3={res['mean_ratio_plain_over_g6_x3']} (theory sqrt(6)={SQRT6:.4f}), "
        f"mean g6_x3/g6_x={res['mean_ratio_g6_x3_over_g6_x']}"
    )
    print(f"[verify_t9869_g6_x3_rho] total_elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
