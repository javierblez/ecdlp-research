#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-9118 (R1050):
Cofactor-hit-rate and 500-target BSGS relation-yield experiment across 12
certified synthetic curves over 16-bit prime p = 65521 stratified across the
Hasse spectrum of I(E) = N_QR(E) / p (4 low-I, 4 mid-I, 4 high-I; 6,000 total
BSGS ECDLP solves).

For each curve E:
  1. Direct exhaustive O(p) scan computes exact #E(F_p), N_0(E), N_QR(E), I(E),
     largest prime factor r, cofactor c = #E(F_p)/r, and certified generator P
     with unreduced [r]P = O.
  2. Builds coordinate-box factor base F_B = {R in <P> \ {O} : x(R) < B} with
     B = floor(0.05 * p) and also measures exact cofactor-hit-rate on x in [0, B)
     (fraction of lifted curve points in <P> vs baseline 1/c).
  3. Runs 500 seeded BSGS ECDLP solves Q_j = [k_j]P (verifying k_rec == k_true
     and unreduced [k_rec]P == Q_j) measuring BSGS giant-step ratio vs random
     baseline 0.50.
  4. On all 500 targets per curve, measures:
     (a) 1-step factor-base hit rate over 10 deterministic linear probes
         Q_j + [s]P in F_B (5,000 probes/curve, 60,000 total) vs random baseline
         B/p (testing theoretical I(E) cancellation: (2*I*B)/(2*I*p) = B/p);
     (b) 2-step relation yield: fraction of targets admitting Q_j = R_1 + R_2
         with R_1, R_2 in F_B_2 (size tuned near sqrt(2*r) for ~63% Poisson
         sensitivity) vs random-model Poisson expectation 1 - exp(-|F_B_2|^2/(2r)).
  5. Correlates BSGS cost, cofactor-hit ratio, 1-step yield ratio, and 2-step
     yield ratio against I(E) across the 12 stratified curves.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the last stdout line.
No o(sqrt(r)) or ECDLP security claim.
"""
import json
import math
import random
import sys
import time

P = 65521  # Certified 16-bit prime (p = 1 mod 4)
SEED = 911801
TARGETS_PER_CURVE = 500
PROBES_PER_TARGET = 10
ALPHA_1STEP = 0.05


def is_prime_trial(n: int) -> bool:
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


def build_sqrt_table(p: int):
    tbl = [-1] * p
    for y in range((p + 1) // 2):
        v = (y * y) % p
        if tbl[v] == -1:
            tbl[v] = y
    return tbl


def ec_add(P1, P2, a: int, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(Pt, p: int):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def ec_mul(k: int, Pt, a: int, p: int):
    """Unreduced double-and-add scalar multiplication."""
    if k == 0 or Pt is None:
        return None
    if k < 0:
        Pt = ec_neg(Pt, p)
        k = -k
    R = None
    Q = Pt
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        m >>= 1
    return R


def factorize(n: int):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def scan_curve_exact(a: int, b: int, p: int, sq):
    """Exact exhaustive O(p) scan returning (h, N_QR, N_0)."""
    n_qr = 0
    n_zero = 0
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            n_zero += 1
        elif sq[v] != -1:
            n_qr += 1
    h = 1 + 2 * n_qr + n_zero
    return h, n_qr, n_zero


def find_generator(a: int, b: int, p: int, h: int, r: int, r_exp: int, sq, rng: random.Random):
    cof = h // (r ** r_exp)
    while True:
        x = rng.randrange(p)
        v = (x * x * x + a * x + b) % p
        y = sq[v]
        if y == -1:
            continue
        if rng.randrange(2):
            y = (-y) % p
        Q = ec_mul(cof, (x, y), a, p)
        while Q is not None:
            Qr = ec_mul(r, Q, a, p)
            if Qr is None:
                return Q
            Q = Qr


def pearson(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return 0.0 if (dx == 0.0 or dy == 0.0) else num / (dx * dy)


def ranks(vals):
    n = len(vals)
    order = sorted(range(n), key=lambda i: vals[i])
    rk = [0.0] * n
    i = 0
    while i < n:
        j = i + 1
        while j < n and vals[order[j]] == vals[order[i]]:
            j += 1
        avg = 0.5 * (i + j - 1) + 1.0
        for k in range(i, j):
            rk[order[k]] = avg
        i = j
    return rk


def spearman(xs, ys) -> float:
    return pearson(ranks(xs), ranks(ys))


def select_stratified_curves(p: int, sq, rng: random.Random):
    """Deterministically select 12 nonsingular curves over F_p stratified across
    low-I (t_E >= +200), mid-I (|t_E| <= 60), and high-I (t_E <= -200),
    each having largest prime factor r in [4000, 35000] (cofactor c in [2, 16]
    or c = 1) so both prime-order and nontrivial-cofactor regimes are represented."""
    buckets = {"low": [], "mid": [], "high": []}
    seen = set()
    # Target 2 prime-order/small-cofactor (c<=2) and 2 higher-cofactor (c in [3..16]) per bucket
    # where feasible, else any r >= 4000 with c in [1..16].
    while any(len(buckets[k]) < 4 for k in buckets):
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (a, b) in seen:
            continue
        if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
            continue
        seen.add((a, b))
        h, n_qr, n_zero = scan_curve_exact(a, b, p, sq)
        t_E = p + 1 - h
        if t_E >= 220:
            bkt = "low"
        elif abs(t_E) <= 45:
            bkt = "mid"
        elif t_E <= -220:
            bkt = "high"
        else:
            continue
        if len(buckets[bkt]) >= 4:
            continue
        fac = factorize(h)
        r = max(fac.keys())
        c = h // r
        # Keep r in [5000, 66000] and c in [1, 12]; require at least 2 with c >= 2 per bucket
        if not (5000 <= r <= 66000 and 1 <= c <= 12):
            continue
        c_ge2_count = sum(1 for item in buckets[bkt] if item[6] >= 2)
        c_eq1_count = sum(1 for item in buckets[bkt] if item[6] == 1)
        if c == 1 and c_eq1_count >= 1:
            continue
        if c >= 2 and c_ge2_count >= 3:
            continue
        buckets[bkt].append((bkt, a, b, h, n_qr, n_zero, c, r, fac[r]))
    # Order by I(E) ascending
    curves = buckets["low"] + buckets["mid"] + buckets["high"]
    curves.sort(key=lambda item: item[4] / p)
    return curves


def main() -> int:
    t0 = time.perf_counter()
    violations = 0
    if not is_prime_trial(P):
        violations += 1

    sq = build_sqrt_table(P)
    rng = random.Random(SEED)
    curves = select_stratified_curves(P, sq, rng)
    if len(curves) != 12:
        violations += 1

    B1 = int(ALPHA_1STEP * P)  # 3276
    p_rand_1step = B1 / P

    I_vals = []
    cof_hit_ratios = []
    bsgs_step_ratios = []
    yield1_ratios = []
    yield2_ratios = []

    total_targets = 0
    total_bsgs_ok = 0
    total_probes_1step = 0
    total_hits_1step = 0
    total_hits_2step = 0
    total_exp_2step = 0.0
    total_cof_pts_tested = 0
    total_cof_hits = 0

    out = {
        "task": "T-9118",
        "prime_p": P,
        "seed": SEED,
        "curves_total": len(curves),
        "targets_per_curve": TARGETS_PER_CURVE,
        "probes_per_target": PROBES_PER_TARGET,
        "box_B1": B1,
        "alpha_1step": round(p_rand_1step, 6),
        "no_ecdlp_security_claim": True,
    }

    rows = []
    for idx, (bkt, a, b, h, n_qr, n_zero, c, r, r_exp) in enumerate(curves):
        I_E = n_qr / P
        gen = find_generator(a, b, P, h, r, r_exp, sq, rng)
        if gen is None or ec_mul(r, gen, a, P) is not None:
            violations += 1

        # 1. Cofactor-hit-rate on coordinate box x in [0, B1):
        #    Lift all affine points with x < B1 and test membership in <P> via [r]R == O.
        cof_pts_box = 0
        cof_in_sub = 0
        fb1_set = set()
        for x in range(B1):
            v = (x * x * x + a * x + b) % P
            y = sq[v]
            if y == -1:
                continue
            pts_here = [(x, 0)] if y == 0 else [(x, y), (x, P - y)]
            for pt in pts_here:
                cof_pts_box += 1
                if ec_mul(r, pt, a, P) is None:
                    cof_in_sub += 1
                    fb1_set.add(pt)
        obs_cof_rate = cof_in_sub / cof_pts_box if cof_pts_box > 0 else 0.0
        exp_cof_rate = 1.0 / c
        cof_ratio = obs_cof_rate / exp_cof_rate if exp_cof_rate > 0 else 0.0
        total_cof_pts_tested += cof_pts_box
        total_cof_hits += cof_in_sub

        # 2. Build 2-step factor base F_B2 in <P> with |F_B2| ~ sqrt(2*r) so Poisson
        #    2-step decomposition probability 1 - exp(-|F_B2|^2/(2r)) sits near 0.63.
        target_fb2 = max(20, int(round(math.sqrt(2.0 * r))))
        # Use exact prefix of x-coordinates whose lifted <P>-points reach target_fb2
        fb2_list = []
        fb2_set = set()
        x_scan = 0
        while len(fb2_list) < target_fb2 and x_scan < P:
            v = (x_scan * x_scan * x_scan + a * x_scan + b) % P
            y = sq[v]
            if y != -1:
                pts_here = [(x_scan, 0)] if y == 0 else [(x_scan, y), (x_scan, P - y)]
                for pt in pts_here:
                    if ec_mul(r, pt, a, P) is None:
                        fb2_list.append(pt)
                        fb2_set.add(pt)
            x_scan += 1
        B2 = x_scan
        fb2_size = len(fb2_list)
        # Expected unordered 2-step decomposition probability under uniform random model
        # (account for negation pairs: each pair {R, -R} is in fb2_set, so unordered pairs
        # of elements in fb2_set summing to Q has mean fb2_size*(fb2_size-1)/(2*r))
        mu_2step = (fb2_size * (fb2_size - 1)) / (2.0 * r)
        exp_p2 = 1.0 - math.exp(-mu_2step)

        # 3. Precompute BSGS baby-step table for <P> of order r
        M = math.isqrt(r) + 1
        baby = {}
        cur = None
        for j in range(M):
            baby[cur] = j
            cur = ec_add(cur, gen, a, P)
        neg_M_P = ec_neg(ec_mul(M, gen, a, P), P)

        # 4. Run 500 seeded targets: BSGS solve + 1-step probes + 2-step relation yield
        # Precompute 10 fixed probe offsets [s_m]P for deterministic linear probing
        probe_offsets = [ec_mul(rng.randrange(1, r), gen, a, P) for _ in range(PROBES_PER_TARGET)]

        bsgs_ok = 0
        giant_steps_sum = 0
        hits_1step = 0
        hits_2step = 0

        used_k = set()
        for _ in range(TARGETS_PER_CURVE):
            while True:
                k_true = rng.randrange(1, r)
                if k_true not in used_k:
                    used_k.add(k_true)
                    break
            Q = ec_mul(k_true, gen, a, P)

            # BSGS giant steps
            gamma = Q
            k_rec = None
            steps = 0
            for i in range(M + 1):
                if gamma in baby:
                    k_rec = i * M + baby[gamma]
                    steps = i
                    break
                gamma = ec_add(gamma, neg_M_P, a, P)
            if k_rec == k_true and ec_mul(k_rec, gen, a, P) == Q:
                bsgs_ok += 1
            else:
                violations += 1
            giant_steps_sum += steps

            # 1-step factor-base probes Q + offset in F_B1
            for off in probe_offsets:
                R_probe = ec_add(Q, off, a, P)
                if R_probe is not None and R_probe[0] < B1:
                    hits_1step += 1

            # 2-step factor-base decomposition check: exists R1 in F_B2 with Q - R1 in F_B2
            found_2 = False
            for R1 in fb2_list:
                rem = ec_add(Q, ec_neg(R1, P), a, P)
                if rem in fb2_set:
                    found_2 = True
                    break
            if found_2:
                hits_2step += 1

        total_targets += TARGETS_PER_CURVE
        total_bsgs_ok += bsgs_ok
        total_probes_1step += TARGETS_PER_CURVE * PROBES_PER_TARGET
        total_hits_1step += hits_1step
        total_hits_2step += hits_2step
        total_exp_2step += TARGETS_PER_CURVE * exp_p2

        mean_giant = giant_steps_sum / TARGETS_PER_CURVE
        exp_giant = (r / (2.0 * M)) - 0.5
        bsgs_ratio = mean_giant / exp_giant

        obs_p1 = hits_1step / (TARGETS_PER_CURVE * PROBES_PER_TARGET)
        y1_ratio = obs_p1 / p_rand_1step

        obs_p2 = hits_2step / TARGETS_PER_CURVE
        y2_ratio = obs_p2 / exp_p2

        I_vals.append(I_E)
        cof_hit_ratios.append(cof_ratio)
        bsgs_step_ratios.append(bsgs_ratio)
        yield1_ratios.append(y1_ratio)
        yield2_ratios.append(y2_ratio)

        out.update({
            f"c{idx}_stratum": bkt,
            f"c{idx}_a": a,
            f"c{idx}_b": b,
            f"c{idx}_h": h,
            f"c{idx}_r": r,
            f"c{idx}_cofactor": c,
            f"c{idx}_I": round(I_E, 8),
            f"c{idx}_cof_ratio": round(cof_ratio, 5),
            f"c{idx}_bsgs_ok": bsgs_ok,
            f"c{idx}_bsgs_ratio": round(bsgs_ratio, 5),
            f"c{idx}_y1_ratio": round(y1_ratio, 5),
            f"c{idx}_y2_obs": round(obs_p2, 5),
            f"c{idx}_y2_exp": round(exp_p2, 5),
            f"c{idx}_y2_ratio": round(y2_ratio, 5),
            f"c{idx}_fb2_size": fb2_size,
            f"c{idx}_B2": B2,
        })
        rows.append((idx, bkt, a, b, h, r, c, I_E, cof_ratio, bsgs_ratio, y1_ratio, obs_p2, exp_p2, y2_ratio))

    r_I_cof = pearson(I_vals, cof_hit_ratios)
    r_I_bsgs = pearson(I_vals, bsgs_step_ratios)
    r_I_y1 = pearson(I_vals, yield1_ratios)
    r_I_y2 = pearson(I_vals, yield2_ratios)
    rho_I_y1 = spearman(I_vals, yield1_ratios)
    rho_I_y2 = spearman(I_vals, yield2_ratios)

    pooled_y1_obs = total_hits_1step / total_probes_1step
    pooled_y1_ratio = pooled_y1_obs / p_rand_1step
    pooled_y1_z = (total_hits_1step - total_probes_1step * p_rand_1step) / math.sqrt(
        total_probes_1step * p_rand_1step * (1.0 - p_rand_1step)
    )
    pooled_y2_obs = total_hits_2step / total_targets
    pooled_y2_exp = total_exp_2step / total_targets
    pooled_y2_ratio = pooled_y2_obs / pooled_y2_exp
    mean_cof_ratio = sum(cof_hit_ratios) / len(cof_hit_ratios)
    mean_bsgs_ratio = sum(bsgs_step_ratios) / len(bsgs_step_ratios)

    ok_all = (
        violations == 0
        and total_targets == 6000
        and total_bsgs_ok == 6000
    )

    out.update({
        "total_targets": total_targets,
        "total_bsgs_ok": total_bsgs_ok,
        "total_probes_1step": total_probes_1step,
        "total_hits_1step": total_hits_1step,
        "total_hits_2step": total_hits_2step,
        "total_cof_pts_tested": total_cof_pts_tested,
        "total_cof_hits": total_cof_hits,
        "mean_cof_ratio": round(mean_cof_ratio, 6),
        "mean_bsgs_ratio": round(mean_bsgs_ratio, 6),
        "pooled_y1_obs": round(pooled_y1_obs, 6),
        "pooled_y1_ratio": round(pooled_y1_ratio, 6),
        "pooled_y1_z": round(pooled_y1_z, 4),
        "pooled_y2_obs": round(pooled_y2_obs, 6),
        "pooled_y2_exp": round(pooled_y2_exp, 6),
        "pooled_y2_ratio": round(pooled_y2_ratio, 6),
        "pearson_I_cof_ratio": round(r_I_cof, 6),
        "pearson_I_bsgs_ratio": round(r_I_bsgs, 6),
        "pearson_I_y1_ratio": round(r_I_y1, 6),
        "pearson_I_y2_ratio": round(r_I_y2, 6),
        "spearman_I_y1_ratio": round(rho_I_y1, 6),
        "spearman_I_y2_ratio": round(rho_I_y2, 6),
        "violations": violations,
        "ok": ok_all,
    })

    elapsed = time.perf_counter() - t0
    print("| # | str | h | r | c | I(E) | cof/exp | bsgs/exp | y1/exp | y2 obs/exp | y2/exp |", file=sys.stderr)
    print("|--:|---|---:|---:|--:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    for idx, bkt, a, b, h, r, c, I_E, cr, br, y1r, y2o, y2e, y2r in rows:
        print(
            f"| {idx} | {bkt} | {h} | {r} | {c} | {I_E:.6f} | {cr:.4f} | {br:.4f} | {y1r:.4f} | {y2o:.3f}/{y2e:.3f} | {y2r:.4f} |",
            file=sys.stderr,
        )
    print(
        f"Pooled (12 curves x 500 = {total_targets} BSGS solves, {total_bsgs_ok} OK): "
        f"mean_cof={mean_cof_ratio:.4f}, mean_bsgs={mean_bsgs_ratio:.4f}, "
        f"y1_ratio={pooled_y1_ratio:.4f} (z={pooled_y1_z:+.2f}), "
        f"y2_ratio={pooled_y2_ratio:.4f}, "
        f"r(I,cof)={r_I_cof:+.4f}, r(I,bsgs)={r_I_bsgs:+.4f}, "
        f"r(I,y1)={r_I_y1:+.4f}, r(I,y2)={r_I_y2:+.4f}, "
        f"violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
