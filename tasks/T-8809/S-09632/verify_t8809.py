#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8809:
Negation-map Pollard rho fruitless 2-cycle rate and sqrt(2) speedup with
1-step lookahead on three explicit prime-order short-Weierstrass curves.

Curves (explicit (p,a,b,r,G); r prime in [10^4, 2*10^5]):
  C1: p=65537,   y^2=x^3+14x+1,  #E=65566=2*32783,    r=32783,  G=(49,65193)
  C2: p=262147,  y^2=x^3+6x+4,   #E=261574=2*130787,  r=130787, G=(65539,229384)
  C3: p=1048583, y^2=x^3+1,      #E=1048584=24*43691, r=43691,  G=(889894,128820)

For each curve, 100 identical seeded ECDLP instances (same secret k and
Q=[k]G) are solved under each of three 16-partition R-adding rho variants:
  (a) standard rho (no negation quotient);
  (b) naive negation-map rho (canonical y <= (p-1)/2, sign tracked in
      coefficients), aborting a walk when a repeated canonical point has
      equal coefficients (db == 0), then restarting a fresh walk for the
      same ECDLP instance;
  (c) negation-map rho with a stateless 1-step lookahead: from current
      canonical X, compute candidate Y=f(X) and one further canonical step
      Z=f(Y); if Y==X or Z==X (a 1-/2-cycle trap), try deterministic
      alternate branches (j+1,...,j+15) mod 16 from X and use the first
      with Y!=X and f(Y)!=X.  This depends only on current X (no previous
      state variable, no visited-table db==0 escape; db==0 collisions are
      aborted and counted), and walks are restarted until each of the 100
      ECDLP instances is solved and verified kG=Q.

Reports total collision steps (including restarted walks) per trial,
ratios to sqrt(pi*r/2) (standard) and sqrt(pi*r/4) (negation variants),
95% confidence intervals, per-attempt and per-trial fruitless abort rates
with 2-cycle vs longer-cycle breakdown, and a clear verdict against the
stated hypothesis bounds.  Emits flat timing-free scalar
ECDLP_RESULT_JSON.
"""
import json
import math
import random
import sys
import time

SEED = 8809
TRIALS = 100
N_PART = 16

# (p, a, b, r, cofactor, Gx, Gy)
CURVES = (
    (65537, 14, 1, 32783, 2, 49, 65193),
    (262147, 6, 4, 130787, 2, 65539, 229384),
    (1048583, 0, 1, 43691, 24, 889894, 128820),
)


def is_prime(n):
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


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    res = None
    q = P
    n = k
    while n:
        if n & 1:
            res = ec_add(res, q, p, a)
        q = ec_add(q, q, p, a)
        n >>= 1
    return res


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def point_count(p, a, b):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def canon(Pt, a, b, p, r, half):
    if Pt is None:
        return None, a, b
    x, y = Pt
    if y > half:
        y = p - y
        a = (-a) % r
        b = (-b) % r
    return (x, y), a, b


def build_steps(G, Q, p, a, r, rng):
    sa = [rng.randrange(1, r) for _ in range(N_PART)]
    sb = [rng.randrange(1, r) for _ in range(N_PART)]
    sp = [ec_add(ec_mul(sa[j], G, p, a), ec_mul(sb[j], Q, p, a), p, a)
          for j in range(N_PART)]
    return sa, sb, sp


def solve_standard(G, Q, p, a, r, rng):
    sa, sb, sp = build_steps(G, Q, p, a, r, rng)
    aa = rng.randrange(1, r)
    bb = rng.randrange(1, r)
    pt = ec_add(ec_mul(aa, G, p, a), ec_mul(bb, Q, p, a), p, a)
    table = {pt: (aa, bb)}
    steps = 0
    while steps < 30000:
        steps += 1
        idx = 0 if pt is None else (pt[0] % N_PART)
        pt = ec_add(pt, sp[idx], p, a)
        aa = (aa + sa[idx]) % r
        bb = (bb + sb[idx]) % r
        if pt in table:
            oa, ob = table[pt]
            db = (bb - ob) % r
            if db != 0:
                k = ((oa - aa) % r) * pow(db, -1, r) % r
                return k, steps, True
            return None, steps, False
        table[pt] = (aa, bb)
    return None, steps, False


def solve_negation_restart(G, Q, p, a, r, rng, lookahead):
    """Solve one ECDLP instance, restarting fresh walks on fruitless cycle."""
    half = (p - 1) // 2
    total_steps = 0
    attempts = 0
    aborts = 0
    two_cycle_aborts = 0
    longer_cycle_aborts = 0
    escapes_total = 0
    had_abort = 0
    had_two_cycle = 0
    while attempts < 20000:
        attempts += 1
        sa, sb, sp = build_steps(G, Q, p, a, r, rng)

        def raw_step(pt, aa, bb, idx):
            npt = ec_add(pt, sp[idx], p, a)
            na = (aa + sa[idx]) % r
            nb = (bb + sb[idx]) % r
            return canon(npt, na, nb, p, r, half)

        aa = rng.randrange(1, r)
        bb = rng.randrange(1, r)
        pt = ec_add(ec_mul(aa, G, p, a), ec_mul(bb, Q, p, a), p, a)
        pt, aa, bb = canon(pt, aa, bb, p, r, half)
        table = {pt: (aa, bb, 0)}
        steps = 0
        aborted_this = False
        while steps < 30000:
            idx = 0 if pt is None else (pt[0] % N_PART)
            if lookahead:
                chosen = None
                for k in range(N_PART):
                    idxk = (idx + k) % N_PART
                    cand0, ca0, cb0 = raw_step(pt, aa, bb, idxk)
                    if cand0 == pt:
                        continue
                    idx2 = 0 if cand0 is None else (cand0[0] % N_PART)
                    cand2, _ca2, _cb2 = raw_step(cand0, ca0, cb0, idx2)
                    if cand2 == pt:
                        continue
                    if k > 0:
                        escapes_total += 1
                    chosen = (cand0, ca0, cb0)
                    break
                if chosen is None:
                    aborts += 1
                    two_cycle_aborts += 1
                    had_abort = 1
                    had_two_cycle = 1
                    total_steps += steps + 1
                    aborted_this = True
                    break
                cand, ca, cb = chosen
            else:
                cand, ca, cb = raw_step(pt, aa, bb, idx)
            steps += 1
            pt, aa, bb = cand, ca, cb
            if pt in table:
                oa, ob, old_step = table[pt]
                db = (bb - ob) % r
                if db != 0:
                    k = ((oa - aa) % r) * pow(db, -1, r) % r
                    total_steps += steps
                    return {
                        "k": k, "steps": total_steps, "attempts": attempts,
                        "aborts": aborts, "two_cyc": two_cycle_aborts,
                        "long_cyc": longer_cycle_aborts,
                        "escapes": escapes_total,
                        "had_abort": had_abort,
                        "had_two_cycle": had_two_cycle,
                    }
                clen = steps - old_step
                aborts += 1
                had_abort = 1
                if clen == 2:
                    two_cycle_aborts += 1
                    had_two_cycle = 1
                else:
                    longer_cycle_aborts += 1
                total_steps += steps
                aborted_this = True
                break
            table[pt] = (aa, bb, steps)
        if aborted_this:
            continue
        # step cap reached: count as abort of this walk
        aborts += 1
        had_abort = 1
        total_steps += steps
    return {"k": None, "steps": total_steps, "attempts": attempts,
            "aborts": aborts, "two_cyc": two_cycle_aborts,
            "long_cyc": longer_cycle_aborts, "escapes": escapes_total,
            "had_abort": had_abort, "had_two_cycle": had_two_cycle}


def ci95_ratio(steps, theo):
    n = len(steps)
    mean = sum(steps) / n
    var = sum((x - mean) ** 2 for x in steps) / (n - 1) if n > 1 else 0.0
    sd = math.sqrt(var)
    half = 1.96 * sd / math.sqrt(n)
    return mean, mean / theo, (mean - half) / theo, (mean + half) / theo, sd


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8809",
        "seed": SEED,
        "trials_per_curve": TRIALS,
        "curves_total": len(CURVES),
        "no_general_security_claim": True,
    }
    all_look_mean_in_band = True
    all_look_total_abort_lt5 = True
    all_look_two_cyc_abort_lt5 = True
    all_look_two_cyc_trial_lt5 = True
    all_naive_two_cyc_gt25 = True

    print(
        "| curve p | variant | solved | mean steps | ratio theory | 95% CI | "
        "attempts | aborts (2cyc/long) | 2cyc trials | escapes |",
        file=sys.stderr,
    )
    print(
        "|---:|---|---:|---:|---:|---|---:|---:|---:|---:|",
        file=sys.stderr,
    )

    master = random.Random(SEED)
    for ci, (p, a, b, r, cof, gx, gy) in enumerate(CURVES):
        G = (gx, gy)
        p_ok = is_prime(p)
        r_ok = is_prime(r) and 10000 <= r <= 200000
        disc_ok = (4 * a * a * a + 27 * b * b) % p != 0
        g_on = on_curve(G, p, a, b)
        rG = ec_mul(r, G, p, a)
        rm1G = ec_mul(r - 1, G, p, a)
        g_order = (rG is None and rm1G == (G[0], (-G[1]) % p))
        Ncnt = point_count(p, a, b)
        order_ok = (Ncnt == cof * r)
        if not (p_ok and r_ok and disc_ok and g_on and g_order and order_ok):
            violations += 1

        secrets = [master.randrange(1, r) for _ in range(TRIALS)]
        Qs = [ec_mul(k, G, p, a) for k in secrets]
        theo_std = math.sqrt(math.pi * r / 2.0)
        theo_neg = math.sqrt(math.pi * r / 4.0)

        # (a) standard rho
        std_steps = []
        std_verified = 0
        for i in range(TRIALS):
            k, st, ok = solve_standard(
                G, Qs[i], p, a, r, random.Random(SEED * 1000 + ci * 1000 + i)
            )
            std_steps.append(st)
            if k is not None and ok and k == secrets[i] and ec_mul(k, G, p, a) == Qs[i]:
                std_verified += 1
            else:
                violations += 1
        mean_std, ratio_std, ci_lo_std, ci_hi_std, sd_std = ci95_ratio(
            std_steps, theo_std
        )

        variant_results = {}
        for variant, lookahead in (("naive", False), ("lookahead", True)):
            rows = []
            verified = 0
            for i in range(TRIALS):
                res = solve_negation_restart(
                    G, Qs[i], p, a, r,
                    random.Random(SEED * 3000 + ci * 1000 + i),
                    lookahead,
                )
                rows.append(res)
                if (res["k"] is not None and res["k"] == secrets[i]
                        and ec_mul(res["k"], G, p, a) == Qs[i]):
                    verified += 1
                else:
                    violations += 1
            steps_list = [x["steps"] for x in rows]
            mean_all, ratio_all, ci_lo, ci_hi, sd = ci95_ratio(
                steps_list, theo_neg
            )
            attempts = sum(x["attempts"] for x in rows)
            aborts = sum(x["aborts"] for x in rows)
            two_cyc = sum(x["two_cyc"] for x in rows)
            long_cyc = sum(x["long_cyc"] for x in rows)
            escapes = sum(x["escapes"] for x in rows)
            trials_had_abort = sum(x["had_abort"] for x in rows)
            trials_had_two_cyc = sum(x["had_two_cycle"] for x in rows)
            v = {
                "verified": verified,
                "mean_all": mean_all,
                "ratio_all": ratio_all,
                "ci_lo": ci_lo,
                "ci_hi": ci_hi,
                "attempts": attempts,
                "aborts": aborts,
                "two_cyc": two_cyc,
                "long_cyc": long_cyc,
                "escapes": escapes,
                "trials_had_abort": trials_had_abort,
                "trials_had_two_cyc": trials_had_two_cyc,
                "abort_rate_per_attempt": aborts / attempts if attempts else 0.0,
                "two_cyc_rate_per_attempt": two_cyc / attempts if attempts else 0.0,
                "abort_trial_rate": trials_had_abort / TRIALS,
                "two_cyc_trial_rate": trials_had_two_cyc / TRIALS,
            }
            variant_results[variant] = v
            out.update({
                f"c{ci}_{variant}_solved": verified,
                f"c{ci}_{variant}_verified": verified,
                f"c{ci}_{variant}_attempts_total": attempts,
                f"c{ci}_{variant}_fruitless_aborts_total": aborts,
                f"c{ci}_{variant}_two_cycle_aborts_total": two_cyc,
                f"c{ci}_{variant}_longer_cycle_aborts_total": long_cyc,
                f"c{ci}_{variant}_abort_rate_per_attempt": round(
                    v["abort_rate_per_attempt"], 6
                ),
                f"c{ci}_{variant}_two_cycle_rate_per_attempt": round(
                    v["two_cyc_rate_per_attempt"], 6
                ),
                f"c{ci}_{variant}_trials_with_abort": trials_had_abort,
                f"c{ci}_{variant}_trials_with_two_cycle_abort": trials_had_two_cyc,
                f"c{ci}_{variant}_abort_trial_rate": round(
                    v["abort_trial_rate"], 6
                ),
                f"c{ci}_{variant}_two_cycle_trial_rate": round(
                    v["two_cyc_trial_rate"], 6
                ),
                f"c{ci}_{variant}_escapes_total": escapes,
                f"c{ci}_{variant}_mean_steps_total": round(mean_all, 4),
                f"c{ci}_{variant}_ratio_sqrt_pi_r_over_4": round(ratio_all, 6),
                f"c{ci}_{variant}_ci95_ratio_lo": round(ci_lo, 6),
                f"c{ci}_{variant}_ci95_ratio_hi": round(ci_hi, 6),
            })

        lv = variant_results["lookahead"]
        nv = variant_results["naive"]
        look_in_band = 0.95 <= lv["ratio_all"] <= 1.08
        look_total_abort_ok = lv["abort_rate_per_attempt"] < 0.05
        look_2cyc_abort_ok = lv["two_cyc_rate_per_attempt"] < 0.05
        look_2cyc_trial_ok = lv["two_cyc_trial_rate"] < 0.05
        naive_2cyc_gt25 = nv["two_cyc_rate_per_attempt"] > 0.25
        all_look_mean_in_band &= look_in_band
        all_look_total_abort_lt5 &= look_total_abort_ok
        all_look_two_cyc_abort_lt5 &= look_2cyc_abort_ok
        all_look_two_cyc_trial_lt5 &= look_2cyc_trial_ok
        all_naive_two_cyc_gt25 &= naive_2cyc_gt25

        out.update({
            f"c{ci}_p": p,
            f"c{ci}_a": a,
            f"c{ci}_b": b,
            f"c{ci}_r": r,
            f"c{ci}_cofactor": cof,
            f"c{ci}_g_x": gx,
            f"c{ci}_g_y": gy,
            f"c{ci}_p_prime_ok": p_ok,
            f"c{ci}_r_prime_in_range_ok": r_ok,
            f"c{ci}_nonsingular_ok": disc_ok,
            f"c{ci}_g_on_curve_ok": g_on,
            f"c{ci}_g_order_r_unreduced_ok": g_order,
            f"c{ci}_direct_point_count": Ncnt,
            f"c{ci}_exact_full_order_cof_times_r_ok": order_ok,
            f"c{ci}_standard_solved": std_verified,
            f"c{ci}_standard_mean_steps": round(mean_std, 4),
            f"c{ci}_standard_ratio_sqrt_pi_r_over_2": round(ratio_std, 6),
            f"c{ci}_standard_ci95_ratio_lo": round(ci_lo_std, 6),
            f"c{ci}_standard_ci95_ratio_hi": round(ci_hi_std, 6),
            f"c{ci}_sqrt_pi_r_over_2": round(theo_std, 4),
            f"c{ci}_sqrt_pi_r_over_4": round(theo_neg, 4),
            f"c{ci}_lookahead_mean_ratio_in_0p95_1p08_ok": look_in_band,
            f"c{ci}_lookahead_total_abort_per_attempt_lt_0p05_ok": look_total_abort_ok,
            f"c{ci}_lookahead_two_cycle_abort_per_attempt_lt_0p05_ok": look_2cyc_abort_ok,
            f"c{ci}_lookahead_two_cycle_abort_per_trial_lt_0p05_ok": look_2cyc_trial_ok,
            f"c{ci}_naive_two_cycle_abort_per_attempt_gt_0p25_ok": naive_2cyc_gt25,
        })

        print(
            f"| {p} | standard | {std_verified}/{TRIALS} | {mean_std:.4f} | "
            f"{ratio_std:.4f} | [{ci_lo_std:.4f},{ci_hi_std:.4f}] | "
            f"100 | 0 (0/0) | 0 | 0 |",
            file=sys.stderr,
        )
        for variant in ("naive", "lookahead"):
            v = variant_results[variant]
            print(
                f"| {p} | {variant} | {v['verified']}/{TRIALS} | "
                f"{v['mean_all']:.4f} | {v['ratio_all']:.4f} | "
                f"[{v['ci_lo']:.4f},{v['ci_hi']:.4f}] | {v['attempts']} | "
                f"{v['aborts']} ({v['two_cyc']}/{v['long_cyc']}) | "
                f"{v['trials_had_two_cyc']}/{TRIALS} | {v['escapes']} |",
                file=sys.stderr,
            )

    # Hypothesis: lookahead mean step ratio in [0.95,1.08] on every curve
    # and fruitless 2-cycle abort rate <5% (naive >25%).  We track both
    # total fruitless abort per attempt and 2-cycle-specific abort rates
    # so the verdict is transparent under either abort-rate convention.
    hypothesis_holds = (
        all_look_mean_in_band
        and all_look_total_abort_lt5
        and all_look_two_cyc_abort_lt5
        and all_look_two_cyc_trial_lt5
        and all_naive_two_cyc_gt25
    )
    out.update({
        "all_lookahead_mean_ratio_in_band_ok": all_look_mean_in_band,
        "all_lookahead_total_abort_per_attempt_lt_0p05_ok": all_look_total_abort_lt5,
        "all_lookahead_two_cycle_abort_per_attempt_lt_0p05_ok": all_look_two_cyc_abort_lt5,
        "all_lookahead_two_cycle_abort_per_trial_lt_0p05_ok": all_look_two_cyc_trial_lt5,
        "all_naive_two_cycle_abort_per_attempt_gt_0p25_ok": all_naive_two_cyc_gt25,
        "violations": violations,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "arithmetic_checks_ok": violations == 0,
        "ok": violations == 0,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8809 verification in {elapsed:.3f}s; "
        f"lookahead mean-band={all_look_mean_in_band}, "
        f"total-abort<5%={all_look_total_abort_lt5}, "
        f"2cycle-abort/attempt<5%={all_look_two_cyc_abort_lt5}, "
        f"2cycle-abort/trial<5%={all_look_two_cyc_trial_lt5}, "
        f"naive-2cycle>25%={all_naive_two_cyc_gt25}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
