#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8610:
DP Pollard's rho memory-time trade-off on a certified prime-order curve
E/F_p: y^2 = x^3 + 3x + 16 over p=262147, N=262027 (~2^18), G=(5,211327).

For each DP bit-width d in {2,3,4,5,6,7}, run 80 seeded trials of a
20-step Teske adding walk with DP predicate (x(P) mod 2^d)=0.  Track:
  - first actual collision time t_coll (full point map diagnostic);
  - total steps until first repeated DP, t_stop;
  - empirical DP tail overhead t_stop - t_coll;
  - number of distinct DPs stored prior to the repeated DP;
  - recovered scalar k_rec via the DP collision relation, verifying
    k_rec*G = Q and k_rec = k_true on every solved trial.

A walk whose actual collision enters a DP-free cycle never repeats a DP;
such fruitless-cycle trials are detected after one full cycle and reported
separately (not silently discarded).  Means are over solved trials.

Compares mean stored DPs to theta*sqrt(pi*N/2) and total steps to
sqrt(pi*N/2) + 2^d.  Emits flat timing-free scalar ECDLP_RESULT_JSON.
Experimental finite-curve test only; no ECDLP complexity or security claim.
"""
import json
import math
import random
import time

P = 262147
A_COEF = 3
B_COEF = 16
N = 262027
G = (5, 211327)
D_LIST = (2, 3, 4, 5, 6, 7)
ATTEMPTS_PER_D = 80
WALK_STEPS = 20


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


def on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x * x + A_COEF * x + B_COEF)) % P == 0


def ec_add(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A_COEF) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, Pt):
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return R


def main():
    t0 = time.perf_counter()
    violations = 0
    p_ok = is_prime(P)
    n_ok = is_prime(N)
    disc = (4 * pow(A_COEF, 3, P) + 27 * B_COEF * B_COEF) % P
    g_ok = on_curve(G)
    hasse_ok = abs(P + 1 - N) <= 2 * math.isqrt(P) + 1
    nG = ec_mul_unreduced(N, G)
    nm1G = ec_mul_unreduced(N - 1, G)
    order_ok = (nG is None and nm1G == (G[0], (-G[1]) % P))
    if not (p_ok and n_ok and disc != 0 and g_ok and hasse_ok and order_ok):
        violations += 1

    baseline = math.sqrt(math.pi * N / 2.0)
    out = {
        "task": "T-8610",
        "no_security_claim": True,
        "p": P,
        "curve_a": A_COEF,
        "curve_b": B_COEF,
        "N": N,
        "Gx": G[0],
        "Gy": G[1],
        "p_prime_ok": p_ok,
        "N_prime_ok": n_ok,
        "disc_nonzero_ok": disc != 0,
        "G_on_curve_ok": g_ok,
        "hasse_ok": hasse_ok,
        "unreduced_order_ok": order_ok,
        "baseline_sqrt_piN_over_2": round(baseline, 4),
        "attempts_per_d": ATTEMPTS_PER_D,
        "walk_steps": WALK_STEPS,
    }

    total_attempts = 0
    total_solved = 0
    total_failed_fruitless = 0
    total_verified = 0
    within15_count = 0
    tail_below5_count = 0

    for d in D_LIST:
        theta = 1.0 / (1 << d)
        dp_mask = (1 << d) - 1
        rng = random.Random(861000 + d)
        trial_steps = []
        trial_stored = []
        trial_tail = []
        solved = 0
        failed_fruitless = 0
        verified = 0
        for _ in range(ATTEMPTS_PER_D):
            total_attempts += 1
            k_true = rng.randrange(2, N - 1)
            Q = ec_mul_unreduced(k_true, G)
            # 20-step Teske adding table R_i = u_i G + v_i Q.
            table = []
            for _ in range(WALK_STEPS):
                u = rng.randrange(1, N)
                v = rng.randrange(1, N)
                R = ec_add(ec_mul_unreduced(u, G), ec_mul_unreduced(v, Q))
                table.append((R, u, v))
            salt = rng.getrandbits(64)
            a0 = rng.randrange(1, N)
            b0 = rng.randrange(1, N)
            Pt = ec_add(ec_mul_unreduced(a0, G), ec_mul_unreduced(b0, Q))
            ca, cb = a0, b0
            seen_all = {Pt: (0, ca, cb)}
            dp_seen = {}
            stored = 0
            t = 0
            collision_time = None
            cycle_len = None
            if Pt is not None and (Pt[0] & dp_mask) == 0:
                dp_seen[Pt] = (0, ca, cb)
                stored += 1
            dp_prev = None
            dp_cur = None
            stop = False
            failure = False
            while True:
                t += 1
                x = 0 if Pt is None else Pt[0]
                idx = (((x ^ salt) * 0x9E3779B97F4A7C15) >> 48) % WALK_STEPS
                R, u, v = table[idx]
                Pt = ec_add(Pt, R)
                ca = (ca + u) % N
                cb = (cb + v) % N
                if collision_time is None:
                    if Pt in seen_all:
                        collision_time = t
                        s_prev, a_prev, b_prev = seen_all[Pt]
                        cycle_len = t - s_prev
                    else:
                        seen_all[Pt] = (t, ca, cb)
                elif cycle_len is not None and t >= collision_time + cycle_len:
                    # Completed a full cycle after collision without DP repeat:
                    # the cycle is DP-free (fruitless).
                    failure = True
                    break
                if Pt is not None and (Pt[0] & dp_mask) == 0:
                    if Pt in dp_seen:
                        s_prev, a_prev, b_prev = dp_seen[Pt]
                        dp_prev = (s_prev, a_prev, b_prev)
                        dp_cur = (t, ca, cb)
                        stop = True
                        break
                    else:
                        dp_seen[Pt] = (t, ca, cb)
                        stored += 1
                if t > 100000:
                    failure = True
                    break
            if failure or not stop or collision_time is None:
                failed_fruitless += 1
                continue
            s_prev, a_prev, b_prev = dp_prev
            t_stop, a_cur, b_cur = dp_cur
            db = (b_cur - b_prev) % N
            if db == 0:
                failed_fruitless += 1
                continue
            k_rec = ((a_prev - a_cur) * pow(db, -1, N)) % N
            solved += 1
            if ec_mul_unreduced(k_rec, G) == Q and k_rec == k_true:
                verified += 1
            else:
                violations += 1
            tail_overhead = t_stop - collision_time
            if tail_overhead < 0:
                violations += 1
            trial_steps.append(t_stop)
            trial_stored.append(stored)
            trial_tail.append(tail_overhead)

        total_solved += solved
        total_verified += verified
        total_failed_fruitless += failed_fruitless
        mean_steps = sum(trial_steps) / len(trial_steps) if trial_steps else 0.0
        mean_stored = sum(trial_stored) / len(trial_stored) if trial_stored else 0.0
        mean_tail = sum(trial_tail) / len(trial_tail) if trial_tail else 0.0

        theory_stored = theta * baseline
        stored_ratio = mean_stored / theory_stored if theory_stored else 0.0
        theory_steps = baseline + (1 << d)
        steps_ratio = mean_steps / theory_steps
        tail_fraction = mean_tail / baseline
        tail_fraction_total = mean_tail / mean_steps if mean_steps else 0.0
        within15 = 0.85 <= stored_ratio <= 1.15
        if within15:
            within15_count += 1
        tail_below5 = tail_fraction <= 0.05
        if tail_below5:
            tail_below5_count += 1

        prefix = f"d{d}"
        out[f"{prefix}_theta"] = round(theta, 8)
        out[f"{prefix}_attempts"] = ATTEMPTS_PER_D
        out[f"{prefix}_solved"] = solved
        out[f"{prefix}_verified"] = verified
        out[f"{prefix}_fruitless_cycles"] = failed_fruitless
        out[f"{prefix}_mean_total_steps"] = round(mean_steps, 4)
        out[f"{prefix}_mean_stored_dps"] = round(mean_stored, 4)
        out[f"{prefix}_mean_tail_overhead"] = round(mean_tail, 4)
        out[f"{prefix}_theory_stored"] = round(theory_stored, 4)
        out[f"{prefix}_stored_ratio"] = round(stored_ratio, 4)
        out[f"{prefix}_stored_within15pct"] = within15
        out[f"{prefix}_theory_steps_sqrt_plus_2d"] = round(theory_steps, 4)
        out[f"{prefix}_steps_ratio_to_theory"] = round(steps_ratio, 4)
        out[f"{prefix}_tail_over_baseline"] = round(tail_fraction, 4)
        out[f"{prefix}_tail_over_total_steps"] = round(tail_fraction_total, 4)
        out[f"{prefix}_tail_below5pct_baseline"] = tail_below5

        if not (solved >= 50 and verified == solved and len(trial_steps) == solved):
            violations += 1

    elapsed = time.perf_counter() - t0
    out["total_attempts"] = total_attempts
    out["total_solved"] = total_solved
    out["total_failed_fruitless"] = total_failed_fruitless
    out["total_verified"] = total_verified
    out["densities_stored_within15pct"] = within15_count
    out["densities_tail_below5pct_baseline"] = tail_below5_count
    out["violations"] = violations
    out["all_checks_passed"] = (
        violations == 0
        and total_attempts == len(D_LIST) * ATTEMPTS_PER_D
        and total_solved >= len(D_LIST) * 50
        and total_verified == total_solved
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"Completed T-8610 verification in {elapsed:.3f}s")
    print(
        f"attempts={total_attempts}, solved={total_solved}, verified={total_verified}, "
        f"fruitless={total_failed_fruitless}, within15={within15_count}/{len(D_LIST)}, "
        f"tail<5%={tail_below5_count}/{len(D_LIST)}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
