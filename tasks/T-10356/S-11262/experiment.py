#!/usr/bin/env python3
"""
T-10356: 2-cycle basin fraction and entry-time scaling at larger p for
negation-map walks on prime-order short Weierstrass curves.

Model (all parameters are stated explicitly):
  E/F_p : y^2 = x^3 + a*x + b, with p and r = #E(F_p) both prime.
  G is a generator (any non-identity point, since r is prime).
  The coefficient walk is X_i = [k_i]G, with R_j = [s_j]G.
  Canonical negation representative: canon(P) = (x, min(y,p-y)).
  The step index is j_i = h(x(X_i)) = x([k_i]G) mod L.
  The next coefficient is the canonical representative of k_i + s_{j_i} mod r:
      z = (k_i + s_{j_i}) mod r,
      k_{i+1} = z if is_canon(z) else r-z   (with r-z = 0 when z=0).
  A 2-cycle in the canonical quotient is k_{i+2} = k_i with k_{i+1} != k_i;
  tau is the index of its first point.  The walk cap is 20*L transitions;
  starts with no tau by the cap are right-censored at 20L.

The "fresh-step joint hit" is the T-10225 proxy event at step i:
      h(z) == h(k_i)   and   y(z) > p/2,
where z = k_i + s_{h(k_i)} mod r before canonicalisation.  Its uniform
value is 1/(2L).  It is reported separately from the actual 2-cycle entry
(basin) so that the fresh-step hazard is not conflated with absorbing-state
counting.

The script is deterministic and pure standard library.  Default settings meet
the task: 4 certified curves, L in {8,16,32,64}, 10 step sets per cell, and
2000 uniform canonical starts per (p,L) cell (10 blocks of 200).
"""

import argparse
import json
import math
import sys
import time

MASK64 = (1 << 64) - 1


# ---------------------------------------------------------------------------
# Curve parameters (p, a, b, r = #E(F_p) prime, generator G).  r was obtained
# by exact point counting (direct x-sweep) and is re-verified below.
# ---------------------------------------------------------------------------
CURVES = [
    dict(p=131203, a=0, b=3, r=131707, G=(1, 131201)),
    dict(p=262147, a=3, b=16, r=262027, G=(0, 4)),
    dict(p=700237, a=0, b=2, r=700933, G=(1, 523440)),
    dict(p=1048573, a=0, b=2, r=1049791, G=(1, 1047549)),
]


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    """Exact #E(F_p) by direct x-sweep (used to certify r)."""
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        l = legendre(rhs, p)
        if l:
            n += 1 + l
    return n


def inv(a, p):
    return pow(a % p, -1, p)


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    while k > 0:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


def tonelli(n, p):
    """Square root mod odd prime p (Tonelli-Shanks)."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def find_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = tonelli(rhs, p)
        if y is not None:
            return (x, y)
    return None


def splitmix64(state):
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    z = z ^ (z >> 31)
    return state, z


def make_step_set(r, L, seed):
    """L distinct nonzero multipliers s_j in [1, r-1], deterministic."""
    out = []
    seen = set()
    state = seed & MASK64
    while len(out) < L:
        state, z = splitmix64(state)
        v = z % (r - 1) + 1
        if v not in seen:
            seen.add(v)
            out.append(v)
    return out


def build_tables(curve):
    """Return xs[k]=x([k]G) and is_can[k] (1 if y([k]G)<p/2)."""
    p, a, b, r, G = curve["p"], curve["a"], curve["b"], curve["r"], curve["G"]
    xs = [0] * r
    is_can = bytearray(r)
    is_can[0] = 1
    P = G
    x0, y0 = P
    xs[1] = x0
    is_can[1] = 1 if 2 * y0 < p else 0
    for k in range(2, r):
        P = ec_add(P, G, p, a)
        x, y = P
        xs[k] = x
        is_can[k] = 1 if 2 * y < p else 0
    return xs, is_can


def make_starts(r, is_can, n, seed):
    """n uniform canonical non-identity representatives, deterministic."""
    out = []
    state = seed & MASK64
    while len(out) < n:
        state, z = splitmix64(state)
        k = z % (r - 1) + 1  # in [1, r-1]
        if not is_can[k]:
            k = r - k
            if k == r:
                k = 0
        if k != 0:
            out.append(k)
    return out


def simulate_start(k0, s, h, is_can, r, cap):
    """Run one canonical negation-map walk.

    Returns (tau, joint_hits, steps):
      tau        first point index of the first true 2-cycle, or None if the
                 walk is censored at the cap;
      joint_hits number of fresh-step joint-hit events observed while running
                 up to the first 2-cycle closure (or the cap).  A joint hit
                 implies a 2-cycle whose first point is the current index, so
                 for an entering walk this is 0 or 1;
      steps      number of transitions processed (closure index for an
                 entering walk, cap for a censored walk).
    """
    k = k0
    k_prev1 = None
    done = 0
    joint_hits = 0
    while done < cap:
        j = h[k]
        z = k + s[j]
        if z >= r:
            z -= r
        cur_hit = 1 if (h[z] == j and not is_can[z]) else 0
        joint_hits += cur_hit
        if is_can[z]:
            k_next = z
        else:
            k_next = r - z
            if k_next == r:
                k_next = 0
        done += 1
        if k_prev1 is not None and k_next == k_prev1 and k_next != k:
            # closure just processed at step done; tau = done-2.
            tau = done - 2
            return tau, joint_hits, done
        k_prev1 = k
        k = k_next
    return None, joint_hits, done


def wilson(k, n, z=1.959963984540054):
    if n == 0:
        return (0.0, 0.0, 0.0)
    phat = k / n
    denom = 1 + z * z / n
    centre = (phat + z * z / (2 * n)) / denom
    half = z * math.sqrt(phat * (1 - phat) / n + z * z / (4 * n * n)) / denom
    return (phat, max(0.0, centre - half), min(1.0, centre + half))


def km_median(taus, cap):
    """Kaplan-Meier median for right-censored entry times (censored at cap)."""
    n = len(taus)
    if n == 0:
        return None, 1.0
    at_risk = n
    surv = 1.0
    median = None
    for t in range(0, cap + 1):
        d = 0
        for x in taus:
            if x == t:
                d += 1
        if d:
            surv *= 1.0 - d / at_risk
            if median is None and surv <= 0.5:
                median = t
        if t == cap:
            at_risk -= sum(1 for x in taus if x is None)
        else:
            at_risk -= d
    return median, surv


def quantile(sorted_vals, q):
    if not sorted_vals:
        return None
    if len(sorted_vals) == 1:
        return float(sorted_vals[0])
    pos = q * (len(sorted_vals) - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(sorted_vals[lo])
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (pos - lo)


def geometric_rate(T, h0):
    """E[(T-tau+1)_+]/T for tau ~ Geometric(h0) on {0,1,2,...}."""
    if T <= 0:
        return 0.0
    total = 0.0
    pow_term = 1.0  # (1-h0)^t
    for t in range(0, T + 1):
        total += (T - t + 1) * pow_term * h0
        pow_term *= (1.0 - h0)
    return total / T


def geometric_cum(T, h0):
    """P(tau <= T) for tau ~ Geometric(h0) on {0,1,2,...}."""
    return 1.0 - (1.0 - h0) ** (T + 1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true",
                    help="small smoke test (fewer curves/starts/L values)")
    ap.add_argument("--no-certify", action="store_true",
                    help="skip exact #E re-counting (faster smoke test)")
    ap.add_argument("--out", default=None, help="write full JSON here")
    args = ap.parse_args()

    t_start = time.time()
    curves = CURVES
    if args.quick:
        curves = curves[:2]
    L_values = [8, 16, 32, 64]
    if args.quick:
        L_values = [8, 16]
    starts_per_cell = 200 if args.quick else 2000
    n_sets = 10
    cap_mult = 20

    results = {
        "task": "T-10356",
        "definition": {
            "walk": "X_{i+1} = canon(X_i + R_{h(x(X_i))}), R_j=[s_j]G, "
                    "h(x)=x mod L, canon(x,y)=(x,min(y,p-y))",
            "two_cycle": "k_{i+2}=k_i with k_{i+1} != k_i in canonical "
                         "representatives; tau is the first point index",
            "cap": "20*L transitions; no tau by cap is right-censored",
            "fresh_step_joint_hit": "h(z)==h(k_i) and y(z)>p/2 for "
                                    "z=k_i+s_{h(k_i)} mod r; uniform value 1/(2L)",
            "naive_inwalk_prediction": "tau ~ Geometric(h0=1/(2L)) on {0,1,...}; "
                                      "E[(T-tau+1)_+]/T",
        },
        "curves": [],
        "cells": [],
        "scaling_by_L": {},
        "ok": True,
    }

    # ------------------------------------------------------------------
    # Certify curves, build coefficient tables once per curve, and run cells.
    # ------------------------------------------------------------------
    for curve in curves:
        p, a, b, r = curve["p"], curve["a"], curve["b"], curve["r"]
        if not is_prime(p):
            raise SystemExit(f"p={p} is not prime")
        if not is_prime(r):
            raise SystemExit(f"r={r} is not prime")
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            raise SystemExit(f"singular curve p={p},a={a},b={b}")
        if not args.no_certify:
            counted = count_points(p, a, b)
            if counted != r:
                raise SystemExit(f"point count mismatch for p={p}: {counted} != {r}")
        if ec_mul(r, curve["G"], p, a) is not None:
            raise SystemExit(f"G does not have order r for p={p}")

        xs, is_can = build_tables(curve)
        # sanity: x is invariant under k -> -k
        for k in (1, 2, 12345 % max(r - 1, 1), r - 1):
            if xs[k] != xs[(r - k) % r]:
                raise SystemExit(f"x parity failure p={p} k={k}")

        starts = make_starts(r, is_can, starts_per_cell,
                             0xC0FFEE123456789 ^ (p * 0x9E3779B97F4A7C15))
        results["curves"].append({
            "p": p, "a": a, "b": b, "r": r,
            "generator_G": [curve["G"][0], curve["G"][1]],
            "point_count_verified": (not args.no_certify),
            "bits_p": p.bit_length(), "bits_r": r.bit_length(),
        })

        for L in L_values:
            cap = cap_mult * L
            p0 = 1.0 / (2 * L)
            h = [x % L for x in xs]
            cell_records = []  # (tau, joint_hits, steps) per start
            set_summaries = []

            for c in range(n_sets):
                seed = (0x51ED + p * 1000003 + L * 10007 + c * 7919) & MASK64
                s = make_step_set(r, L, seed)
                block = starts[c * 200:(c + 1) * 200]
                if len(block) < 200:
                    block = block + [starts[i % len(starts)]
                                     for i in range(len(block), 200)]
                taus = []
                hits = []
                tots = []
                for k0 in block:
                    tau, hit, tot = simulate_start(k0, s, h, is_can, r, cap)
                    taus.append(tau)
                    hits.append(hit)
                    tots.append(tot)
                    cell_records.append((tau, hit, tot))
                entering = sum(1 for t in taus if t is not None)
                joint_walks_c = sum(1 for t, hh in zip(taus, hits)
                                   if t is not None and hh > 0)
                entering_steps_c = sum(tot for t, tot in zip(taus, tots)
                                       if t is not None)
                set_summaries.append({
                    "set": c, "seed": seed, "n": len(block),
                    "entering": entering,
                    "censored": len(block) - entering,
                    "basin_fraction": entering / len(block),
                    "mean_entry_given_entering":
                        (sum(t for t in taus if t is not None) / entering
                         if entering else None),
                    "mean_steps_entering":
                        (entering_steps_c / entering if entering else None),
                    "joint_hit_rate":
                        (joint_walks_c / sum(tots) if sum(tots) else None),
                    "joint_hit_rate_entering":
                        (joint_walks_c / entering_steps_c
                         if entering_steps_c else None),
                    "joint_hit_entry_fraction":
                        (joint_walks_c / entering if entering else None),
                    "joint_hit_events": sum(hits),
                    "first_steps": s[:min(L, 8)],
                })

            taus_all = [rec[0] for rec in cell_records]
            hits_all = [rec[1] for rec in cell_records]
            tots_all = [rec[2] for rec in cell_records]
            entering = [t for t in taus_all if t is not None]
            n_ent = len(entering)
            n_tot = len(taus_all)
            basin = n_ent / n_tot
            basin_lo, basin_hi = wilson(n_ent, n_tot)[1:]
            total_hits = sum(hits_all)
            total_steps = sum(tots_all)
            joint_walks = sum(1 for tau, hh, st in cell_records
                              if tau is not None and hh > 0)
            entering_steps_total = sum(st for tau, hh, st in cell_records
                                       if tau is not None)
            hit_rate = joint_walks / total_steps if total_steps else None
            hit_rate_entering = (joint_walks / entering_steps_total
                                 if entering_steps_total else None)
            if hit_rate_entering is not None and entering_steps_total > 0:
                se_ent = math.sqrt(p0 * (1 - p0) / entering_steps_total)
                z_entering = ((hit_rate_entering - p0) / se_ent
                              if se_ent > 0 else None)
            else:
                z_entering = None
            # naive z treating steps as independent (for reporting only)
            if hit_rate is not None and total_steps > 0:
                se_naive = math.sqrt(p0 * (1 - p0) / total_steps)
                z_naive = (hit_rate - p0) / se_naive if se_naive > 0 else None
            else:
                z_naive = None
            # cluster bootstrap over starts for a clustering-aware z
            B = 400
            rng_state = 0xABCDE123456789 ^ (p * 1000003 ^ L * 7919)
            boot_rates = []
            for _ in range(B):
                rng_state, z1 = splitmix64(rng_state)
                rs = z1 % n_tot
                # simple resampling with replacement via splitmix
                sh = 0
                st = 0
                # draw n_tot starts (could be optimized; B modest)
                for ii in range(n_tot):
                    rng_state, z2 = splitmix64(rng_state)
                    idx = z2 % n_tot
                    st += 1 if cell_records[idx][1] > 0 else 0
                    sh += cell_records[idx][2]
                boot_rates.append(st / sh if sh else 0.0)
            boot_rates.sort()
            se_boot = (boot_rates[int(0.975 * len(boot_rates))] -
                       boot_rates[int(0.025 * len(boot_rates))]) / (2 * 1.959963984540054) \
                if len(boot_rates) > 1 else 0.0
            z_boot = (hit_rate - p0) / se_boot if se_boot > 0 else None

            taus_sorted = sorted(entering)
            entry_stats = {
                "n_entering": n_ent,
                "n_censored": n_tot - n_ent,
                "censor_fraction": (n_tot - n_ent) / n_tot,
                "mean_given_entering": (sum(entering) / n_ent if n_ent else None),
                "median_given_entering": quantile(taus_sorted, 0.5),
                "q25_given_entering": quantile(taus_sorted, 0.25),
                "q75_given_entering": quantile(taus_sorted, 0.75),
                "km_median": km_median(taus_all, cap)[0],
                "km_survival_at_cap": km_median(taus_all, cap)[1],
                "mean_over_2L": (sum(entering) / n_ent / (2 * L)
                                 if n_ent else None),
            }

            inwalk = []
            for T in (10, 20, 50):
                obs_sum = 0.0
                obs_cum = 0
                for t in taus_all:
                    if t is not None and t <= T:
                        obs_sum += (T - t + 1) / T
                        obs_cum += 1
                obs_rate = obs_sum / n_tot
                obs_cum_rate = obs_cum / n_tot
                pred_rate = geometric_rate(T, p0)
                pred_cum = geometric_cum(T, p0)
                inwalk.append({
                    "T": T,
                    "observed_inwalk_rate": obs_rate,
                    "naive_hazard_prediction": pred_rate,
                    "ratio_observed_over_prediction":
                        obs_rate / pred_rate if pred_rate else None,
                    "observed_cumulative_incidence": obs_cum_rate,
                    "naive_cumulative_incidence": pred_cum,
                })

            results["cells"].append({
                "p": p, "L": L, "cap": cap, "p0_1_over_2L": p0,
                "n_sets": n_sets, "n_starts": n_tot,
                "basin_fraction": basin,
                "basin_wilson95": [basin_lo, basin_hi],
                "joint_hit_rate": hit_rate,
                "joint_hit_rate_naive_z": z_naive,
                "joint_hit_rate_bootstrap_z": z_boot,
                "joint_hit_rate_entering": hit_rate_entering,
                "joint_hit_rate_entering_naive_z": z_entering,
                "entering_steps_total": entering_steps_total,
                "mean_steps_entering": (entering_steps_total / n_ent
                                        if n_ent else None),
                "joint_hit_steps": total_steps,
                "joint_hit_events": total_hits,
                "joint_hit_walks": joint_walks,
                "joint_hit_entry_fraction":
                    (joint_walks / n_ent if n_ent else None),
                "mean_tau": (sum(entering) / n_ent if n_ent else None),
                "inverse_mean_tau": ((n_ent / sum(entering)) if n_ent and sum(entering) else None),
                "entry_time": entry_stats,
                "naive_inwalk_rates": inwalk,
                "step_sets": set_summaries,
            })

    # ------------------------------------------------------------------
    # Scaling by L: basin fraction per p and boundedness test.
    # ------------------------------------------------------------------
    for L in L_values:
        rows = [c for c in results["cells"] if c["L"] == L]
        rows.sort(key=lambda c: c["p"])
        vals = [c["basin_fraction"] for c in rows]
        ratios = [c["entry_time"]["mean_over_2L"] for c in rows
                  if c["entry_time"]["mean_over_2L"] is not None]
        results["scaling_by_L"][str(L)] = {
            "basin_by_p": [
                {"p": c["p"], "basin_fraction": c["basin_fraction"],
                 "wilson95": c["basin_wilson95"]}
                for c in rows
            ],
            "min_basin": min(vals) if vals else None,
            "max_basin": max(vals) if vals else None,
            "bounded_away_0.05_0.95": bool(vals) and
            all(0.05 <= v <= 0.95 for v in vals),
            "bounded_away_0.01_0.99": bool(vals) and
            all(0.01 <= v <= 0.99 for v in vals),
            "median_mean_tau_over_2L": (
                sorted(ratios)[len(ratios) // 2] if ratios else None),
            "all_mean_tau_below_2L": bool(ratios) and all(r < 1 for r in ratios),
            "mean_entry_given_entering_by_p": [
                {"p": c["p"], "mean": c["entry_time"]["mean_given_entering"],
                 "over_2L": c["entry_time"]["mean_over_2L"]}
                for c in rows
            ],
        }

    results["runtime_seconds"] = time.time() - t_start
    results["quick_mode"] = bool(args.quick)
    results["starts_per_cell"] = starts_per_cell
    results["step_sets_per_cell"] = n_sets

    # Human-readable summary to stderr; stdout is one clean JSON object.
    print(json.dumps(results, sort_keys=True))
    if args.out:
        with open(args.out, "w") as f:
            json.dump(results, f, indent=1, sort_keys=True)


if __name__ == "__main__":
    main()
