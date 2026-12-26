#!/usr/bin/env python3
"""
T-9618: Larger-N confirmation of the s=8 >1.08 threshold and 32->64 saturation

ECDLP collision-walk experiment on prime-order curves y^2 = x^3 + x + b over F_p.

Protocol (per T-9615):
  - Curves: E1 p=4001 b=27 r=4019; E2 p=8009 b=77 r=7919;
            E3 p=12007 b=28 r=12043; E4 p=16001 b=26 r=15859
  - Smallest-x order-r generator P
  - Offsets M_j = [j+1]P + [2^j]Q for j = 0..s-1
  - Partition: x-coordinate mod s, s in {8, 16, 32, 64}
  - Canonical negation: y -> min(y, p-y)
  - Deterministic double-on-cycle escape on useless cycles; O-point direct solve
  - N=400 deterministic paired instances per curve
  - Verify [k]P == Q for every instance
  - c = walk_additions / sqrt(r)

Hypotheses:
  H1: pooled s=8 mean c has 95% lower bound > 1.08
  H2: paired 32->64 delta_c 95% CI within [-0.05, +0.05] and includes 0
"""

import random
import math
import json
import sys
from sympy.ntheory import sqrt_mod

# ---------------------------------------------------------------------------
# Curve parameters
# ---------------------------------------------------------------------------
CURVES = [
    {"name": "E1", "p": 4001,  "b": 27,  "r": 4019},
    {"name": "E2", "p": 8009,  "b": 77,  "r": 7919},
    {"name": "E3", "p": 12007, "b": 28,  "r": 12043},
    {"name": "E4", "p": 16001, "b": 26,  "r": 15859},
]

N_INSTANCES = 400
S_VALUES = [8, 16, 32, 64]
SEED = 9618
MAX_RESTARTS = 30
MAX_STEPS_FACTOR = 12


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p: y^2 = x^3 + x + b
# Point at infinity = None
# ---------------------------------------------------------------------------
def inv_mod(a, m):
    return pow(a % m, -1, m)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 1) % p) * inv_mod(2 * y1, p) % p
    else:
        lam = ((y2 - y1) % p) * inv_mod((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    if P is None:
        return None
    if k < 0:
        return ec_mul(-k, (P[0], (-P[1]) % p), p)
    result = None
    addend = P
    kk = k
    while kk > 0:
        if kk & 1:
            result = ec_add(result, addend, p)
        addend = ec_add(addend, addend, p)
        kk >>= 1
    return result


def ec_canonical(P, p):
    if P is None:
        return None
    x, y = P
    return (x, min(y, p - y))


def find_generator(p, b, r):
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        roots = [y] if y == 0 else [y, p - y]
        for yy in roots:
            P = (x, yy)
            Pc = ec_canonical(P, p)
            if Pc is None:
                continue
            if ec_mul(r, P, p) is None:
                return Pc
    return None


# ---------------------------------------------------------------------------
# Optimized collision walk
# ---------------------------------------------------------------------------
def run_instance(P, Q, p, r, s, M_list, start_mult=1):
    sqrt_r = math.sqrt(r)
    inv_r = None

    for restart in range(MAX_RESTARTS):
        sm = (start_mult + restart) % r
        if sm == 0:
            sm = 1
        R = ec_mul(sm, P, p)
        if R is None:
            continue
        R = ec_canonical(R, p)
        if R is None:
            continue
        a = sm % r
        b = 0
        seen = {R: (a, b)}
        additions = 0

        max_steps = int(MAX_STEPS_FACTOR * math.sqrt(r)) + 10
        for step in range(max_steps):
            j = R[0] % s
            M_j = M_list[j]
            R_new = ec_add(R, M_j, p)
            if R_new is None:
                denom = (b + (1 << j)) % r
                if denom != 0:
                    k = (-(a + (j + 1)) * pow(denom, -1, r)) % r
                    if ec_mul(k, P, p) == Q:
                        c = additions / sqrt_r
                        return c, additions, True, k, "solved_at_O"
                break
            additions += 1
            R_can = ec_canonical(R_new, p)

            if R_new == R_can:
                a = (a + (j + 1)) % r
                b = (b + (1 << j)) % r
            else:
                a = (-(a + (j + 1))) % r
                b = (-(b + (1 << j))) % r

            R = R_can

            if R in seen:
                a1, b1 = seen[R]
                denom = (b1 - b) % r
                if denom != 0:
                    k = ((a - a1) * pow(denom, -1, r)) % r
                    if ec_mul(k, P, p) == Q:
                        c = additions / sqrt_r
                        return c, additions, True, k, "solved_at_collision"
                # Useless cycle: deterministic escape
                esc = (step + restart + 1) % r
                if esc == 0:
                    esc = 1
                R_esc = ec_add(R, ec_mul(esc, P, p), p)
                if R_esc is None:
                    break
                R_esc = ec_canonical(R_esc, p)
                if R_esc is None:
                    break
                a = (a + esc) % r
                R = R_esc
                seen = {R: (a, b)}
                continue
            else:
                seen[R] = (a, b)

    return 0.0, additions, False, None, "max_restarts_exceeded"


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------
def main():
    rng = random.Random(SEED)
    all_results = []
    failure_reasons = {}

    print("=== T-9618: ECDLP collision-walk experiment ===")
    print(f"Curves: {[c['name'] for c in CURVES]}")
    print(f"Instances per curve: {N_INSTANCES}")
    print(f"Partition sizes: {S_VALUES}")
    print(f"Seed: {SEED}")
    print()

    for curve_idx, curve in enumerate(CURVES):
        p, b, r = curve["p"], curve["b"], curve["r"]
        print(f"--- {curve['name']}: p={p}, b={b}, r={r} ---")

        P = find_generator(p, b, r)
        if P is None:
            print(f"  ERROR: no generator found for {curve['name']}")
            sys.exit(1)
        print(f"  Generator P = {P}")
        assert ec_mul(r, P, p) is None

        sqrt_r = math.sqrt(r)
        print(f"  sqrt(r) = {sqrt_r:.4f}")

        # Precompute multiples of P: [j]P for j=0..64
        P_mult = [None] * 65
        P_mult[0] = None
        P_mult[1] = P
        for j in range(2, 65):
            P_mult[j] = ec_add(P_mult[j - 1], P, p)

        for inst in range(N_INSTANCES):
            n = rng.randint(1, r - 1)
            Q = ec_mul(n, P, p)
            assert Q is not None

            # Compute [2^j]Q iteratively: Q0=Q, Q_{j+1} = [2]Q_j
            pow2_Q = [Q]
            for j in range(1, 64):
                pow2_Q.append(ec_add(pow2_Q[-1], pow2_Q[-1], p))

            # M_j = [j+1]P + [2^j]Q for j=0..63
            M_list = []
            for j in range(64):
                M_j = ec_add(P_mult[j + 1], pow2_Q[j], p)
                M_list.append(M_j)

            for s in S_VALUES:
                c, additions, success, k, reason = run_instance(
                    P, Q, p, r, s, M_list, start_mult=1
                )
                all_results.append({
                    "curve": curve["name"], "instance": inst, "n": n, "s": s,
                    "c": c, "additions": additions, "success": success, "k": k,
                    "failure_reason": reason,
                })
                failure_reasons[reason] = failure_reasons.get(reason, 0) + 1

        print(f"  Completed {N_INSTANCES} instances")
        if curve_idx < len(CURVES) - 1:
            print()

    # -----------------------------------------------------------------------
    # Aggregate results
    # -----------------------------------------------------------------------
    print()
    print("=== RESULTS ===")
    print(f"Failure reasons: {failure_reasons}")

    summaries = {}
    for s in S_VALUES:
        c_values = [r["c"] for r in all_results if r["s"] == s and r["success"]]
        n_vals = len(c_values)
        if n_vals == 0:
            print(f"s={s}: no successful results")
            summaries[s] = {"n": 0}
            continue
        mean_c = sum(c_values) / n_vals
        var_c = sum((x - mean_c) ** 2 for x in c_values) / (n_vals - 1) if n_vals > 1 else 0.0
        std_c = math.sqrt(var_c)
        se_c = std_c / math.sqrt(n_vals)
        ci_lo = mean_c - 1.96 * se_c
        ci_hi = mean_c + 1.96 * se_c

        print(f"s={s}: n={n_vals}, mean_c={mean_c:.6f}, std={std_c:.6f}, "
              f"SE={se_c:.6f}, 95% CI=[{ci_lo:.6f}, {ci_hi:.6f}]")
        summaries[s] = {
            "n": n_vals, "mean_c": mean_c, "std": std_c, "se": se_c,
            "ci_lo": ci_lo, "ci_hi": ci_hi,
        }

        for curve in CURVES:
            cc = [r["c"] for r in all_results
                  if r["s"] == s and r["curve"] == curve["name"] and r["success"]]
            if cc:
                cm = sum(cc) / len(cc)
                print(f"  {curve['name']}: n={len(cc)}, mean_c={cm:.6f}")

    # -----------------------------------------------------------------------
    # Hypothesis H1: s=8 > 1.08 with 95% lower bound
    # -----------------------------------------------------------------------
    s8 = summaries.get(8, {})
    n8 = s8.get("n", 0)
    h1_supported = False
    if n8 > 0:
        mean_c8 = s8["mean_c"]
        ci_lo_c8 = s8["ci_lo"]
        h1_supported = ci_lo_c8 > 1.08
        print()
        print(f"H1 (s=8 > 1.08): mean_c={mean_c8:.6f}, 95% lower bound={ci_lo_c8:.6f}, "
              f"threshold=1.08 -> {'SUPPORTED' if h1_supported else 'REFUTED'}")

    # -----------------------------------------------------------------------
    # Hypothesis H2: paired 32->64 delta_c within [-0.05, +0.05] including 0
    # -----------------------------------------------------------------------
    paired = {}
    for r in all_results:
        if r["success"] and r["s"] in (32, 64):
            key = (r["curve"], r["instance"])
            if key not in paired:
                paired[key] = {}
            paired[key][r["s"]] = r["c"]

    deltas = []
    for key, vals in paired.items():
        if 32 in vals and 64 in vals:
            deltas.append(vals[64] - vals[32])

    n_delta = len(deltas)
    h2_supported = False
    ci_lo_delta = ci_hi_delta = mean_delta = std_delta = None
    if n_delta > 0:
        mean_delta = sum(deltas) / n_delta
        var_delta = sum((x - mean_delta) ** 2 for x in deltas) / (n_delta - 1) if n_delta > 1 else 0.0
        std_delta = math.sqrt(var_delta)
        se_delta = std_delta / math.sqrt(n_delta)
        ci_lo_delta = mean_delta - 1.96 * se_delta
        ci_hi_delta = mean_delta + 1.96 * se_delta
        h2_supported = (ci_lo_delta >= -0.05 and ci_hi_delta <= 0.05 and
                        ci_lo_delta <= 0 <= ci_hi_delta)
        print(f"H2 (32->64 saturation): n={n_delta}, mean_delta_c={mean_delta:.6f}, "
              f"std={std_delta:.6f}, 95% CI=[{ci_lo_delta:.6f}, {ci_hi_delta:.6f}]")
        print(f"  CI within [-0.05,+0.05]: {ci_lo_delta >= -0.05 and ci_hi_delta <= 0.05}")
        print(f"  CI includes 0: {ci_lo_delta <= 0 <= ci_hi_delta}")
        print(f"  -> {'SUPPORTED' if h2_supported else 'REFUTED'}")

    # -----------------------------------------------------------------------
    # Success rate
    # -----------------------------------------------------------------------
    total = len(all_results)
    succ = sum(1 for r in all_results if r["success"])
    print(f"\nOverall success: {succ}/{total} = {succ/total*100:.1f}%")

    # -----------------------------------------------------------------------
    # Save results
    # -----------------------------------------------------------------------
    output = {
        "task": "T-9618",
        "curves": CURVES,
        "n_instances": N_INSTANCES,
        "s_values": S_VALUES,
        "seed": SEED,
        "max_restarts": MAX_RESTARTS,
        "results": all_results,
        "failure_reasons": failure_reasons,
        "summaries": summaries,
        "h1": {
            "n": n8,
            "mean_c": s8.get("mean_c"), "std": s8.get("std"), "se": s8.get("se"),
            "ci_lo": s8.get("ci_lo"), "ci_hi": s8.get("ci_hi"),
            "h1_supported": h1_supported, "threshold": 1.08,
        },
        "h2": {
            "n": n_delta,
            "mean_delta_c": mean_delta,
            "std_delta": std_delta,
            "ci_lo": ci_lo_delta,
            "ci_hi": ci_hi_delta,
            "h2_supported": h2_supported,
        },
        "overall_success_rate": succ / total if total > 0 else 0,
    }

    with open("results.json", "w") as f:
        json.dump(output, f, indent=2)
    print(f"\nResults saved to results.json")

    h1_ok = h1_supported
    h2_ok = h2_supported if n_delta > 0 else False
    overall = "supports" if (h1_ok and h2_ok) else ("refutes" if (not h1_ok or not h2_ok) else "inconclusive")
    print(f"\nOverall outcome: {overall} (H1={h1_ok}, H2={h2_ok}, success_rate={succ/total*100:.1f}%)")

    # Compact JSON result line for reproduction check
    result_json = {
        "ok": True,
        "task": "T-9618",
        "overall": overall,
        "h1_supported": h1_ok,
        "h2_supported": h2_ok,
        "s8_mean_c": s8.get("mean_c"),
        "s8_ci_lo": s8.get("ci_lo"),
        "s8_ci_hi": s8.get("ci_hi"),
        "delta_c_mean": mean_delta,
        "delta_c_ci_lo": ci_lo_delta,
        "delta_c_ci_hi": ci_hi_delta,
        "success_rate": succ / total if total > 0 else 0,
    }
    print(f"ECDLP_RESULT_JSON: {json.dumps(result_json)}")
    return overall, output


if __name__ == "__main__":
    overall, output = main()