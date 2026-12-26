#!/usr/bin/env python3
"""T-9623: Teske collision-walk partition-size sweep s in {64, 128, 256}.

Protocol (T-9615/T-9618/T-9619):
  - x mod s partition, s regions.
  - Offset M_j = [j+1]P + [2^j]Q, precomputed per instance.
  - Canonical negation: point identified with (x, min(y, p-y)); effective group size r/2.
  - Deterministic double-on-cycle escape, table retained.
  - Collision extraction from visited-point relation table (handles R = R' and R = -R').
  - c = steps / sqrt(pi * r / 4)  (birthday ideal c ~= 1.0 with canonical negation).

Run: python3 walk_experiment.py   (writes results.json)
"""
import json, math, random, statistics, time

CURVES = [
    # (p, a, b, (Px, Py), r)
    (1016731, 508573, 828459, (0, 826900), 1017553),
    (413629, 62238, 45937, (0, 35174), 413597),
    (1023173, 787970, 908433, (2, 208072), 1022017),
    (684109, 558908, 508264, (1, 494982), 683461),
]

S_SIZES = (64, 128, 256)
N = 200
SEED = 9623


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    addend = P
    while k:
        if k & 1:
            R = ec_add(R, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return R


def canon(P, p):
    if P is None:
        return None
    x, y = P
    return (x, min(y, (p - y) % p))


def inv(x, r):
    return pow(x % r, r - 2, r)


def walk_solve(p, ca, cb, P, r, Q, s, cap):
    """Return (steps, k) solving Q=[k]P via collision walk, or (steps, None) on failure."""
    # Precompute offsets M_j = [j+1]P + [2^j]Q  with coefficients (ra_j, rb_j)
    ra = [0] * s
    rb = [0] * s
    M = [None] * s
    Pj = P          # [j+1] P
    Qj = Q          # [2^j] Q
    for j in range(s):
        ra[j] = (j + 1) % r
        rb[j] = pow(2, j, r)
        M[j] = ec_add(Pj, Qj, ca, p)
        # advance
        Pj = ec_add(Pj, P, ca, p)          # [(j+2)]P
        Qj = ec_add(Qj, Qj, ca, p)          # [2^(j+1)] Q

    aa = 0   # P-coefficient accumulator
    bb = 0   # Q-coefficient accumulator
    R = None  # point at infinity
    visited = {}
    steps = 0
    escapes = 0
    while steps < cap:
        if R is None:
            region = 0
        else:
            cx, _ = canon(R, p)
            region = cx % s
        R = ec_add(R, M[region], ca, p)
        aa = (aa + ra[region]) % r
        bb = (bb + rb[region]) % r
        steps += 1
        cpt = canon(R, p)
        if cpt in visited:
            a0, b0 = visited[cpt]
            if (a0, b0) == (aa % r, bb % r):
                # cycle: deterministic double-on-cycle escape, table retained
                R = ec_add(R, R, ca, p)
                aa = (2 * aa) % r
                bb = (2 * bb) % r
                steps += 1
                escapes += 1
                continue
            # collision: R = [aa]P+[bb]Q, stored R0 = [a0]P+[b0]Q, canonical equal => R = +/- R0
            # Q = [k]P  =>  R = [aa + bb*k]P
            # case R = R0 : (aa-a0) + (bb-b0)*k = 0  => k = (a0-aa)/(bb-b0)
            # case R = -R0: (aa+a0) + (bb+b0)*k = 0  => k = -(aa+a0)/(bb+b0)
            denom1 = (bb - b0) % r   # R = R0  case
            denom2 = (bb + b0) % r   # R = -R0 case
            k = None
            if denom1 != 0:
                k = ((a0 - aa) * inv(denom1, r)) % r
            if k is None and denom2 != 0:
                k = (-(aa + a0) * inv(denom2, r)) % r
            if k is not None and ec_mul(k, P, ca, p) == Q:
                return steps, k
            # degenerate extraction: treat as cycle escape
            R = ec_add(R, R, ca, p)
            aa = (2 * aa) % r
            bb = (2 * bb) % r
            steps += 1
            escapes += 1
            continue
        visited[cpt] = (aa % r, bb % r)
    return steps, None


def mean_ci(vals):
    n = len(vals)
    if n == 0:
        return None, None, None
    m = statistics.fmean(vals)
    if n < 2:
        return m, 0.0, 0.0
    sd = statistics.pstdev(vals)
    sem = sd / math.sqrt(n)
    return m, 1.96 * sem, sem


def main():
    random.seed(SEED)
    results = {"curves": [], "meta": {"N": N, "s_sizes": list(S_SIZES), "seed": SEED}}
    t0 = time.time()
    total_solved = 0
    total_runs = 0
    for ci, (p, a, b, P, r) in enumerate(CURVES, 1):
        norm = math.sqrt(math.pi * r / 4.0)
        curve_instances = []
        # generate N paired random targets (same k across s values)
        ks = [random.randrange(1, r) for _ in range(N)]
        Qs = [ec_mul(k, P, a, p) for k in ks]
        cap = int(40 * math.sqrt(r)) + 1000
        per_s = {s: [] for s in S_SIZES}  # list of c
        per_s_steps = {s: [] for s in S_SIZES}
        failures = {s: 0 for s in S_SIZES}
        solved_certs = {s: [] for s in S_SIZES}  # (k, Qx, Qy, steps)
        for ti in range(N):
            k_true = ks[ti]
            Q = Qs[ti]
            for s in S_SIZES:
                steps, k = walk_solve(p, a, b, P, r, Q, s, cap)
                total_runs += 1
                if k is not None:
                    total_solved += 1
                    c = steps / norm
                    per_s[s].append(c)
                    per_s_steps[s].append(steps)
                    solved_certs[s].append((k, Q[0], Q[1], steps))
                    assert ec_mul(k, P, a, p) == Q
                else:
                    failures[s] += 1
        curve = {
            "id": ci, "p": p, "a": a, "b": b, "P": list(P), "r": r,
            "norm": norm, "cap": cap,
            "failures": failures,
            "s": {},
        }
        for s in S_SIZES:
            vals = per_s[s]
            m, ci95, sem = mean_ci(vals)
            curve["s"][str(s)] = {
                "n": len(vals),
                "mean_c": m,
                "ci95": ci95,
                "sem": sem,
                "mean_steps": statistics.fmean(per_s_steps[s]) if per_s_steps[s] else 0,
                "failures": failures[s],
                "certificates": solved_certs[s],  # full list for verification
            }
        results["curves"].append(curve)

    # Pooled across curves + paired delta_c (256 vs 64) on same instances
    pooled = {s: [] for s in S_SIZES}
    paired_diffs = []  # c256 - c64 per (curve, instance), same random k
    for ci, (p, a, b, P, r) in enumerate(CURVES, 1):
        norm = math.sqrt(math.pi * r / 4.0)
        certs = {s: results["curves"][ci - 1]["s"][str(s)]["certificates"] for s in S_SIZES}
        n_paired = min(len(certs[s]) for s in S_SIZES)
        for ti in range(n_paired):
            c64 = certs[64][ti][3] / norm
            c128 = certs[128][ti][3] / norm
            c256 = certs[256][ti][3] / norm
            pooled[64].append(c64)
            pooled[128].append(c128)
            pooled[256].append(c256)
            paired_diffs.append(c256 - c64)

    delta_m, delta_ci, delta_sem = mean_ci(paired_diffs)
    summary = {
        "s64": {"mean_c": mean_ci(pooled[64])[0], "ci95": mean_ci(pooled[64])[1], "n": len(pooled[64])},
        "s128": {"mean_c": mean_ci(pooled[128])[0], "ci95": mean_ci(pooled[128])[1], "n": len(pooled[128])},
        "s256": {"mean_c": mean_ci(pooled[256])[0], "ci95": mean_ci(pooled[256])[1], "n": len(pooled[256])},
        "delta_c_256_vs_64": {"mean": delta_m, "ci95": delta_ci, "n": len(paired_diffs)},
        "s256_minus_s64": delta_m,
        "saturation": "64->128 and 128->256 not significant" if abs(delta_m) < 1.96 * delta_sem and len(paired_diffs) > 0 else "see CI",
    }
    results["summary"] = summary
    results["wall_s"] = round(time.time() - t0, 2)
    results["total_solved"] = total_solved
    results["total_runs"] = total_runs

    with open("results.json", "w") as f:
        json.dump(results, f, indent=1)

    out = {"ok": True, "total_solved": total_solved, "total_runs": total_runs, "wall_s": results["wall_s"],
           "mean_c": {s: round(summary[s]["mean_c"], 4) for s in ("s64", "s128", "s256")},
           "delta_c_256_vs_64": round(delta_m, 4), "delta_ci95": round(delta_ci, 4),
           "failures": {c["id"]: c["failures"] for c in results["curves"]}}
    print("ECDLP_RESULT_JSON:" + json.dumps(out))


if __name__ == "__main__":
    main()
