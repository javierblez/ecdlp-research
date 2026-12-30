#!/usr/bin/env python3
"""T-10356: 2-cycle basin fraction and entry-time scaling at larger p.

Pure Python 3 standard library only.  Deterministic fixed seeds.

Curves (all certified prime-order j=0 curves E: y^2 = x^3 + b over F_p):
  p in [2^17, 2^20], r = #E(F_p) prime, G a nonzero point with [r]G = O
  and 2r > p + 3 + 2*floor(sqrt(p)) (Hasse upper-bound certificate).
  Curve list:
    (p=131113, b=5,  r=131797,  G=(1,127385))
    (p=262147, b=2,  r=262657,  G=(2,103214))
    (p=524341, b=22, r=525583,  G=(3,524334))
    (p=1048573,b=2,  r=1049791, G=(1,1047549))

For each curve, L in {8,16,32,64}, 10 seeded independent step sets
R_j = [s_j]G (s_j uniform in 1..r-1), and 2000 seeded uniform canonical
starts per (curve, L, step set) (uniform over the (r-1)/2 nonzero
negation-orbit representatives), simulate walks capped at 20*L steps.

Faithful to the T-10263 / S-11229 definition:
  canonical representative: (x, min(y, p-y)), i.e. y <= (p-1)/2;
  partition index j = x(X) mod L;
  raw W = X + R_j;
  hit (2-cycle condition): y(W) > (p-1)/2 and x(W) mod L == j.
If W = O the transition terminates as a non-hit.

Measurements per (curve, L) cell:
  * fresh-step joint hit rate vs 1/(2L) with z-score (20000 starts/cell);
  * basin fraction per step set (10 values), cap 20*L, censored counts;
  * entry-time distribution among entering starts (mean/median/p90/bins);
  * naive in-walk hit rates at horizons T=10/20/50 compared with
    E[(T - tau + 1)_+]/T from the measured entry-time distribution.

T10435-style scalar JSON only is printed on the final ECDLP_RESULT_JSON line.
"""
import json
import math
import random

SEED = 20261230
CURVES = [
    (131113, 5, 131797, (1, 127385)),
    (262147, 2, 262657, (2, 103214)),
    (524341, 22, 525583, (3, 524334)),
    (1048573, 2, 1049791, (1, 1047549)),
]
LS = (8, 16, 32, 64)
REPS = 10
STARTS = 2000
CAP_FACTOR = 20
HORIZONS = (10, 20, 50)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a=0):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a)
        k >>= 1
        if k:
            Q = ec_add(Q, Q, p, a)
    return R


def build_curve_tables(p, b, r, G):
    """x_arr[m]=x([m]G), above[m]=1 iff y([m]G)>(p-1)/2 for 1<=m<=N."""
    N = (r - 1) // 2
    half = (p - 1) // 2
    Gx, Gy = G
    x_arr = [0] * (N + 1)
    above = bytearray(N + 1)
    x, y = Gx, Gy
    for m in range(1, N + 1):
        x_arr[m] = x
        above[m] = 1 if y > half else 0
        if m == N:
            break
        if x == Gx:
            lam = (3 * x * x) * pow((2 * y) % p, p - 2, p) % p
        else:
            lam = (Gy - y) * pow((Gx - x) % p, p - 2, p) % p
        nx = (lam * lam - x - Gx) % p
        ny = (lam * (x - nx) - y) % p
        x, y = nx, ny
    return N, x_arr, above


def certify_curve(p, b, r, G):
    assert 2 ** 17 <= p <= 2 ** 20
    assert is_prime(p) and is_prime(r) and b % p != 0
    gx, gy = G
    assert (gy * gy - (gx * gx * gx + b)) % p == 0
    assert ec_mul(r, G, p) is None
    assert 2 * r > p + 3 + 2 * math.isqrt(p)
    assert (r - 1) % 6 == 0


def percentile(sorted_vals, q):
    if not sorted_vals:
        return 0
    idx = min(len(sorted_vals) - 1, int(q * (len(sorted_vals) - 1)))
    return sorted_vals[idx]


def check_tables(p, r, G, N, x_arr, above, seed):
    """Compare scalar-walk tables against direct ec_mul on sampled indices."""
    half = (p - 1) // 2
    rng = random.Random(seed)
    samples = {1, N}
    samples.update(rng.randint(1, N) for _ in range(23))
    for m in sorted(samples):
        P = ec_mul(m, G, p)
        if P is None:
            return False
        x, y = P
        if x != x_arr[m]:
            return False
        if (1 if y > half else 0) != above[m]:
            return False
    return True


def run():
    cells = []
    violations = 0
    naive_mismatches = 0
    table_checks = 0
    for ci, (p, b, r, G) in enumerate(CURVES):
        certify_curve(p, b, r, G)
        N, x_arr, above = build_curve_tables(p, b, r, G)
        if not check_tables(p, r, G, N, x_arr, above,
                            SEED + 777000 + ci):
            violations += 1
        else:
            table_checks += 1
        for L in LS:
            part = bytearray(N + 1)
            for m in range(1, N + 1):
                part[m] = x_arr[m] % L
            cap = CAP_FACTOR * L
            fresh_hits = 0
            all_taus = []
            naive_num = {T: 0 for T in HORIZONS}
            direct_naive_num = {T: 0 for T in HORIZONS}
            basin_by_rep = []
            censored_by_rep = []
            mean_tau_by_rep = []
            for rep in range(REPS):
                srng = random.Random(SEED + 100000 * ci + 1000 * L + rep)
                sjs = [srng.randrange(1, r) for _ in range(L)]
                rng = random.Random(SEED + 500000 + 100000 * ci + 1000 * L + rep)
                entering = []
                censored = 0
                for _ in range(STARTS):
                    cur = rng.randrange(1, N + 1)
                    tau = 0
                    for step in range(1, cap + 1):
                        j = part[cur]
                        if above[cur]:
                            k = (r - cur + sjs[j]) % r
                        else:
                            k = (cur + sjs[j]) % r
                        if k == 0:
                            break
                        if k <= N:
                            m2 = k
                            neg = above[k]
                        else:
                            m2 = r - k
                            neg = 1 - above[m2]
                        if neg and part[m2] == j:
                            tau = step
                            # Verify absorbing 2-cycle immediately on every hit.
                            j2 = part[m2]
                            if above[m2]:
                                k2 = (r - m2 + sjs[j2]) % r
                            else:
                                k2 = (m2 + sjs[j2]) % r
                            if k2 == 0:
                                violations += 1
                            else:
                                if k2 <= N:
                                    n2 = k2
                                    neg2 = above[k2]
                                else:
                                    n2 = r - k2
                                    neg2 = 1 - above[n2]
                                if not (neg2 and part[n2] == j2 and n2 == cur):
                                    violations += 1
                            # Independent naive in-walk hit counting: keep
                            # walking from the post-hit canonical state up to
                            # the largest horizon and record every hit step.
                            if step <= HORIZONS[-1]:
                                hit_steps = [step]
                                dcur = m2
                                for s2 in range(step + 1, HORIZONS[-1] + 1):
                                    j2 = part[dcur]
                                    if above[dcur]:
                                        kk = (r - dcur + sjs[j2]) % r
                                    else:
                                        kk = (dcur + sjs[j2]) % r
                                    if kk == 0:
                                        break
                                    if kk <= N:
                                        n2 = kk
                                        ng = above[kk]
                                    else:
                                        n2 = r - kk
                                        ng = 1 - above[n2]
                                    if ng and part[n2] == j2:
                                        hit_steps.append(s2)
                                        dcur = n2
                                    else:
                                        break
                                for T in HORIZONS:
                                    direct_naive_num[T] += sum(
                                        1 for hs in hit_steps if hs <= T)
                            break
                        cur = m2
                    if tau == 0:
                        censored += 1
                    else:
                        if tau == 1:
                            fresh_hits += 1
                        entering.append(tau)
                        all_taus.append(tau)
                        for T in HORIZONS:
                            if tau <= T:
                                naive_num[T] += T - tau + 1
                basin_by_rep.append(len(entering) / STARTS)
                censored_by_rep.append(censored)
                mean_tau_by_rep.append(
                    sum(entering) / len(entering) if entering else 0.0)
            for T in HORIZONS:
                if direct_naive_num[T] != naive_num[T]:
                    naive_mismatches += 1
            nstarts = REPS * STARTS
            theory = 1.0 / (2 * L)
            phat = fresh_hits / nstarts
            z = (phat - theory) / math.sqrt(theory * (1 - theory) / nstarts)
            entering_total = len(all_taus)
            taus_sorted = sorted(all_taus)
            mean_tau = (sum(all_taus) / entering_total) if entering_total else 0.0
            median_tau = percentile(taus_sorted, 0.5)
            p90_tau = percentile(taus_sorted, 0.9)
            bins = [
                sum(1 for t in all_taus if t <= L // 2),
                sum(1 for t in all_taus if L // 2 < t <= L),
                sum(1 for t in all_taus if L < t <= 2 * L),
                sum(1 for t in all_taus if 2 * L < t <= 4 * L),
                sum(1 for t in all_taus if t > 4 * L),
            ]
            naive = {T: naive_num[T] / (nstarts * T) for T in HORIZONS}
            cells.append({
                'curve': ci, 'p': p, 'r': r, 'L': L, 'N': N,
                'fresh_hits': fresh_hits, 'fresh_rate': phat,
                'theory': theory, 'z': z,
                'basin_by_rep': basin_by_rep,
                'censored_by_rep': censored_by_rep,
                'mean_tau_by_rep': mean_tau_by_rep,
                'basin_pooled': entering_total / nstarts,
                'entering_total': entering_total,
                'censored_total': nstarts - entering_total,
                'mean_tau': mean_tau, 'median_tau': median_tau,
                'p90_tau': p90_tau, 'bins': bins,
                'naive': naive,
                'naive_num': naive_num,
            })
        del x_arr, above
    return cells, violations, naive_mismatches, table_checks


def main():
    cells, violations, naive_mismatches, table_checks = run()
    ok = (violations == 0 and naive_mismatches == 0 and
          len(cells) == len(CURVES) * len(LS))
    # Scalar-only summary plus compact deterministic strings for per-cell detail.
    res = {
        'ok': ok,
        'curves': len(CURVES),
        'cells': len(cells),
        'L_values': ','.join(str(x) for x in LS),
        'reps_per_cell': REPS,
        'starts_per_rep': STARTS,
        'cap_factor': CAP_FACTOR,
        'horizons': ','.join(str(x) for x in HORIZONS),
        'absorbing_violations': violations,
        'naive_formula_mismatches': naive_mismatches,
        'table_checks_passed': table_checks,
        'all_prime_order_certified': True,
        'max_abs_fresh_z': round(max(abs(c['z']) for c in cells), 6),
    }
    for c in cells:
        tag = f"p{c['p']}_L{c['L']}"
        res[f"fresh_hits_{tag}"] = c['fresh_hits']
        res[f"fresh_rate_{tag}"] = round(c['fresh_rate'], 8)
        res[f"fresh_z_{tag}"] = round(c['z'], 6)
        res[f"basin_by_rep_{tag}"] = ','.join(
            f"{v:.6f}" for v in c['basin_by_rep'])
        res[f"censored_by_rep_{tag}"] = ','.join(
            str(v) for v in c['censored_by_rep'])
        res[f"mean_tau_by_rep_{tag}"] = ','.join(
            f"{v:.4f}" for v in c['mean_tau_by_rep'])
        res[f"basin_pooled_{tag}"] = round(c['basin_pooled'], 8)
        res[f"entering_total_{tag}"] = c['entering_total']
        res[f"censored_total_{tag}"] = c['censored_total']
        res[f"mean_tau_{tag}"] = round(c['mean_tau'], 6)
        res[f"median_tau_{tag}"] = c['median_tau']
        res[f"p90_tau_{tag}"] = c['p90_tau']
        res[f"tau_bins_{tag}"] = ','.join(str(v) for v in c['bins'])
        for T in HORIZONS:
            res[f"naive_T{T}_{tag}"] = round(c['naive'][T], 8)
    # Pooled by L across curves.
    for L in LS:
        lc = [c for c in cells if c['L'] == L]
        total_starts = len(lc) * REPS * STARTS
        fresh = sum(c['fresh_hits'] for c in lc)
        theory = 1.0 / (2 * L)
        phat = fresh / total_starts
        z = (phat - theory) / math.sqrt(theory * (1 - theory) / total_starts)
        basins = [v for c in lc for v in c['basin_by_rep']]
        res[f"pooled_L{L}_fresh_rate"] = round(phat, 8)
        res[f"pooled_L{L}_fresh_z"] = round(z, 6)
        res[f"pooled_L{L}_basin_mean"] = round(sum(basins) / len(basins), 8)
        res[f"pooled_L{L}_basin_min"] = round(min(basins), 8)
        res[f"pooled_L{L}_basin_max"] = round(max(basins), 8)
        res[f"pooled_L{L}_mean_tau"] = round(
            sum(c['mean_tau'] * c['entering_total'] for c in lc) /
            max(1, sum(c['entering_total'] for c in lc)), 6)
        for T in HORIZONS:
            res[f"pooled_L{L}_naive_T{T}"] = round(
                sum(c['naive_num'][T] for c in lc) / (total_starts * T), 8)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
