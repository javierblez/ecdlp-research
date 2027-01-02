#!/usr/bin/env python3
"""Deterministic pure-stdlib sparse-MITM vs BSGS benchmark for T-11072
(ECDLP.R1131.H3).

Two certified prime-order curves E/F_p (16-bit and 20-bit, j=0 pseudo-Mersenne):
  p = 65419,  b = 3, r = 64921,  G = (1, 2)
  p = 1048423, b = 6, r = 1046701, G = (1, 50816)
For each curve and low binary Hamming weight w in {2, 4, 6} over b-bit
scalars, with half-weights h = floor(w/2), gh = w - h:
  * sparse set of residues of all weight-w b-bit scalars (size S);
  * MITM baby table L = C(b,h), giant list R = C(b,gh);
  * exact group-operation counts for deterministic low-weight targets
    (success rate and recovery) and deterministic uniform random targets
    (empirical success rate, full scan on failure);
  * full-range BSGS on low-weight and uniform targets with exact operation
    counts, table size, recovery and Q=[n]P verification;
  * H1/H3 arithmetic verification
      (L*R >= S, (L+R)^2 >= 4S, c = ceil(r/S), c*(L+R)^2 >= 2r and >= r).

Last stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random
from itertools import combinations


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11):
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


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(n, P, p):
    R = None
    for bit in bin(n)[2:]:
        if R is not None:
            R = ec_add(R, R, p)
        if bit == "1":
            R = P if R is None else ec_add(R, P, p)
    return R


class Counter:
    def __init__(self, p):
        self.p = p
        self.n = 0

    def add(self, P, Q):
        self.n += 1
        return ec_add(P, Q, self.p)


def comb_scalar(combo):
    return sum(1 << i for i in combo)


def mitm_prepare(G, p, r, b, w, cnt):
    h = w // 2
    gh = w - h
    pw = [G]
    for _ in range(1, b):
        pw.append(cnt.add(pw[-1], pw[-1]))
    table = {}
    for combo in combinations(range(b), h):
        if h == 1:
            pt = pw[combo[0]]
        else:
            pt = pw[combo[0]]
            for i in combo[1:]:
                pt = cnt.add(pt, pw[i])
        table[pt] = comb_scalar(combo) % r
    giant = []
    for combo in combinations(range(b), gh):
        if gh == 1:
            pt = pw[combo[0]]
        else:
            pt = pw[combo[0]]
            for i in combo[1:]:
                pt = cnt.add(pt, pw[i])
        giant.append((pt, comb_scalar(combo) % r))
    return table, giant, h, gh


def mitm_query(Q, G, table, giant, p, r, cnt):
    probes = 0
    for cpt, cval in giant:
        Rpt = cnt.add(Q, ec_neg(cpt, p))
        probes += 1
        aval = table.get(Rpt)
        if aval is not None:
            n = (aval + cval) % r
            if ec_mul(n, G, p) == Q:
                return n, probes
    return None, probes


def bsgs_counted(G, Q, p, r):
    cnt = Counter(p)
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        if j + 1 < m:
            cur = cnt.add(cur, G)
    # m*G with counted double-and-add
    def mul_count(k, P):
        R = None
        for bit in bin(k)[2:]:
            if R is not None:
                R = cnt.add(R, R)
            if bit == "1":
                R = P if R is None else cnt.add(R, P)
        return R
    mG = mul_count(m, G)
    step = ec_neg(mG, p)
    gamma = Q
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            n = (i * m + j) % r
            if ec_mul(n, G, p) == Q:
                return n, cnt.n, m, i + 1, len(table)
        gamma = cnt.add(gamma, step)
    return None, cnt.n, m, m + 1, len(table)


CURVES = [
    {"k": 16, "c": 117, "p": 65419, "a": 0, "b": 3,
     "r": 64921, "G": (1, 2)},
    {"k": 20, "c": 153, "p": 1048423, "a": 0, "b": 6,
     "r": 1046701, "G": (1, 50816)},
]


def main():
    N_low = 5
    N_unif = 30
    N_bsgs = 3
    out = {
        "curves_checked": len(CURVES),
        "weights_tested": "2,4,6",
        "low_targets_per_curve_weight": N_low,
        "uniform_targets_per_curve_weight": N_unif,
        "bsgs_targets_per_type": N_bsgs,
        "all_curves_certified": True,
        "all_low_mitm_recovered": True,
        "all_bsgs_recovered": True,
        "all_mitm_table_sizes_match": True,
        "all_H1_inequalities": True,
        "all_H3_inequalities": True,
        "all_uniform_mitm_rates_below_half": True,
        "all_uniform_rates_reasonable": True,
    }
    for cur in CURVES:
        p, a, b, r, G = cur["p"], cur["a"], cur["b"], cur["r"], cur["G"]
        k, c_pm = cur["k"], cur["c"]
        # Curve / order certificates.
        assert p == (1 << k) - c_pm and is_prime(p) and p > 3
        assert (4 * a ** 3 + 27 * b * b) % p != 0
        assert is_prime(r) and r > 3
        assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
        assert ec_mul(r, G, p) is None
        assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r
        bbits = r.bit_length()
        out[f"p{p}_bits"] = bbits
        out[f"p{p}_r"] = r
        out[f"p{p}_b_param"] = b

        for w in (2, 4, 6):
            rng = random.Random(113103 + 1000 * p + w)
            sparse = sorted({comb_scalar(combo) % r
                             for combo in combinations(range(bbits), w)})
            S = len(sparse)
            h = w // 2
            gh = w - h
            L = math.comb(bbits, h)
            R = math.comb(bbits, gh)
            c_cover = (r + S - 1) // S
            # H1 / H3 arithmetic checks.
            h1_ok = (
                L * R >= S
                and (L + R) ** 2 >= 4 * S
                and 2 * L * R >= S
            )
            h3_ok = (
                c_cover * S >= r
                and c_cover * (L + R) ** 2 >= 2 * r
                and c_cover * (L + R) ** 2 >= r
            )
            if not h1_ok:
                out["all_H1_inequalities"] = False
            if not h3_ok:
                out["all_H3_inequalities"] = False

            # MITM preparation (counted exact group operations).
            cnt_prep = Counter(p)
            table, giant, _, _ = mitm_prepare(
                G, p, r, bbits, w, cnt_prep)
            prep_ops = cnt_prep.n
            if len(table) != L:
                # L mathematical combinations; collisions modulo r would
                # reduce actual distinct table points.
                out["all_mitm_table_sizes_match"] = False

            # Deterministic low-weight targets.
            low_indices = [rng.randrange(len(sparse)) for _ in range(N_low)]
            low_targets = [sparse[i % len(sparse)] for i in low_indices]
            low_targets = [n if n != 0 else 1 for n in low_targets]
            mitm_low_ops = []
            mitm_low_probes = []
            low_success = 0
            bsgs_low_ops = []
            for ti, n in enumerate(low_targets):
                Q = ec_mul(n, G, p)
                assert Q is not None
                cnt = Counter(p)
                rec, probes = mitm_query(Q, G, table, giant, p, r, cnt)
                mitm_low_probes.append(probes)
                mitm_low_ops.append(prep_ops + cnt.n)
                if rec is not None and rec == n % r and ec_mul(rec, G, p) == Q:
                    low_success += 1
                else:
                    out["all_low_mitm_recovered"] = False
                if ti < N_bsgs:
                    recb, opsb, mb, gb, tb = bsgs_counted(G, Q, p, r)
                    bsgs_low_ops.append(opsb)
                    if recb != n % r or ec_mul(recb, G, p) != Q:
                        out["all_bsgs_recovered"] = False

            # Deterministic uniform targets.
            unif_targets = [rng.randrange(1, r) for _ in range(N_unif)]
            mitm_unif_probes = []
            mitm_unif_ops = []
            unif_success = 0
            bsgs_unif_ops = []
            for ti, n in enumerate(unif_targets):
                Q = ec_mul(n, G, p)
                cnt = Counter(p)
                rec, probes = mitm_query(Q, G, table, giant, p, r, cnt)
                mitm_unif_probes.append(probes)
                mitm_unif_ops.append(prep_ops + cnt.n)
                if rec is not None and rec == n % r and ec_mul(rec, G, p) == Q:
                    unif_success += 1
                elif rec is not None:
                    out["all_uniform_rates_reasonable"] = False
                if ti < N_bsgs:
                    recb, opsb, mb, gb, tb = bsgs_counted(G, Q, p, r)
                    bsgs_unif_ops.append(opsb)
                    if recb != n % r or ec_mul(recb, G, p) != Q:
                        out["all_bsgs_recovered"] = False
                        out["all_uniform_rates_reasonable"] = False
            unif_rate = unif_success / N_unif
            if not (unif_rate < 0.5):
                out["all_uniform_mitm_rates_below_half"] = False
            # Empirical uniform success should not grossly exceed sparse
            # coverage fraction; allow finite-sample slack.
            if unif_rate > 4.0 * S / r + 0.08:
                out["all_uniform_rates_reasonable"] = False

            pref = f"p{p}_w{w}"
            out[f"{pref}_S"] = S
            out[f"{pref}_S_over_r"] = round(S / r, 8)
            out[f"{pref}_L"] = L
            out[f"{pref}_R"] = R
            out[f"{pref}_c_cover"] = c_cover
            out[f"{pref}_prep_ops"] = prep_ops
            out[f"{pref}_mitm_low_successes"] = low_success
            out[f"{pref}_mitm_low_mean_probes"] = round(
                sum(mitm_low_probes) / len(mitm_low_probes), 3)
            out[f"{pref}_mitm_low_mean_ops"] = round(
                sum(mitm_low_ops) / len(mitm_low_ops), 3)
            out[f"{pref}_bsgs_low_mean_ops"] = round(
                sum(bsgs_low_ops) / len(bsgs_low_ops), 3)
            out[f"{pref}_mitm_unif_successes"] = unif_success
            out[f"{pref}_mitm_unif_rate"] = round(unif_rate, 6)
            out[f"{pref}_mitm_unif_mean_ops"] = round(
                sum(mitm_unif_ops) / len(mitm_unif_ops), 3)
            out[f"{pref}_bsgs_unif_mean_ops"] = round(
                sum(bsgs_unif_ops) / len(bsgs_unif_ops), 3)
            out[f"{pref}_H1_ok"] = h1_ok
            out[f"{pref}_H3_ok"] = h3_ok

    out["ok"] = (
        out["all_curves_certified"]
        and out["all_low_mitm_recovered"]
        and out["all_bsgs_recovered"]
        and out["all_mitm_table_sizes_match"]
        and out["all_H1_inequalities"]
        and out["all_H3_inequalities"]
        and out["all_uniform_mitm_rates_below_half"]
        and out["all_uniform_rates_reasonable"]
    )
    print("Sparse low-weight MITM vs BSGS (16/20-bit prime-order curves)")
    print(" p        w      S     L      R    c   lowMITMops  lowBSGSops  "
          "unifMITMrate  S/r")
    for cur in CURVES:
        p = cur["p"]
        for w in (2, 4, 6):
            pref = f"p{p}_w{w}"
            print(f"{p:>7} {w:>4} {out[pref+'_S']:>6} "
                  f"{out[pref+'_L']:>5} {out[pref+'_R']:>6} "
                  f"{out[pref+'_c_cover']:>4} "
                  f"{out[pref+'_mitm_low_mean_ops']:>10} "
                  f"{out[pref+'_bsgs_low_mean_ops']:>11} "
                  f"{out[pref+'_mitm_unif_rate']:>12} "
                  f"{out[pref+'_S_over_r']:>8.5f}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
