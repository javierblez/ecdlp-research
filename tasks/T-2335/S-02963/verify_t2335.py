#!/usr/bin/env python3
"""
Independent stdlib verifier for T-2335 (R59): Exact small-r adaptive vs non-adaptive
GGM preprocessing optima. Recomputes all DP optima, exhaustive small-r checks,
NA-Affine certificates, Lean T-2334 bound compliance, and R16 comparisons in < 120 s.
"""
import hashlib
import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "t2335_optima.json"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def is_primitive_root(g: int, r: int) -> bool:
    if not (1 < g < r):
        return False
    phi = r - 1
    d = 2
    tmp = phi
    while d * d <= tmp:
        if tmp % d == 0:
            if pow(g, phi // d, r) == 1:
                return False
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1 and pow(g, phi // tmp, r) == 1:
        return False
    return True


def s_tab_bits(r: int, K: int) -> int:
    return 0 if K == 0 else math.ceil(math.log2(math.perm(r - 1, K)))


def s_hellman_bits(r: int, K: int) -> int:
    return 0 if K == 0 else math.ceil(K * math.log2(r))


def s_pair_bits(r: int, K: int) -> int:
    if K == 0:
        return 0
    states = sum(math.comb(r - 1, j) * math.perm(r - 1, j) for j in range(0, min(K, r - 1) + 1))
    return math.ceil(math.log2(states))


def lean_log_root(S: int, T: int) -> float:
    rhs = 2.0 * math.log(2.0) * S * (T + 1)
    if rhs == 0.0:
        return 1.0
    lo, hi = 1.0, max(10.0, rhs * 2.0 + 10.0)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid * math.log(mid) - mid < rhs:
            lo = mid
        else:
            hi = mid
    return hi


def add_fb(p: Fraction, r: int) -> Fraction:
    return p + (1 - p) / r


def _eval_walk_prob_int(r: int, L: int, T_walk: int, prob: list, exp_n: list, scale: int) -> Fraction:
    """Exact rational evaluation from integer-scaled prob/exp_n (scale = common denominator)."""
    r_pow = [1] * (T_walk + 2)
    for i in range(1, T_walk + 2):
        r_pow[i] = r_pow[i - 1] * r
    den = scale * r_pow[T_walk + 1]
    num = 0
    for m in range(r + 1):
        pm = prob[m]
        if pm == 0:
            continue
        pref = [0] * (L + 2)
        for d in range(L + 1):
            pref[d + 1] = pref[d] + exp_n[m][d]

        def sum_le(b: int) -> int:
            return 0 if b < 0 else pref[min(L, b) + 1]

        # s = 0: sum_le(T_walk) / (scale * r) -> multiply by r^T_walk
        num += sum_le(T_walk) * r_pow[T_walk]
        if m < r:
            # surv_num / r^s = (r-m)(r-m-1)...(r-m-s+1) / r^s
            surv = r - m
            for s in range(1, T_walk + 1):
                # term has denominator scale * r^(s+1) -> multiply by r^(T_walk - s)
                rem_p = r_pow[T_walk - s]
                num += surv * (sum_le(T_walk - s) + pm * s) * rem_p
                if m + s >= r:
                    break
                surv *= (r - m - s)
    return Fraction(num, den)


def ad_chain_all_K(r: int, K_max: int, L: int, T: int) -> list:
    """Exact integer-scaled DP returning exact [Fraction(K=0), ..., Fraction(K=K_max)] in one sweep."""
    r_pow = [1] * (L + 2)
    for i in range(1, L + 2):
        r_pow[i] = r_pow[i - 1] * r
    step_scale = r_pow[L]
    prob = [0] * (r + 1)
    exp_n = [[0] * (L + 1) for _ in range(r + 1)]
    prob[1] = 1
    exp_n[1][0] = 1
    scale = 1
    out = [_eval_walk_prob_int(r, L, T, prob, exp_n, scale)]
    for _ in range(K_max):
        nprob = [0] * (r + 1)
        nexp = [[0] * (L + 1) for _ in range(r + 1)]
        for m in range(r + 1):
            pm = prob[m]
            if pm == 0:
                continue
            if m == r:
                nprob[r] += pm * step_scale
                for d in range(L + 1):
                    nexp[r][d] += exp_n[r][d] * step_scale
                continue
            surv = 1
            for t in range(1, L + 1):
                if surv == 0:
                    break
                # p_stop = surv * (m + t) / r^t -> scaled by r^L is surv * (m + t) * r^(L - t)
                w = surv * (m + t) * r_pow[L - t]
                nm = m + t
                nprob[nm] += pm * w
                em = exp_n[m]
                nenm = nexp[nm]
                for d in range(L + 1):
                    nenm[d] += em[d] * w
                pmw = pm * w
                for d in range(t):
                    nenm[d] += pmw
                surv *= (r - m - t)
            if surv > 0:
                nm = m + L + 1
                nprob[nm] += pm * surv
                em = exp_n[m]
                nenm = nexp[nm]
                pms = pm * surv
                for d in range(L + 1):
                    nenm[d] += em[d] * surv + pms
        scale *= step_scale
        prob, exp_n = nprob, nexp
        assert sum(prob) == scale
        out.append(_eval_walk_prob_int(r, L, T, prob, exp_n, scale))
    return out


def ad_hellman_all_K(r: int, K_max: int, L: int, T: int) -> list:
    """Exact integer-scaled DP for compact Hellman returning exact [Fraction(K=0), ..., Fraction(K=K_max)]."""
    T1 = T - L
    if T1 < 0:
        return [Fraction(0)] * (K_max + 1)
    r_pow = [1] * (L + 2)
    for i in range(1, L + 2):
        r_pow[i] = r_pow[i - 1] * r
    step_scale = r_pow[L + 1]
    prob = [0] * (r + 1)
    exp_n = [[0] * (L + 1) for _ in range(r + 1)]
    prob[1] = 1
    exp_n[1][0] = 1
    scale = 1
    out = [_eval_walk_prob_int(r, L, T1, prob, exp_n, scale)]
    for _ in range(K_max):
        nprob = [0] * (r + 1)
        nexp = [[0] * (L + 1) for _ in range(r + 1)]
        for m in range(r + 1):
            pm = prob[m]
            if pm == 0:
                continue
            if m == r:
                nprob[r] += pm * step_scale
                for d in range(L + 1):
                    nexp[r][d] += exp_n[r][d] * step_scale
                continue
            # s_j in U: weight m * r^L
            wm = m * r_pow[L]
            nprob[m] += pm * wm
            em = exp_n[m]
            nem = nexp[m]
            for d in range(L + 1):
                nem[d] += em[d] * wm
            # s_j outside U: factor (r - m)
            rm = r - m
            surv = rm
            for t in range(1, L + 1):
                if surv == 0:
                    break
                w = surv * (m + t) * r_pow[L - t]
                nm = m + t
                nprob[nm] += pm * w
                nenm = nexp[nm]
                for d in range(L + 1):
                    nenm[d] += em[d] * w
                pmw = pm * w
                for d in range(t):
                    nenm[d] += pmw
                surv *= (r - m - t)
            if surv > 0:
                nm = m + L + 1
                nprob[nm] += pm * surv
                nenm = nexp[nm]
                pms = pm * surv
                for d in range(L + 1):
                    nenm[d] += em[d] * surv + pms
        scale *= step_scale
        prob, exp_n = nprob, nexp
        assert sum(prob) == scale
        out.append(_eval_walk_prob_int(r, L, T1, prob, exp_n, scale))
    return out


class DPCache:
    def __init__(self):
        self.chain = {}
        self.hell = {}

    def _ensure_chain(self, r: int, T: int, K_need: int):
        key = (r, T)
        if key in self.chain and len(self.chain[key]) > K_need:
            return
        kmax = max(K_need, 6)
        by_L = [ad_chain_all_K(r, kmax, L, T) for L in range(0, T + 1)]
        res = []
        for K in range(kmax + 1):
            if K == 0:
                p = by_L[0][0]
                res.append((p, add_fb(p, r), 0))
            else:
                best = (Fraction(-1), 0)
                for L in range(0, T + 1):
                    if by_L[L][K] > best[0]:
                        best = (by_L[L][K], L)
                res.append((best[0], add_fb(best[0], r), best[1]))
        self.chain[key] = res

    def _ensure_hell(self, r: int, T: int, K_need: int):
        key = (r, T)
        if key in self.hell and len(self.hell[key]) > K_need:
            return
        kmax = max(K_need, 8)
        by_L = [ad_hellman_all_K(r, kmax, L, T) for L in range(0, T + 1)]
        res = []
        for K in range(kmax + 1):
            if K == 0:
                p = by_L[0][0]
                res.append((p, add_fb(p, r), 0))
            else:
                best = (Fraction(-1), 0)
                for L in range(0, T + 1):
                    if by_L[L][K] > best[0]:
                        best = (by_L[L][K], L)
                res.append((best[0], add_fb(best[0], r), best[1]))
        self.hell[key] = res

    def opt_chain(self, r: int, K: int, T: int):
        self._ensure_chain(r, T, K)
        return self.chain[(r, T)][K]

    def opt_hell(self, r: int, K: int, T: int):
        self._ensure_hell(r, T, K)
        return self.hell[(r, T)][K]


def eval_na_cert(r: int, D: list, extra_forms: list) -> int:
    assert len(D) == len(set(D)) and all(0 <= d < r and d != 1 for d in D)
    forms = [(1, 0), (0, 1)] + [(a % r, b % r) for a, b in extra_forms]
    Dset = set(D)
    cov = set()
    nf = len(forms)
    for i in range(nf):
        ai, bi = forms[i]
        for j in range(i + 1, nf):
            aj, bj = forms[j]
            if (ai, bi) == (aj, bj):
                continue
            db = (bi - bj) % r
            if db != 0:
                cov.add(((aj - ai) * pow(db, r - 2, r)) % r)
    for a, b in forms:
        if b == 0:
            continue
        invb = pow(b, r - 2, r)
        for d in Dset:
            cov.add(((d - a) * invb) % r)
    return min(r, len(cov) + 1)


def verify_bruteforce_dps():
    chain_cells = 0
    for r in [3, 5]:
        all_F = list(itertools.product(range(r), repeat=r))
        for L in [0, 1, 2]:
            for T in [0, 1, 2]:
                if T >= r - 1:
                    continue
                dp_all = ad_chain_all_K(r, 2, L, T)
                for K in [0, 1, 2]:
                    tot = 0
                    for F in all_F:
                        U = {1}
                        D = {1}
                        for _ in range(K):
                            if len(U) == r:
                                break
                            s = min(v for v in range(r) if v not in U)
                            C = [s]
                            u = s
                            for _t in range(1, L + 1):
                                w = F[u]
                                if w in U or w in C:
                                    D.add(u)
                                    U.update(C)
                                    break
                                C.append(w)
                                u = w
                            else:
                                D.add(u)
                                U.update(C)
                        for x in range(r):
                            u = x
                            if u in D:
                                tot += 1
                                continue
                            seen = {u}
                            for _s in range(T):
                                u = F[u]
                                if u in D or u in seen:
                                    tot += 1
                                    break
                                seen.add(u)
                    bf = Fraction(tot, len(all_F) * r)
                    assert bf == dp_all[K], f"AD-Chain BF mismatch r={r} K={K} L={L} T={T}: {bf} vs {dp_all[K]}"
                    chain_cells += 1

    hell_cells = 0
    for r in [3, 4]:
        all_F = list(itertools.product(range(r), repeat=r))
        for T in [0, 1, 2]:
            for L in range(0, T + 1):
                dp_all = ad_hellman_all_K(r, 2, L, T)
                T1 = T - L
                for K in [0, 1, 2]:
                    all_S = list(itertools.product(range(r), repeat=K))
                    tot = 0
                    for F in all_F:
                        for st in all_S:
                            U = {1}
                            D = {1}
                            for s in st:
                                if len(U) == r or s in U:
                                    continue
                                C = [s]
                                u = s
                                for _t in range(1, L + 1):
                                    w = F[u]
                                    if w in U or w in C:
                                        D.add(u)
                                        U.update(C)
                                        break
                                    C.append(w)
                                    u = w
                                else:
                                    D.add(u)
                                    U.update(C)
                            for x in range(r):
                                u = x
                                if u in D:
                                    tot += 1
                                    continue
                                seen = {u}
                                for _s in range(T1):
                                    u = F[u]
                                    if u in D or u in seen:
                                        tot += 1
                                        break
                                    seen.add(u)
                    bf = Fraction(tot, len(all_F) * len(all_S) * r)
                    assert bf == dp_all[K], f"AD-Hellman BF mismatch r={r} K={K} L={L} T={T}: {bf} vs {dp_all[K]}"
                    hell_cells += 1
    return chain_cells, hell_cells


def verify_section_a(sec_a: dict):
    perms4 = list(itertools.permutations(range(4)))
    vecs4_all = list({tuple(sum(1 for x in range(4) if f[p[x]] == x) for p in perms4)
                      for f in itertools.product(range(4), repeat=4)})
    assert Fraction(24 + max(sum(v) for v in vecs4_all), 120) == Fraction(2, 5)
    m2 = max(sum(a if a > b else b for a, b in zip(vecs4_all[i], vecs4_all[j]))
             for i in range(len(vecs4_all)) for j in range(i, len(vecs4_all)))
    assert Fraction(24 + m2, 120) == Fraction(8, 15)
    bij4 = [tuple(sum(1 for x in range(4) if p0[p[x]] == x) for p in perms4) for p0 in perms4]
    m4 = max(sum(max(bij4[0][k], bij4[c[0]][k], bij4[c[1]][k], bij4[c[2]][k]) for k in range(24))
             for c in itertools.combinations(range(1, 24), 3))
    assert Fraction(24 + m4, 120) == Fraction(2, 3)
    dom8 = [i for i, p in enumerate(perms4) if p in (
        (0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0),(1,0,2,3),(0,1,3,2),(3,2,0,1),(2,3,1,0))]
    assert sum(max(bij4[j][k] for j in dom8) for k in range(24)) == 64
    dom16 = dom8 + [i for i in range(24) if i not in dom8][:8]
    assert sum(max(bij4[j][k] for j in dom16) for k in range(24)) == 80
    dom5 = [0, 2, 3, 4]
    perms5 = []
    for p in itertools.permutations([1, 2, 3, 4]):
        sig = [0] * 5
        for d, v in zip(dom5, p):
            sig[d] = v
        perms5.append(tuple(sig))
    tot5 = 0
    for cond in (True, False):
        P = [s for s in perms5 if (s[2] < s[4]) == cond]
        buckets = {}
        for s in P:
            for x in range(5):
                k = (s[x], s[(1 - x) % 5])
                buckets.setdefault(k, [0] * 5)[x] += 1
        tot5 += sum(max(c) for c in buckets.values())
    assert tot5 == 120

    dom7 = [0, 2, 3, 4, 5, 6]
    perms7 = []
    for p in itertools.permutations([1, 2, 3, 4, 5, 6]):
        sig = [0] * 7
        for d, v in zip(dom7, p):
            sig[d] = v
        perms7.append(tuple(sig))
    perms6 = list(itertools.permutations(range(6)))
    def parts(n, mv=None):
        mv = n if mv is None else mv
        if n == 0:
            yield []
            return
        for v in range(min(n, mv), 0, -1):
            for rest in parts(n - v, v):
                yield [v] + rest
    best_t0 = 0
    for pt in parts(6):
        pi = [0] * 6
        pos = 0
        for c in pt:
            for j in range(c):
                pi[pos + j] = pos + ((j + 1) % c)
            pos += c
        tot = sum(1 + max(sum(1 for x in range(6) if p[x] == x), sum(1 for x in range(6) if p[x] == pi[x])) for p in perms6)
        if tot > best_t0:
            best_t0 = tot
    assert Fraction(best_t0, 5040) == Fraction(sec_a["r7"]["T0_S1_bijections_exact"])

    forms7 = [(a, b) for a in range(7) for b in range(7) if (a, b) not in ((1, 0), (0, 1))]
    def eval_na7(P_idx):
        best = 0
        for a, b in forms7:
            buckets = {}
            for idx in P_idx:
                sig = perms7[idx]
                for x in range(7):
                    k = (sig[x], sig[(a + b * x) % 7])
                    buckets.setdefault(k, [0] * 7)[x] += 1
            sc = sum(max(c) for c in buckets.values())
            if sc > best:
                best = sc
        return best

    def eval_ad7(P_idx):
        tot = 0
        for v1 in range(7):
            best = 0
            for a, b in forms7:
                buckets = {}
                for idx in P_idx:
                    sig = perms7[idx]
                    for x in range(7):
                        if sig[x] != v1:
                            continue
                        v2 = sig[(a + b * x) % 7]
                        buckets.setdefault(v2, [0] * 7)[x] += 1
                sc = sum(max(c) for c in buckets.values())
                if sc > best:
                    best = sc
            tot += best
        return tot

    assert Fraction(eval_na7(list(range(720))), 5040) == Fraction(4, 7)
    assert Fraction(eval_ad7(list(range(720))), 5040) == Fraction(4, 7)

    pred_map = {
        "sig[2]<sig[3]": lambda s: s[2] < s[3],
        "sig[2]<=3": lambda s: s[2] <= 3,
        "sig[2] in {1,2}": lambda s: s[2] in (1, 2),
        "sig[2]==1": lambda s: s[2] == 1,
    }
    for row in sec_a["r7"]["T1_S1_named_1bit_advices"]:
        pred = pred_map[row["advice"]]
        P0 = [i for i in range(720) if pred(perms7[i])]
        P1 = [i for i in range(720) if not pred(perms7[i])]
        assert [len(P0), len(P1)] == row["fiber_sizes"]
        na = eval_na7(P0) + eval_na7(P1)
        ad = eval_ad7(P0) + eval_ad7(P1)
        assert na == row["na_num_5040"] and Fraction(na, 5040) == Fraction(row["na_exact"])
        assert ad == row["ad_num_5040"] and Fraction(ad, 5040) == Fraction(row["ad_exact"])
        assert Fraction(ad - na, 5040) == Fraction(row["gap_exact"])

    cert = sec_a["r7"]["T1_S1_certified_ad_partition"]
    val = int(cert["bits_hex"], 16)
    P0 = [i for i in range(720) if (val >> i) & 1]
    P1 = [i for i in range(720) if not ((val >> i) & 1)]
    assert [len(P0), len(P1)] == cert["fiber_sizes"]
    assert eval_ad7(P0) + eval_ad7(P1) == cert["ad_num_5040"]
    assert Fraction(cert["ad_num_5040"], 5040) == Fraction(cert["ad_exact"])
    assert eval_na7(P0) + eval_na7(P1) == cert["na_num_5040"]
    assert Fraction(cert["na_num_5040"], 5040) == Fraction(cert["na_on_same_partition"])
    return True


def verify_section_b(sec_b: list, cache: DPCache):
    """Single-pass exhaustive OptBasin over all r^r mappings for each r in {5, 7}."""
    by_r = {}
    for row in sec_b:
        by_r.setdefault(row["r"], {}).setdefault(row["T"], {})[row["K"]] = row
    checked = 0
    for r, tmap in by_r.items():
        Ts = sorted(tmap.keys())
        max_T = max(Ts)
        cand_ds = [d for d in range(r) if d != 1]
        combs2 = list(itertools.combinations(cand_ds, 2))
        cnt = r ** r
        full_mask = (1 << r) - 1
        totals = {T: [0, 0, 0] for T in Ts}
        for F in itertools.product(range(r), repeat=r):
            # Track base & reach incrementally across steps s=0..max_T
            base = 0
            reach = [0] * r
            cur = list(range(r))
            seen = [1 << x for x in range(r)]
            alive = []
            for x in range(r):
                if x == 1:
                    base |= (1 << x)
                else:
                    reach[x] |= (1 << x)
                    alive.append(x)
            for step in range(1, max_T + 1):
                nalive = []
                for x in alive:
                    u = F[cur[x]]
                    cur[x] = u
                    bit = 1 << x
                    if u == 1 or (seen[x] & (1 << u)):
                        base |= bit
                    else:
                        seen[x] |= (1 << u)
                        reach[u] |= bit
                        nalive.append(x)
                alive = nalive
                if step in totals:
                    inv_base = full_mask ^ base
                    bc = base.bit_count()
                    rem = [reach[d] & inv_base for d in range(r)]
                    tarr = totals[step]
                    tarr[0] += bc
                    tarr[1] += bc + max(rem[d].bit_count() for d in cand_ds)
                    tarr[2] += bc + max((rem[d1] | rem[d2]).bit_count() for d1, d2 in combs2)
        for T, kmap in tmap.items():
            for K, row in kmap.items():
                p = Fraction(totals[T][K], cnt * r)
                assert p == Fraction(row["opt_basin"])
                assert add_fb(p, r) == Fraction(row["opt_basin_fb"])
                ch, ch_fb, _ = cache.opt_chain(r, K, T)
                assert ch == Fraction(row["ad_chain"]) and ch_fb == Fraction(row["ad_chain_fb"])
                assert Fraction(min(r, K * (T + 1) + math.comb(T + 2, 2) + 1), r) == Fraction(row["na_affine_ub"])
                assert Fraction(min(r, (K + 1) * (T + 1) + 1), r) == Fraction(row["na_bsgs"])
                checked += 1
    return checked


def verify_sections_c_and_d(rows_c: list, cross_c: list, rows_d: list, cache: DPCache):
    lean_violations = 0
    na_ub_exact_hits = 0
    ad_beats_na_aff_by_K = 0
    ad_beats_na_bsgs_by_K = 0
    max_gap_by_K = (-1.0, None)
    max_gap_bsgs = (-1.0, None)

    for row in rows_c:
        r, g, T, K = row["r"], row["g"], row["T"], row["K"]
        assert is_prime(r) and is_primitive_root(g, r) and T < r - 1
        assert row["S_tab"] == s_tab_bits(r, K)
        assert row["S_hellman"] == s_hellman_bits(r, K)
        assert row["S_pair"] == s_pair_bits(r, K)
        bsgs_D = list(range(2, 2 + K))
        bsgs_forms = [((j * (K + 1)) % r, 1) for j in range(1, T + 1)]
        bsgs_val = Fraction(eval_na_cert(r, bsgs_D, bsgs_forms), r)
        assert bsgs_val == Fraction(min(r, (K + 1) * (T + 1) + 1), r) == Fraction(row["na_bsgs"])
        cert_D, cert_forms = row["na_cert"]
        assert len(cert_D) == K and len(cert_forms) == T
        cert_val = Fraction(eval_na_cert(r, cert_D, cert_forms), r)
        ub_val = Fraction(min(r, K * (T + 1) + math.comb(T + 2, 2) + 1), r)
        assert cert_val == Fraction(row["na_aff_cert"]) <= ub_val == Fraction(row["na_aff_ub"])
        if cert_val == ub_val:
            na_ub_exact_hits += 1
        ad_c, ad_c_fb, Lc = cache.opt_chain(r, K, T)
        ad_h, ad_h_fb, Lh = cache.opt_hell(r, K, T)
        assert ad_c == Fraction(row["ad_chain"]) and ad_c_fb == Fraction(row["ad_chain_fb"]) and Lc == row["ad_chain_L"]
        assert ad_h == Fraction(row["ad_hellman"]) and ad_h_fb == Fraction(row["ad_hellman_fb"]) and Lh == row["ad_hellman_L"]
        kp = max(k for k in range(r) if s_pair_bits(r, k) <= row["S_tab"])
        assert kp == row["kp_matched_S"]
        assert cache.opt_chain(r, kp, T)[1] == Fraction(row["ad_pair_matched_S_fb"])
        S = row["S_tab"]
        c2 = math.comb(T + 2, 2)
        ub_W = min(1.0, (c2 + lean_log_root(S, T)) / r)
        ub_ex = min(1.0, (c2 + 2.0 * math.log(2.0) * S * (T + 1) + math.e) / r)
        ub_rt = min(1.0, (c2 + 2 * S * (T + 1) + 3) / r)
        assert abs(round(ub_W, 6) - row["bounds_at_S_tab"]["lean_W"]) <= 1e-6
        if float(ub_val) > ub_W + 1e-9 or float(ub_val) > ub_ex + 1e-9 or float(ub_val) > ub_rt + 1e-9:
            lean_violations += 1
        if S == 0 and float(ub_val) > min(1.0, (c2 + 1) / r) + 1e-9:
            lean_violations += 1
        if K >= 1:
            g_aff = float(ad_c_fb - ub_val)
            g_bsg = float(ad_c_fb - bsgs_val)
            if g_aff > 0:
                ad_beats_na_aff_by_K += 1
            if g_bsg > 0:
                ad_beats_na_bsgs_by_K += 1
            if g_aff > max_gap_by_K[0]:
                max_gap_by_K = (g_aff, (r, T, K))
            if g_bsg > max_gap_bsgs[0]:
                max_gap_bsgs = (g_bsg, (r, T, K))

    crossover_pair_wins = 0
    crossover_hell_wins = 0
    for row in cross_c:
        r, g, T, K = row["r"], row["g"], row["T"], row["K"]
        assert is_prime(r) and is_primitive_root(g, r) and T < r - 1
        assert row["S_tab"] == s_tab_bits(r, K)
        na_ub = Fraction(min(r, K * (T + 1) + math.comb(T + 2, 2) + 1), r)
        assert na_ub == Fraction(row["na_aff_ub"])
        ad_c, ad_c_fb, Lc = cache.opt_chain(r, K, T)
        ad_h, ad_h_fb, Lh = cache.opt_hell(r, K, T)
        assert ad_c_fb == Fraction(row["ad_chain_fb"]) and Lc == row["ad_chain_L"]
        assert ad_h_fb == Fraction(row["ad_hellman_fb"]) and Lh == row["ad_hellman_L"]
        kp = max(k for k in range(r) if s_pair_bits(r, k) <= row["S_tab"])
        ad_pm_fb = cache.opt_chain(r, kp, T)[1]
        assert kp == row["kp_matched_S"] and ad_pm_fb == Fraction(row["ad_pair_matched_S_fb"])
        if K >= 1 and ad_pm_fb > na_ub:
            crossover_pair_wins += 1
        if K >= 1 and ad_h_fb > na_ub:
            crossover_hell_wins += 1

    for row in rows_d:
        r = row["r"]
        T = 1
        while 4 * math.comb(T + 3, 2) <= r:
            T += 1
        assert T == row["T"]
        assert (4 * math.comb(T + 2, 2) <= r) == row["sub_birthday_ok"]
        assert next(K for K in range(r) if Fraction(min(r, (K + 1) * (T + 1) + 1), r) >= Fraction(1, 2)) == row["K_min_na_bsgs"]
        assert next(K for K in range(r) if Fraction(min(r, K * (T + 1) + math.comb(T + 2, 2) + 1), r) >= Fraction(1, 2)) == row["K_min_na_aff_ub"]
        assert next(K for K in range(r) if cache.opt_chain(r, K, T)[1] >= Fraction(1, 2)) == row["K_min_ad_chain"]
        assert next(K for K in range(r) if cache.opt_hell(r, K, T)[1] >= Fraction(1, 2)) == row["K_min_ad_hellman"]
        assert next(S for S in range(1000) if (math.comb(T + 2, 2) + lean_log_root(S, T)) / r >= 0.5) == row["S_min_lean_log_lb"]
        exp_r16 = 0 if (math.comb(T + 2, 2) + 1) / r >= 0.5 else math.ceil(r / (4 * (T + 2) ** 2))
        assert exp_r16 == row["S_min_r16_lb"]

    return {
        "small_prime_rows": len(rows_c),
        "crossover_rows": len(cross_c),
        "min_advice_rows": len(rows_d),
        "na_ub_exact_hits": na_ub_exact_hits,
        "lean_bound_violations": lean_violations,
        "ad_beats_na_aff_by_K_cells": ad_beats_na_aff_by_K,
        "ad_beats_na_bsgs_by_K_cells": ad_beats_na_bsgs_by_K,
        "max_gap_ad_minus_na_aff_by_K": [round(max_gap_by_K[0], 6), list(max_gap_by_K[1])],
        "max_gap_ad_minus_na_bsgs_by_K": [round(max_gap_bsgs[0], 6), list(max_gap_bsgs[1])],
        "crossover_matched_S_pair_wins": crossover_pair_wins,
        "crossover_matched_S_hellman_wins": crossover_hell_wins,
    }


def main():
    t0 = time.time()
    raw = DATA_PATH.read_bytes()
    assert b"\r" not in raw
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    cache = DPCache()
    bf_chain_cells, bf_hell_cells = verify_bruteforce_dps()
    sec_a_ok = verify_section_a(data["section_a_aiggm"])
    sec_b_checked = verify_section_b(data["section_b_optbasin"], cache)
    stats_cd = verify_sections_c_and_d(
        data["section_c_small_primes"],
        data["section_c_crossover"],
        data["section_d_min_advice_half"],
        cache,
    )

    d_by_r = {row["r"]: row for row in data["section_d_min_advice_half"]}
    out = {
        "task": "T-2335",
        "data_sha256": sha,
        "bf_dp_chain_cells_exact": bf_chain_cells,
        "bf_dp_hellman_cells_exact": bf_hell_cells,
        "section_a_aiggm_verified": sec_a_ok,
        "r5_T0_exact": [row["na"] for row in data["section_a_aiggm"]["r5"] if row["T"] == 0],
        "r7_T0_S1_exact": data["section_a_aiggm"]["r7"]["T0_S1_bijections_exact"],
        "r7_T1_S1_sig2lt3_na": "5/7",
        "r7_T1_S1_sig2lt3_ad": "79/105",
        "r7_T1_S1_sig2lt3_gap": "4/105",
        "r7_T1_S1_cert_ad": data["section_a_aiggm"]["r7"]["T1_S1_certified_ad_partition"]["ad_exact"],
        "section_b_optbasin_rows_exact": sec_b_checked,
        "r7_T1_K1_optbasin": next(x["opt_basin"] for x in data["section_b_optbasin"] if x["r"] == 7 and x["T"] == 1 and x["K"] == 1),
        "primes_7_to_61_count": len({x["r"] for x in data["section_c_small_primes"]}),
        **stats_cd,
        "min_advice_r61_T4": {
            "T": d_by_r[61]["T"],
            "K_ad": d_by_r[61]["K_min_ad_chain"],
            "S_ad_pair": d_by_r[61]["S_min_ad_chain_pair"],
            "K_na_aff": d_by_r[61]["K_min_na_aff_ub"],
            "S_na_aff": d_by_r[61]["S_min_na_aff_ub"],
            "K_na_bsgs": d_by_r[61]["K_min_na_bsgs"],
            "S_lean_lb": d_by_r[61]["S_min_lean_log_lb"],
            "S_r16_lb": d_by_r[61]["S_min_r16_lb"],
        },
        "min_advice_r257_T9": {
            "K_ad": d_by_r[257]["K_min_ad_chain"],
            "S_ad_pair": d_by_r[257]["S_min_ad_chain_pair"],
            "K_na_aff": d_by_r[257]["K_min_na_aff_ub"],
            "S_na_aff": d_by_r[257]["S_min_na_aff_ub"],
            "K_na_bsgs": d_by_r[257]["K_min_na_bsgs"],
            "S_lean_lb": d_by_r[257]["S_min_lean_log_lb"],
            "S_r16_lb": d_by_r[257]["S_min_r16_lb"],
        },
        "min_advice_r509_T14": {
            "K_ad": d_by_r[509]["K_min_ad_chain"],
            "S_ad_pair": d_by_r[509]["S_min_ad_chain_pair"],
            "K_hel": d_by_r[509]["K_min_ad_hellman"],
            "S_hel": d_by_r[509]["S_min_ad_hellman"],
            "K_na_aff": d_by_r[509]["K_min_na_aff_ub"],
            "S_na_aff": d_by_r[509]["S_min_na_aff_ub"],
            "K_na_bsgs": d_by_r[509]["K_min_na_bsgs"],
            "S_na_bsgs": d_by_r[509]["S_min_na_bsgs"],
            "S_lean_lb": d_by_r[509]["S_min_lean_log_lb"],
            "S_r16_lb": d_by_r[509]["S_min_r16_lb"],
        },
        "elapsed_s": round(time.time() - t0, 3),
        "ok": True,
    }
    text = json.dumps(out, indent=2)
    assert len(text.encode("utf-8")) < 6000, f"Output JSON too large: {len(text.encode('utf-8'))} bytes"
    print(text)


if __name__ == "__main__":
    main()
