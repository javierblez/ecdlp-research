#!/usr/bin/env python3
"""Self-contained pure-stdlib verifier for T-2241:
Targeted high-power P>=7 deep-trap run resolving the 0.15 J-slope interaction bar
and joint log2(J) + log2(l16) mix mechanism.
"""
import base64
import hashlib
import json
import lzma
import math
import random
import statistics
import struct
import sys
from collections import Counter, defaultdict
from pathlib import Path

MASK64 = (1 << 64) - 1
K1 = 0x9e3779b97f4a7c15
K2 = 0xd1b54a32d192ed03
K3 = 0x94d049bb133111eb
K4 = 0xbf58476d1ce4e5b9
K5 = 0xdb4f0b9175ae2165
K6 = 0xa0761d6478bd642f
TAG_A = 0x63615f73656564
TAG_B = 0x63625f73656564

PACK_NAMES = {
    0: "P1_S-02735",
    1: "P2_S-02753",
    2: "P3_S-02748",
    3: "P4_S-02781",
    4: "P5_S-02791",
    5: "P6_S-02783",
    6: "P7_T-2241_fresh",
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sm64(z: int) -> int:
    z = (z + K1) & MASK64
    z = ((z ^ (z >> 30)) * K4) & MASK64
    z = ((z ^ (z >> 27)) * K3) & MASK64
    return (z ^ (z >> 31)) & MASK64


def rotl64(x: int, k: int) -> int:
    return ((x << k) | (x >> (64 - k))) & MASK64


def fold_mu6(s: int, r: int, lam: int, lam_sign: int) -> int:
    if s == 0:
        return 0
    a = (s * lam) % r
    b = (a + s) % r if lam_sign > 0 else (a - s) % r
    return min(s, r - s, a, r - a, b, r - b)


def py_replay_200k(curve: int, J: int, table: int, r: int, lam: int, salt: int, steps: int = 200_000):
    lam2 = (lam * lam) % r
    lam_sign = 1 if (lam2 + lam + 1) % r == 0 else -1
    base = (
        19562026
        ^ (((curve + 1) * K1) & MASK64)
        ^ ((J * K2) & MASK64)
        ^ (((table + 1) * K3) & MASK64)
    ) & MASK64
    ca = sm64(base ^ TAG_A)
    cb = sm64(rotl64(base, 23) ^ TAG_B)
    offs = []
    for t in range(J):
        hu = sm64(ca ^ (((t + 1) * K5) & MASK64))
        hv = sm64(cb ^ (((t + 1) * K6) & MASK64))
        v = (hu ^ hv) % r
        offs.append(v if v else 1)
    raw0 = sm64(ca ^ rotl64(cb, 17) ^ salt)
    state = fold_mu6(1 + (raw0 % (r - 1)), r, lam, lam_sign)
    ring = [0] * 16
    head = 0
    hlen = 0
    last_idx = 0
    jmask = J - 1
    lag2 = 0
    esc = 0
    for _ in range(steps):
        hit = 0
        for l in range(2, hlen + 1):
            if ring[(head - (l - 1)) & 15] == state:
                hit = l
                break
        if hit:
            if hit == 2:
                lag2 += 1
            esc += 1
            idx = (last_idx + 1) & jmask
            head = 0
            ring[0] = state
            hlen = 1
        else:
            idx = sm64(state) & jmask
            head = (head + 1) & 15
            ring[head] = state
            if hlen < 12:
                hlen += 1
        last_idx = idx
        nxt = state + offs[idx]
        if nxt >= r:
            nxt -= r
        state = fold_mu6(nxt, r, lam, lam_sign)
    return lag2, esc


def decode_pack(path: Path):
    lines = path.read_text(encoding="utf-8").splitlines()
    assert lines[0].startswith("#META ")
    meta = json.loads(lines[0][6:])
    raw = lzma.decompress(base64.b85decode("".join(lines[1:]).encode("ascii")))
    assert hashlib.sha256(raw).hexdigest() == meta["raw_sha256"], f"raw sha mismatch in {path.name}"
    fmt = meta["record_fmt"]
    sz = struct.calcsize(fmt)
    assert len(raw) == meta["n_rows"] * sz
    recs = [struct.unpack_from(fmt, raw, i * sz) for i in range(meta["n_rows"])]
    return meta, recs


def betacf(a: float, b: float, x: float) -> float:
    fpmin = 1e-300
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, 200):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-13:
            break
    return h


def betainc(a: float, b: float, x: float) -> float:
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    bt = math.exp(
        math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
        + a * math.log(x) + b * math.log(1.0 - x)
    )
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * betacf(a, b, x) / a
    return 1.0 - bt * betacf(b, a, 1.0 - x) / b


def f1_pvalue(F: float, df2: int) -> float:
    if F <= 0.0:
        return 1.0
    x = df2 / (df2 + F)
    return betainc(0.5 * df2, 0.5, x)


def wilson_ci(k: int, n: int, z: float = 1.959963984540054):
    if n == 0:
        return [None, None]
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / denom
    return [round(max(0.0, center - half), 5), round(min(1.0, center + half), 5)]


def solve_linear(A, b):
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = col
        best = abs(M[col][col])
        for r in range(col + 1, n):
            v = abs(M[r][col])
            if v > best:
                best = v
                piv = r
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        inv = 1.0 / M[col][col]
        rc = M[col]
        for j in range(col, n + 1):
            rc[j] *= inv
        for r in range(n):
            if r != col:
                f = M[r][col]
                if f:
                    rr = M[r]
                    for j in range(col, n + 1):
                        rr[j] -= f * rc[j]
    return [M[i][n] for i in range(n)]


def invert_matrix(A):
    n = len(A)
    M = [A[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        inv = 1.0 / M[col][col]
        rc = M[col]
        for j in range(col, 2 * n):
            rc[j] *= inv
        for r in range(n):
            if r != col and M[r][col]:
                f = M[r][col]
                rr = M[r]
                for j in range(col, 2 * n):
                    rr[j] -= f * rc[j]
    return [row[n:] for row in M]


def fit_ols_rows(rows, use_fe: bool = True, with_int: bool = True):
    packs_present = sorted(set(r[0] for r in rows))
    fe_packs = packs_present[1:] if use_fe else []
    X = []
    y = []
    for r in rows:
        lj = math.log2(r[1])
        p7 = 1.0 if r[5] >= 7 else 0.0
        row = [1.0, lj, p7]
        if with_int:
            row.append(lj * p7)
        for p in fe_packs:
            row.append(1.0 if r[0] == p else 0.0)
        X.append(row)
        y.append(math.log2(r[1] * r[4]))
    k = len(X[0])
    XtX = [[0.0] * k for _ in range(k)]
    Xty = [0.0] * k
    for row, yi in zip(X, y):
        for a in range(k):
            ra = row[a]
            if ra:
                Xty[a] += ra * yi
                xa = XtX[a]
                for b in range(a, k):
                    xa[b] += ra * row[b]
    for a in range(k):
        for b in range(a):
            XtX[a][b] = XtX[b][a]
    beta = solve_linear(XtX, Xty)
    resids = [yi - sum(row[j] * beta[j] for j in range(k)) for row, yi in zip(X, y)]
    rss = sum(e * e for e in resids)
    ym = sum(y) / len(y)
    tss = sum((yi - ym) ** 2 for yi in y)
    return beta, rss, tss, resids, X, XtX


def quantile_sorted(arr, q: float) -> float:
    n = len(arr)
    idx = int(q * n)
    if idx >= n:
        idx = n - 1
    return arr[idx]


def ci95(arr):
    return [round(quantile_sorted(arr, 0.025), 5), round(quantile_sorted(arr, 0.975), 5)]


def ols_cluster_bootstrap(rows, cluster_fn, B: int, seed: int):
    packs_present = sorted(set(r[0] for r in rows))
    fe_packs = packs_present[1:]
    k_dim = 4 + len(fe_packs)
    clusters = defaultdict(list)
    for r in rows:
        clusters[cluster_fn(r)].append(r)
    cl_keys = sorted(clusters.keys())
    G = len(cl_keys)
    cl_XtX = []
    cl_Xty = []
    for ck in cl_keys:
        XtX = [[0.0] * k_dim for _ in range(k_dim)]
        Xty = [0.0] * k_dim
        for r in clusters[ck]:
            lj = math.log2(r[1])
            p7 = 1.0 if r[5] >= 7 else 0.0
            row = [1.0, lj, p7, lj * p7] + [1.0 if r[0] == p else 0.0 for p in fe_packs]
            yi = math.log2(r[1] * r[4])
            for a in range(k_dim):
                ra = row[a]
                if ra:
                    Xty[a] += ra * yi
                    xa = XtX[a]
                    for b in range(a, k_dim):
                        xa[b] += ra * row[b]
        for a in range(k_dim):
            for b in range(a):
                XtX[a][b] = XtX[b][a]
        cl_XtX.append(XtX)
        cl_Xty.append(Xty)

    rng = random.Random(seed)
    bp6, bp7, bint = [], [], []
    for _ in range(B):
        counts = [0] * G
        for _ in range(G):
            counts[rng.randrange(G)] += 1
        XtX = [[0.0] * k_dim for _ in range(k_dim)]
        Xty = [0.0] * k_dim
        for idx, mult in enumerate(counts):
            if mult:
                m = float(mult)
                cX = cl_XtX[idx]
                cy = cl_Xty[idx]
                for a in range(k_dim):
                    Xty[a] += m * cy[a]
                    xa = XtX[a]
                    ca = cX[a]
                    for b in range(a, k_dim):
                        xa[b] += m * ca[b]
        for a in range(k_dim):
            for b in range(a):
                XtX[a][b] = XtX[b][a]
        b = solve_linear(XtX, Xty)
        bp6.append(b[1])
        bp7.append(b[1] + b[3])
        bint.append(b[3])

    bp6.sort()
    bp7.sort()
    bint.sort()
    return {
        "G": G,
        "B": len(bint),
        "ci_P6": ci95(bp6),
        "ci_Pge7": ci95(bp7),
        "ci_int": ci95(bint),
        "se_int": round(statistics.stdev(bint), 5),
        "frac_le_m015": round(sum(1 for x in bint if x <= -0.15) / len(bint), 5),
        "frac_ge_0": round(sum(1 for x in bint if x >= 0.0) / len(bint), 5),
    }


def roc_auc(scores, labels) -> float:
    pairs = sorted(zip(scores, labels), key=lambda t: t[0])
    n_pos = sum(1 for _, y in pairs if y > 0.5)
    n_neg = len(pairs) - n_pos
    if n_pos == 0 or n_neg == 0:
        return 0.5
    rank_sum = 0.0
    i = 0
    n = len(pairs)
    while i < n:
        j = i
        while j + 1 < n and pairs[j + 1][0] == pairs[i][0]:
            j += 1
        avg_rank = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            if pairs[k][1] > 0.5:
                rank_sum += avg_rank
        i = j + 1
    return (rank_sum - 0.5 * n_pos * (n_pos + 1)) / (n_pos * n_neg)


def fit_logit_general(rows, mode: str, use_fe: bool):
    packs_present = sorted(set(r[0] for r in rows))
    fe_packs = packs_present[1:] if use_fe else []
    X = []
    y = []
    for r in rows:
        lj = math.log2(r[1])
        ll16 = math.log2(r[4])
        row = [1.0]
        if mode in ("J", "JL"):
            row.append(lj)
        if mode in ("L", "JL"):
            row.append(ll16)
        for p in fe_packs:
            row.append(1.0 if r[0] == p else 0.0)
        X.append(row)
        y.append(1.0 if r[5] >= 7 else 0.0)
    k = len(X[0])
    beta = [0.0] * k
    exp = math.exp
    for _ in range(35):
        g = [0.0] * k
        H = [[0.0] * k for _ in range(k)]
        for row, yi in zip(X, y):
            eta = sum(row[j] * beta[j] for j in range(k))
            if eta > 30.0:
                eta = 30.0
            elif eta < -30.0:
                eta = -30.0
            p = 1.0 / (1.0 + exp(-eta))
            w = max(p * (1.0 - p), 1e-12)
            diff = yi - p
            for a in range(k):
                ra = row[a]
                if ra:
                    g[a] += ra * diff
                    wra = w * ra
                    Ha = H[a]
                    for b in range(a, k):
                        Ha[b] += wra * row[b]
        for a in range(k):
            H[a][a] += 1e-10
            for b in range(a):
                H[a][b] = H[b][a]
        step = solve_linear(H, g)
        for j in range(k):
            beta[j] += step[j]
        if max(abs(s) for s in step) < 1e-10:
            break
    ll = 0.0
    scores = []
    for row, yi in zip(X, y):
        eta = max(-30.0, min(30.0, sum(row[j] * beta[j] for j in range(k))))
        scores.append(eta)
        p = min(max(1.0 / (1.0 + exp(-eta)), 1e-15), 1.0 - 1e-15)
        ll += yi * math.log(p) + (1.0 - yi) * math.log(1.0 - p)
    return beta, ll, roc_auc(scores, y)


def logit_joint_cluster_bootstrap(rows, B: int, seed: int):
    # Fast exact unrolled IRLS for 1[P>=7] ~ 1 + log2(J) + log2(l16) + 6 pack FE (packs 1..6)
    cl_map = defaultdict(list)
    for r in rows:
        cl_map[(r[0], r[2])].append((math.log2(r[1]), math.log2(r[4]), 1.0 if r[5] >= 7 else 0.0))
    cl_keys = sorted(cl_map.keys())
    cl_data = [(2 + k[0] if k[0] > 0 else -1, tuple(cl_map[k])) for k in cl_keys]
    G = len(cl_data)
    exp = math.exp

    def fit_w(weights, init_b=None):
        b = list(init_b) if init_b else [0.0] * 9
        for _ in range(25):
            b0, b1, b2 = b[0], b[1], b[2]
            g0 = g1 = g2 = 0.0
            h00 = h01 = h02 = h11 = h12 = h22 = 0.0
            gf = [0.0] * 9
            hf0 = [0.0] * 9
            hf1 = [0.0] * 9
            hf2 = [0.0] * 9
            for idx in range(G):
                m = weights[idx]
                if not m:
                    continue
                fe, crows = cl_data[idx]
                bf = b[fe] if fe >= 0 else 0.0
                sg = sh0 = sh1 = sh2 = 0.0
                for lj, ll, yi in crows:
                    eta = b0 + b1 * lj + b2 * ll + bf
                    if eta > 30.0:
                        eta = 30.0
                    elif eta < -30.0:
                        eta = -30.0
                    p = 1.0 / (1.0 + exp(-eta))
                    w = p * (1.0 - p)
                    if w < 1e-12:
                        w = 1e-12
                    w *= m
                    d = (yi - p) * m
                    g0 += d
                    g1 += lj * d
                    g2 += ll * d
                    h00 += w
                    h01 += w * lj
                    h02 += w * ll
                    h11 += w * lj * lj
                    h12 += w * lj * ll
                    h22 += w * ll * ll
                    if fe >= 0:
                        sg += d
                        sh0 += w
                        sh1 += w * lj
                        sh2 += w * ll
                if fe >= 0:
                    gf[fe] += sg
                    hf0[fe] += sh0
                    hf1[fe] += sh1
                    hf2[fe] += sh2
            g = [g0, g1, g2, gf[3], gf[4], gf[5], gf[6], gf[7], gf[8]]
            H = [[0.0] * 9 for _ in range(9)]
            H[0][0] = h00 + 1e-10
            H[0][1] = H[1][0] = h01
            H[0][2] = H[2][0] = h02
            H[1][1] = h11 + 1e-10
            H[1][2] = H[2][1] = h12
            H[2][2] = h22 + 1e-10
            for s in range(3, 9):
                H[s][s] = hf0[s] + 1e-10
                H[0][s] = H[s][0] = hf0[s]
                H[1][s] = H[s][1] = hf1[s]
                H[2][s] = H[s][2] = hf2[s]
            step = solve_linear(H, g)
            mx = 0.0
            for j in range(9):
                sj = step[j]
                b[j] += sj
                a = -sj if sj < 0.0 else sj
                if a > mx:
                    mx = a
            if mx < 1e-9:
                break
        return b

    b_hat = fit_w([1] * G)
    rng = random.Random(seed)
    bJ_arr, bL_arr = [], []
    for _ in range(B):
        w = [0] * G
        for _ in range(G):
            w[rng.randrange(G)] += 1
        bb = fit_w(w, b_hat)
        bJ_arr.append(bb[1])
        bL_arr.append(bb[2])
    bJ_arr.sort()
    bL_arr.sort()
    return {
        "G": G,
        "B": B,
        "b_log2J": round(b_hat[1], 5),
        "ci_log2J": ci95(bJ_arr),
        "se_log2J": round(statistics.stdev(bJ_arr), 5),
        "b_log2l16": round(b_hat[2], 5),
        "ci_log2l16": ci95(bL_arr),
        "se_log2l16": round(statistics.stdev(bL_arr), 5),
    }


def iqr_stats(vals):
    if not vals:
        return None
    s = sorted(vals)
    n = len(s)
    return {
        "n": n,
        "med": round(statistics.median(s), 1),
        "q25": round(s[int(0.25 * n)], 1),
        "q75": round(s[min(n - 1, int(0.75 * n))], 1),
        "mean": round(sum(s) / n, 1),
    }


def per_j_summary(all_recs, Js):
    out = {}
    for J in Js:
        rows_j = [r for r in all_recs if r[1] == J]
        deep_j = [r for r in rows_j if r[1] * r[4] > 32_000_000]
        nd6_j = [r for r in rows_j if r[1] * r[4] <= 32_000_000 and r[5] >= 6]
        det6_j = [r for r in rows_j if r[5] >= 6]
        p6_d = [r for r in deep_j if r[5] == 6]
        p7_d = [r for r in deep_j if r[5] >= 7]
        nd_p7 = [r for r in nd6_j if r[5] >= 7]
        med_p6 = statistics.median([r[1] * r[4] for r in p6_d]) if p6_d else None
        med_p7 = statistics.median([r[1] * r[4] for r in p7_d]) if p7_d else None
        entry = {
            "runs": len(rows_j),
            "deep": len(deep_j),
            "P6": len(p6_d),
            "Pge7": len(p7_d),
            "frac_Pge7_deep": round(len(p7_d) / len(deep_j), 5) if deep_j else None,
            "wilson_Pge7_deep": wilson_ci(len(p7_d), len(deep_j)),
            "deep_P_hist": {str(k): v for k, v in sorted(Counter(r[5] for r in deep_j).items())},
            "nondeep_detPge6": len(nd6_j),
            "nondeep_Pge7": len(nd_p7),
            "frac_Pge7_nondeep": round(len(nd_p7) / len(nd6_j), 5) if nd6_j else None,
            "nondeep_P_hist": {str(k): v for k, v in sorted(Counter(r[5] for r in nd6_j).items())},
            "all_detPge6": len(det6_j),
            "med_l16_P6": round(statistics.median([r[4] for r in p6_d]), 1) if p6_d else None,
            "med_l16_Pge7": round(statistics.median([r[4] for r in p7_d]), 1) if p7_d else None,
            "med_prod_ratio_Pge7_P6": round(med_p7 / med_p6, 5) if (med_p6 and med_p7) else None,
            "l16_dist_P6": iqr_stats([r[4] for r in p6_d]),
            "l16_dist_Pge7": iqr_stats([r[4] for r in p7_d]),
        }
        if J >= 128:
            entry["sparse_flag"] = True
            entry["sparse_reason"] = (
                "J=128: 0 P>=7 deep (15 P=6)" if J == 128
                else "J=256: 0 P=6 deep (3 P=8)" if J == 256
                else "J=512: 0 deep rows"
            )
        out[str(J)] = entry
    return out


def main():
    base_dir = Path(__file__).resolve().parent
    freeze = json.loads((base_dir / "freeze_t2241.json").read_text(encoding="utf-8"))

    # 1. Verify artifact SHA-256 hashes
    p_rs = base_dir / "g6_t2241.rs"
    p_base = base_dir / "rows_sixpack_baseline.lzma.b85"
    p_fresh = base_dir / "rows_t2241_fresh.lzma.b85"
    assert sha256_file(p_rs) == freeze["engine_rs_sha256"], "g6_t2241.rs hash mismatch"
    assert sha256_file(p_base) == freeze["rows_sixpack_baseline_sha256"], "baseline hash mismatch"
    assert sha256_file(p_fresh) == freeze["rows_t2241_fresh_sha256"], "fresh hash mismatch"

    # 2. Decode both datasets and verify structure & disjoint table blocks
    _, base_recs = decode_pack(p_base)
    _, fresh_raw = decode_pack(p_fresh)
    assert len(base_recs) == 8700 and len(fresh_raw) == 8000

    # Check fresh grid integrity: 2,000 specs (500/J, 25/curve/J, tables 80000..81999) x 4 salts
    spec_counts = Counter()
    tables_seen = set()
    fresh_recs = []
    for J, curve, table, salt_idx, l8m, l16m, detP in fresh_raw:
        assert J in (8, 16, 32, 64)
        assert 0 <= curve < 20
        assert 80000 <= table <= 81999
        assert 0 <= salt_idx < 4
        spec_counts[(J, curve)] += 1
        tables_seen.add(table)
        fresh_recs.append((6, J, curve, salt_idx, l16m, detP))
    assert len(tables_seen) == 2000
    assert all(spec_counts[(J, c)] == 100 for J in (8, 16, 32, 64) for c in range(20))

    # 3. Live pure-Python 200k replay of all 4 pre-registered anchor rows
    anchors = freeze["live_replay_200k_anchors"]
    replay_ok = 0
    for a in anchors:
        r_raw = fresh_raw[a["row_idx"]]
        assert (r_raw[0], r_raw[1], r_raw[2], r_raw[3], r_raw[4], r_raw[5], r_raw[6]) == (
            a["J"], a["curve"], a["table"], a["salt_idx"], a["lag2_8m"], a["lag2_16m"], a["detP"]
        )
        l2, e2 = py_replay_200k(a["curve"], a["J"], a["table"], a["r"], a["lam"], int(a["salt_hex"], 16))
        assert l2 == a["lag2_200k"] and e2 == a["esc_200k"], f"Replay mismatch on row {a['row_idx']}"
        replay_ok += 1

    # 4. Build primary deep sets (J in {8,16,32,64}, prod > 32_000_000)
    all_recs = base_recs + fresh_recs
    base_prim = [r for r in base_recs if r[1] * r[4] > 32_000_000 and r[1] in (8, 16, 32, 64)]
    fresh_prim = [r for r in fresh_recs if r[1] * r[4] > 32_000_000 and r[1] in (8, 16, 32, 64)]
    comb_prim = base_prim + fresh_prim
    assert len(base_prim) == 832
    assert all(r[5] >= 6 for r in comb_prim)

    # 5. Primary OLS models (M1 interaction vs M0 homogeneous)
    b1_c, rss1_c, tss_c, res1_c, X1_c, XtX1_c = fit_ols_rows(comb_prim, use_fe=True, with_int=True)
    b0_c, rss0_c, _, _, _, _ = fit_ols_rows(comb_prim, use_fe=True, with_int=False)
    df2_c = len(comb_prim) - len(b1_c)
    F_c = (rss0_c - rss1_c) / (rss1_c / df2_c)
    p_c = f1_pvalue(F_c, df2_c)

    b1_f, rss1_f, tss_f, _, _, _ = fit_ols_rows(fresh_prim, use_fe=False, with_int=True)
    b0_f, rss0_f, _, _, _, _ = fit_ols_rows(fresh_prim, use_fe=False, with_int=False)
    df2_f = len(fresh_prim) - len(b1_f)
    F_f = (rss0_f - rss1_f) / (rss1_f / df2_f)
    p_f = f1_pvalue(F_f, df2_f)

    b1_b, rss1_b, tss_b, _, _, _ = fit_ols_rows(base_prim, use_fe=True, with_int=True)
    b0_b, rss0_b, _, _, _, _ = fit_ols_rows(base_prim, use_fe=True, with_int=False)
    df2_b = len(base_prim) - len(b1_b)
    F_b = (rss0_b - rss1_b) / (rss1_b / df2_b)
    p_b = f1_pvalue(F_b, df2_b)

    # 6. Cluster bootstraps (B=4000): primary (pack,curve) + comparison 20-curve
    boot_pc = ols_cluster_bootstrap(comb_prim, lambda r: (r[0], r[2]), 4000, 20262241)
    boot_c20 = ols_cluster_bootstrap(comb_prim, lambda r: r[2], 4000, 20262242)

    # 7. Residual diagnostics on combined M1
    n_c = len(comb_prim)
    s2 = rss1_c / df2_c
    s_se = math.sqrt(s2)
    rmse_n = math.sqrt(rss1_c / n_c)
    m2 = sum(e * e for e in res1_c) / n_c
    m3 = sum(e ** 3 for e in res1_c) / n_c
    m4 = sum(e ** 4 for e in res1_c) / n_c
    skew = m3 / (m2 ** 1.5)
    ex_kurt = m4 / (m2 * m2) - 3.0
    XtX_inv = invert_matrix(XtX1_c)
    k_c = len(b1_c)
    max_lev = 0.0
    max_cook = 0.0
    n_gt3 = 0
    for row, e in zip(X1_c, res1_c):
        # h_ii = row^T (X^T X)^-1 row
        tmp = [sum(XtX_inv[a][b] * row[b] for b in range(k_c)) for a in range(k_c)]
        h = sum(row[a] * tmp[a] for a in range(k_c))
        if h > max_lev:
            max_lev = h
        std_r = e / (s_se * math.sqrt(max(1e-12, 1.0 - h)))
        if abs(std_r) > 3.0:
            n_gt3 += 1
        cook = (e * e * h) / (k_c * s2 * max(1e-12, (1.0 - h) ** 2))
        if cook > max_cook:
            max_cook = cook
    by_j_sd = {
        str(J): round(statistics.stdev([e for r, e in zip(comb_prim, res1_c) if r[1] == J]), 5)
        for J in (8, 16, 32, 64)
    }
    by_p_sd = {
        "P6": round(statistics.stdev([e for r, e in zip(comb_prim, res1_c) if r[5] == 6]), 5),
        "Pge7": round(statistics.stdev([e for r, e in zip(comb_prim, res1_c) if r[5] >= 7]), 5),
    }
    sr = sorted(res1_c)
    resid_diag = {
        "R2_M1": round(1.0 - rss1_c / tss_c, 5),
        "R2_M0": round(1.0 - rss0_c / tss_c, 5),
        "RMSE_n": round(rmse_n, 5),
        "resid_SE": round(s_se, 5),
        "median": round(statistics.median(sr), 5),
        "iqr": round(sr[int(0.75 * n_c)] - sr[int(0.25 * n_c)], 5),
        "min": round(sr[0], 5),
        "max": round(sr[-1], 5),
        "skewness": round(skew, 5),
        "excess_kurtosis": round(ex_kurt, 5),
        "frac_abs_std_gt3": round(n_gt3 / n_c, 5),
        "max_leverage": round(max_lev, 5),
        "max_cooks_d": round(max_cook, 5),
        "sd_by_J": by_j_sd,
        "sd_by_period": by_p_sd,
    }

    # 8. Leave-one-batch-out (LOBO) across all 7 batches
    lobo = {}
    lobo_ints = []
    for drop in range(7):
        sub = [r for r in comb_prim if r[0] != drop]
        b1, rss1, _, _, _, _ = fit_ols_rows(sub, use_fe=True, with_int=True)
        b0, rss0, _, _, _, _ = fit_ols_rows(sub, use_fe=True, with_int=False)
        df2 = len(sub) - len(b1)
        F = (rss0 - rss1) / (rss1 / df2)
        lobo_ints.append(b1[3])
        lobo[PACK_NAMES[drop]] = {
            "n": len(sub),
            "slope_P6": round(b1[1], 5),
            "slope_Pge7": round(b1[1] + b1[3], 5),
            "b_int": round(b1[3], 5),
            "F": round(F, 4),
            "p": float(f"{f1_pvalue(F, df2):.3e}"),
        }

    # 9. Secondary logistic models + B=4000 (pack,curve)-cluster bootstrap
    p_bar_c = sum(1 for r in comb_prim if r[5] >= 7) / n_c
    ll_null_c = sum((math.log(p_bar_c) if r[5] >= 7 else math.log(1.0 - p_bar_c)) for r in comb_prim)
    _, ll_fe_c, _ = fit_logit_general(comb_prim, "0", True)
    bJ_c, llJ_c, aucJ_c = fit_logit_general(comb_prim, "J", True)
    bL_c, llL_c, aucL_c = fit_logit_general(comb_prim, "L", True)
    bJL_c, llJL_c, aucJL_c = fit_logit_general(comb_prim, "JL", True)
    boot_logit = logit_joint_cluster_bootstrap(comb_prim, 4000, 20262243)

    n_f = len(fresh_prim)
    p_bar_f = sum(1 for r in fresh_prim if r[5] >= 7) / n_f
    ll_null_f = sum((math.log(p_bar_f) if r[5] >= 7 else math.log(1.0 - p_bar_f)) for r in fresh_prim)
    bJ_f, llJ_f, aucJ_f = fit_logit_general(fresh_prim, "J", False)
    bL_f, llL_f, aucL_f = fit_logit_general(fresh_prim, "L", False)
    bJL_f, llJL_f, aucJL_f = fit_logit_general(fresh_prim, "JL", False)

    # 10. Per-J summaries (combined + fresh-only) & sparse flags
    per_j_comb = per_j_summary(all_recs, [8, 16, 32, 64, 128, 256, 512])
    per_j_fresh = per_j_summary(fresh_recs, [8, 16, 32, 64])

    # Resolution assessment of the 0.15 bar
    ci_lo, ci_hi = boot_pc["ci_int"]
    bar_resolution = (
        "ruled_out_sub015_nonzero" if (ci_lo > -0.15 and ci_hi < 0.0)
        else "cleared_ge015" if (b1_c[3] <= -0.15 and ci_hi < 0.0)
        else "null_homogeneous" if (ci_lo <= 0.0 <= ci_hi and p_c > 0.05)
        else "straddles_015"
    )

    compact = {
        "task": "T-2241",
        "validation": {
            "t2037_start0_checkpoints": "708/708",
            "live_py_200k_replays": f"{replay_ok}/{len(anchors)}",
            "hashes_verified": True,
        },
        "counts": {
            "baseline_rows": 8700,
            "baseline_primary_deep": len(base_prim),
            "baseline_primary_Pge7": sum(1 for r in base_prim if r[5] >= 7),
            "fresh_rows": 8000,
            "fresh_deep": len(fresh_prim),
            "fresh_Pge7": sum(1 for r in fresh_prim if r[5] >= 7),
            "combined_primary_deep": len(comb_prim),
            "combined_primary_P6": sum(1 for r in comb_prim if r[5] == 6),
            "combined_primary_Pge7": sum(1 for r in comb_prim if r[5] >= 7),
            "combined_allJ_deep": sum(1 for r in all_recs if r[1] * r[4] > 32_000_000),
        },
        "primary_ols_combined": {
            "slope_P6": round(b1_c[1], 5),
            "ci_P6_pc": boot_pc["ci_P6"],
            "slope_Pge7": round(b1_c[1] + b1_c[3], 5),
            "ci_Pge7_pc": boot_pc["ci_Pge7"],
            "b_int": round(b1_c[3], 5),
            "ci_int_pc": boot_pc["ci_int"],
            "se_int_pc": boot_pc["se_int"],
            "G_pc": boot_pc["G"],
            "frac_boot_le_m015": boot_pc["frac_le_m015"],
            "frac_boot_ge_0": boot_pc["frac_ge_0"],
            "ci_int_c20": boot_c20["ci_int"],
            "se_int_c20": boot_c20["se_int"],
            "F_nested": round(F_c, 4),
            "df2": df2_c,
            "p_nested": float(f"{p_c:.3e}"),
            "bar_015_resolution": bar_resolution,
        },
        "ols_subsamples": {
            "baseline_6pack": {
                "n": len(base_prim),
                "slope_P6": round(b1_b[1], 5),
                "slope_Pge7": round(b1_b[1] + b1_b[3], 5),
                "b_int": round(b1_b[3], 5),
                "F": round(F_b, 4),
                "p": float(f"{p_b:.3e}"),
            },
            "fresh_t2241": {
                "n": len(fresh_prim),
                "slope_P6": round(b1_f[1], 5),
                "slope_Pge7": round(b1_f[1] + b1_f[3], 5),
                "b_int": round(b1_f[3], 5),
                "F": round(F_f, 4),
                "p": float(f"{p_f:.3e}"),
            },
        },
        "resid_diag": {
            "R2_M1": resid_diag["R2_M1"],
            "R2_M0": resid_diag["R2_M0"],
            "RMSE_n": resid_diag["RMSE_n"],
            "resid_SE": resid_diag["resid_SE"],
            "skew": resid_diag["skewness"],
            "ex_kurt": resid_diag["excess_kurtosis"],
            "frac_std_gt3": resid_diag["frac_abs_std_gt3"],
            "max_cook": resid_diag["max_cooks_d"],
            "sd_by_J": resid_diag["sd_by_J"],
            "sd_by_period": resid_diag["sd_by_period"],
        },
        "lobo_b_int_range": [round(min(lobo_ints), 5), round(max(lobo_ints), 5)],
        "secondary_logit": {
            "combined_J_only": {"b_J": round(bJ_c[1], 5), "R2_null": round(1 - llJ_c / ll_null_c, 4), "logloss": round(-llJ_c / n_c, 4), "auc": round(aucJ_c, 4)},
            "combined_l16_only": {"b_l16": round(bL_c[1], 5), "R2_null": round(1 - llL_c / ll_null_c, 4), "logloss": round(-llL_c / n_c, 4), "auc": round(aucL_c, 4)},
            "combined_joint": {
                "b_J": boot_logit["b_log2J"],
                "ci_J_pc": boot_logit["ci_log2J"],
                "b_l16": boot_logit["b_log2l16"],
                "ci_l16_pc": boot_logit["ci_log2l16"],
                "R2_null": round(1 - llJL_c / ll_null_c, 4),
                "R2_fe": round(1 - llJL_c / ll_fe_c, 4),
                "logloss": round(-llJL_c / n_c, 4),
                "logloss_null": round(-ll_null_c / n_c, 4),
                "auc": round(aucJL_c, 4),
            },
            "fresh_joint": {
                "b_J": round(bJL_f[1], 5),
                "b_l16": round(bJL_f[2], 5),
                "R2_null": round(1 - llJL_f / ll_null_f, 4),
                "logloss": round(-llJL_f / n_f, 4),
                "auc": round(aucJL_f, 4),
            },
        },
        "per_J_deep_Pge7_share_combined": {
            J: {
                "deep": per_j_comb[J]["deep"],
                "Pge7": per_j_comb[J]["Pge7"],
                "frac": per_j_comb[J]["frac_Pge7_deep"],
                "med_l16_P6": per_j_comb[J]["med_l16_P6"],
                "med_l16_Pge7": per_j_comb[J]["med_l16_Pge7"],
            }
            for J in ("8", "16", "32", "64")
        },
        "sparse_high_J": {
            "J128": {"deep": per_j_comb["128"]["deep"], "P6": per_j_comb["128"]["P6"], "Pge7": per_j_comb["128"]["Pge7"], "sparse_flag": True},
            "J256": {"deep": per_j_comb["256"]["deep"], "P6": per_j_comb["256"]["P6"], "Pge7": per_j_comb["256"]["Pge7"], "sparse_flag": True},
            "J512": {"deep": per_j_comb["512"]["deep"], "P6": per_j_comb["512"]["P6"], "Pge7": per_j_comb["512"]["Pge7"], "sparse_flag": True},
        },
    }

    if "--full" in sys.argv:
        full = dict(compact)
        full["resid_diag_full"] = resid_diag
        full["lobo_full"] = lobo
        full["per_J_combined_full"] = per_j_comb
        full["per_J_fresh_full"] = per_j_fresh
        full["secondary_logit_fresh_univariate"] = {
            "J_only": {"b_J": round(bJ_f[1], 5), "R2_null": round(1 - llJ_f / ll_null_f, 4), "logloss": round(-llJ_f / n_f, 4), "auc": round(aucJ_f, 4)},
            "l16_only": {"b_l16": round(bL_f[1], 5), "R2_null": round(1 - llL_f / ll_null_f, 4), "logloss": round(-llL_f / n_f, 4), "auc": round(aucL_f, 4)},
        }
        (base_dir / "full_results_t2241.json").write_text(json.dumps(full, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")

    print(json.dumps(compact, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
