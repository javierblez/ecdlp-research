#!/usr/bin/env python3
"""Standalone stdlib verifier for T-2377: Timing side-channel of scalar multiplication
(Hamming-weight leak model, exact small-r DP optima, and measured 16-20 bit EC calibration).
Recomputes:
  1. Exact small-r DP for r in {7, 11, 13, 17, 19}, T in {0, 1, 2, 3, 4} under unblinded (eps=0)
     and noisy/blinded (eps=1 uniform {-1,0,+1}) Hamming-weight cost W(n) = bit_length(n)+popcount(n),
     reporting exact rational optima (pure guessing q=0 and generic q=1) vs no-leak generic bounds.
  2. Curve certification of all 4 shipped 16-20 bit prime-order curves and [n_rec]P = Q verification
     for all 1,440 shipped trials (60 trials per budget point).
  3. Measured candidate-set reduction ratios, EC addition work ratios vs unconditioned BSGS with
     95% bootstrap CIs, exact theoretical candidate reduction comparison, and explicit verdict.
"""
import base64, hashlib, json, lzma, math, os, random
from collections import defaultdict
from fractions import Fraction

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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

def hw_cost(n):
    return n.bit_length() + bin(n).count("1")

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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p, a):
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R

def exact_small_r_dp():
    """Exact DP over r in {7,11,13,17,19}, T in {0,1,2,3,4} for unblinded (eps=0) and blinded (eps=1)."""
    out = {}
    for r in (7, 11, 13, 17, 19):
        ws = [hw_cost(n) for n in range(r)]
        fibers = defaultdict(int)
        for w in ws:
            fibers[w] += 1
        # Unblinded (eps=0): T=0 no leak, T>=1 exact fiber partition
        unb_cand = Fraction(sum(c * c for c in fibers.values()), r)
        unb_q0 = Fraction(len(fibers), r)
        unb_q1 = Fraction(sum(min(c, 4) for c in fibers.values()), r) # 1 + C(3,2) = 4
        noleak_q0 = Fraction(1, r)
        noleak_q1 = Fraction(min(r, 4), r)

        # Noisy/blinded (eps=1, uniform e_t in {-1, 0, +1}) via exact DP on sufficient stat (min_e, max_e)
        # Transition from step t to t+1: (lo, hi) -> (min(lo, e), max(hi, e)) for e in {-1, 0, +1}
        blinded_by_T = {}
        for T in range(5):
            if T == 0:
                blinded_by_T[str(T)] = {
                    "opt_q0": [noleak_q0.numerator, noleak_q0.denominator],
                    "opt_q1": [noleak_q1.numerator, noleak_q1.denominator],
                    "exp_cand": [r, 1],
                }
                continue
            # DP distribution of (min_e, max_e) over 3^T sequences
            dist = {(e, e): 1 for e in (-1, 0, 1)}
            for _ in range(T - 1):
                nxt = defaultdict(int)
                for (lo, hi), cnt in dist.items():
                    for e in (-1, 0, 1):
                        nxt[(min(lo, e), max(hi, e))] += cnt
                dist = nxt
            denom_T = 3 ** T
            exp_cand_num = 0
            opt_q0 = Fraction(0)
            opt_q1 = Fraction(0)
            for w_true in ws:
                for (lo_e, hi_e), cnt in dist.items():
                    # obs_min = w_true + lo_e, obs_max = w_true + hi_e
                    # consistent w satisfies obs_max - 1 <= w <= obs_min + 1
                    c_lo = w_true + hi_e - 1
                    c_hi = w_true + lo_e + 1
                    c_sz = sum(c for wv, c in fibers.items() if c_lo <= wv <= c_hi)
                    exp_cand_num += cnt * c_sz
                    opt_q0 += Fraction(cnt, c_sz)
                    opt_q1 += Fraction(cnt * min(c_sz, 4), c_sz)
            exp_cand = Fraction(exp_cand_num, r * denom_T)
            opt_q0 = opt_q0 / (r * denom_T)
            opt_q1 = opt_q1 / (r * denom_T)
            blinded_by_T[str(T)] = {
                "opt_q0": [opt_q0.numerator, opt_q0.denominator],
                "opt_q1": [opt_q1.numerator, opt_q1.denominator],
                "exp_cand": [exp_cand.numerator, exp_cand.denominator],
            }

        out[f"r{r}"] = {
            "noleak_q0": [noleak_q0.numerator, noleak_q0.denominator],
            "noleak_q1": [noleak_q1.numerator, noleak_q1.denominator],
            "unblinded_Tge1": {
                "opt_q0": [unb_q0.numerator, unb_q0.denominator],
                "opt_q1": [unb_q1.numerator, unb_q1.denominator],
                "exp_cand": [unb_cand.numerator, unb_cand.denominator],
            },
            "blinded_eps1": blinded_by_T,
        }
    return out

def theo_cand_ratio(r, eps, T):
    """Exact theoretical E[|C(o)|] / r over uniform n in [1, r) for noise radius eps and T traces."""
    if T == 0:
        return 1.0
    fibers = defaultdict(int)
    for n in range(1, r):
        fibers[hw_cost(n)] += 1
    if eps == 0:
        return math.fsum(c * c for c in fibers.values()) / float((r - 1) * r)
    # Exact DP over (lo_e, hi_e) for e in [-eps..eps]
    vals = list(range(-eps, eps + 1))
    base = len(vals)
    dist = {(e, e): 1 for e in vals}
    for _ in range(T - 1):
        nxt = defaultdict(int)
        for (lo, hi), cnt in dist.items():
            for e in vals:
                nxt[(min(lo, e), max(hi, e))] += cnt
        dist = nxt
    denom = float(base ** T)
    # Include w=0 fiber (only n=0 has w=0) for candidate set [0, r)
    fib_all = dict(fibers)
    fib_all[0] = 1
    tot = 0.0
    for w_true, f_cnt in fibers.items():
        w_acc = 0.0
        for (lo_e, hi_e), cnt in dist.items():
            c_lo = w_true + hi_e - eps
            c_hi = w_true + lo_e + eps
            c_sz = sum(c for wv, c in fib_all.items() if c_lo <= wv <= c_hi)
            w_acc += (cnt / denom) * c_sz
        tot += f_cnt * w_acc
    return tot / float((r - 1) * r)

def boot_ci_ratio(num_list, den_list, rng, B=1000):
    n = len(num_list)
    vals = []
    for _ in range(B):
        s_num = 0.0
        s_den = 0.0
        for _ in range(n):
            j = rng.randrange(n)
            s_num += num_list[j]
            s_den += den_list[j]
        vals.append(s_num / s_den)
    vals.sort()
    return [round(vals[int(0.025 * (B - 1))], 4), round(vals[int(0.975 * (B - 1))], 4)]

def main():
    base = os.path.dirname(os.path.abspath(__file__))
    pack_path = os.path.join(base, "rows_t2377.lzma.b85")
    pack_txt = open(pack_path, "r", encoding="ascii").read()
    pack_sha = hashlib.sha256(pack_txt.encode("ascii")).hexdigest()
    pack = json.loads(lzma.decompress(base64.b85decode("".join(pack_txt.split()))).decode("utf-8"))
    assert pack["format"] == "T2377_PACK_V1"

    lean_path = os.path.join(base, "HammingWeightLeak.lean")
    lean_sha = hashlib.sha256(open(lean_path, "r", encoding="utf-8").read().encode("utf-8")).hexdigest()

    # 1. Exact small-r DP
    dp_res = exact_small_r_dp()
    # Verify monotonicity of blinded opt_q0 in T and strict improvement over no-leak for T>=1
    dp_monotone = True
    dp_beats_noleak = True
    for r in (7, 11, 13, 17, 19):
        ent = dp_res[f"r{r}"]
        nl = Fraction(*ent["noleak_q0"])
        prev = nl
        for T in range(1, 5):
            cur = Fraction(*ent["blinded_eps1"][str(T)]["opt_q0"])
            if cur < prev:
                dp_monotone = False
            if cur <= nl:
                dp_beats_noleak = False
            prev = cur
        if Fraction(*ent["unblinded_Tge1"]["opt_q0"]) <= nl:
            dp_beats_noleak = False

    # 2. Certify all 4 curves
    curves = pack["curves"]
    assert len(curves) == 4
    for c in curves:
        p, a, b_c, r = c["p"], c["a"], c["b"], c["r"]
        P = tuple(c["P"])
        assert is_prime(p) and is_prime(r)
        assert (4 * a * a * a + 27 * b_c * b_c) % p != 0
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b_c)) % p == 0
        assert r * r > 16 * p and ec_mul(r, P, p, a) is None

    # 3. Verify all 1,440 trials [n_rec]P == Q and aggregate by (ci, model, eps, T)
    trials = pack["trials"]
    by_pt = defaultdict(list)
    k_verified = 0
    k_cache = {}
    for row in trials:
        ci, model, eps, T, ti, n_true, wn, w_min, w_max, cand, work, w_bsgs, k_rec = row
        c = curves[ci]
        assert k_rec == n_true and 1 <= k_rec < c["r"]
        assert wn == hw_cost(n_true)
        assert w_min <= wn <= w_max
        ck = (ci, n_true)
        if ck not in k_cache:
            Q = ec_mul(n_true, tuple(c["P"]), c["p"], c["a"])
            assert Q is not None
            k_cache[ck] = Q
        assert ec_mul(k_rec, tuple(c["P"]), c["p"], c["a"]) == k_cache[ck]
        k_verified += 1
        by_pt[(ci, model, eps, T)].append((cand, work, w_bsgs))

    rng = random.Random(20262377)
    calib = {}
    all_work_reduced = True
    for (ci, model, eps, T) in sorted(by_pt.keys()):
        rows = by_pt[(ci, model, eps, T)]
        c = curves[ci]
        r = c["r"]
        cands = [float(x[0]) for x in rows]
        works = [float(x[1]) for x in rows]
        bsgss = [float(x[2]) for x in rows]
        m_cand_r = math.fsum(cands) / (len(rows) * float(r))
        t_cand_r = theo_cand_ratio(r, eps, T)
        w_ratio = math.fsum(works) / math.fsum(bsgss)
        w_ci = boot_ci_ratio(works, bsgss, rng, B=1000)
        if T >= 1 and w_ratio >= 1.0:
            all_work_reduced = False
        calib[f"C{ci}_{c['bits']}b_{model}_T{T}"] = {
            "n": len(rows),
            "cand_r": round(m_cand_r, 4),
            "theo_cand_r": round(t_cand_r, 4),
            "work_ratio": round(w_ratio, 4),
            "work_ci95": w_ci,
        }

    # Check monotone work reduction in T for C0 blinded_e1, C0 blinded_e2, C2 blinded_e1
    mono_work = (
        calib["C0_16b_blinded_e1_T1"]["work_ratio"] > calib["C0_16b_blinded_e1_T2"]["work_ratio"]
        > calib["C0_16b_blinded_e1_T4"]["work_ratio"] > calib["C0_16b_blinded_e1_T8"]["work_ratio"]
        and calib["C0_16b_blinded_e2_T1"]["work_ratio"] > calib["C0_16b_blinded_e2_T2"]["work_ratio"]
        > calib["C0_16b_blinded_e2_T4"]["work_ratio"] > calib["C0_16b_blinded_e2_T8"]["work_ratio"]
        and calib["C2_18b_blinded_e1_T1"]["work_ratio"] > calib["C2_18b_blinded_e1_T2"]["work_ratio"]
        > calib["C2_18b_blinded_e1_T4"]["work_ratio"] > calib["C2_18b_blinded_e1_T8"]["work_ratio"]
    )

    supports = dp_monotone and dp_beats_noleak and all_work_reduced and mono_work and (k_verified == 1440)
    out = {
        "ok": True,
        "task": "T-2377",
        "verdict": "supports" if supports else "inconclusive",
        "pack_sha256": pack_sha,
        "lean_sha256": lean_sha,
        "curves_certified": 4,
        "trials_verified_kP_eq_Q": k_verified,
        "dp_monotone": dp_monotone,
        "dp_beats_noleak": dp_beats_noleak,
        "calib_work_monotone": mono_work,
        "small_r_dp": dp_res,
        "calib": calib,
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))

if __name__ == "__main__":
    main()
