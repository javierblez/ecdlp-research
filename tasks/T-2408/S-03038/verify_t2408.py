#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2408:
Goldreich-Levin hard-core bit theorem for prime-order ECDLP.
Verifies:
  1. Exact Fraction Walsh-Hadamard Parseval & bent-function sharpness for n in {2,4,6,8}.
  2. Exhaustive pairwise XOR-span uniformity, exact variance M*(1 - mu^2), and
     exhaustive vs Chebyshev failure on (n,k) in {(2,3),(2,4),(3,3)}.
  3. Exact Fraction Chebyshev vs exact i.i.d. Binomial majority-vote failure.
  4. Real-curve Goldreich-Levin FWHT list-decoding scalar recovery ([x_rec]P == Q)
     across 5 certified 16-24 bit prime-order curves (20 planted targets x 2 noise regimes = 40 runs).
Note: Scalar-class/generic-oracle calibration only; no o(sqrt(r)) or wall-clock claim.
"""
import hashlib
import json
import math
from fractions import Fraction


def dot2_int(x: int, s: int) -> int:
    return bin(x & s).count("1") & 1


def sign_bit(b: int) -> int:
    return 1 if b == 0 else -1


def bent_ip(m: int, s: int) -> int:
    acc = 0
    for i in range(m):
        acc ^= ((s >> (2 * i)) & 1) & ((s >> (2 * i + 1)) & 1)
    return acc


def fwht_int(vec):
    """In-place exact integer Walsh-Hadamard transform: out[x] = sum_s vec[s] * (-1)^<x,s>."""
    a = list(vec)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h <<= 1
    return a


def verify_bent_sharpness():
    rows = []
    for n in (2, 4, 6, 8):
        m = n // 2
        N = 1 << n
        p_vals = [bent_ip(m, s) for s in range(N)]
        f_vals = [sign_bit(v) for v in p_vals]
        raw_hat = fwht_int(f_vals)
        fhat = [Fraction(v, N) for v in raw_hat]
        # Independently verify predAdv(x) = predProb(x) - 1/2 == fHat(x) / 2 by direct enumeration
        adv_direct = []
        for x in range(N):
            agree = sum(1 for s in range(N) if p_vals[s] == dot2_int(x, s))
            adv_direct.append(Fraction(agree, N) - Fraction(1, 2))
        assert all(adv_direct[x] == fhat[x] / 2 for x in range(N))
        parseval_fhat = sum(v * v for v in fhat)
        parseval_adv = sum(v * v for v in adv_direct)
        assert parseval_fhat == Fraction(1, 1)
        assert parseval_adv == Fraction(1, 4)
        target_fhat = Fraction(1, 1 << m)
        target_eps = Fraction(1, 1 << (m + 1))
        assert all(abs(v) == target_fhat for v in fhat)
        assert all(abs(v) == target_eps for v in adv_direct)
        heavy_count = sum(1 for v in adv_direct if abs(v) >= target_eps)
        gl_bound = Fraction(1, 1) / (4 * target_eps * target_eps)
        assert Fraction(heavy_count, 1) == gl_bound == Fraction(N, 1)
        rows.append({
            "n": n,
            "abs_fhat": str(target_fhat),
            "eps": str(target_eps),
            "heavy_list_card": heavy_count,
            "gl_bound": str(gl_bound),
            "exact_equality": True,
        })
    return {"all_passed": True, "parseval_fhat": "1", "parseval_adv": "1/4", "cases": rows}


def xor_query_int(R, a: int) -> int:
    out = 0
    k = len(R)
    for i in range(k):
        if (a >> i) & 1:
            out ^= R[i]
    return out


def verify_exhaustive_xor_span():
    uniformity = []
    for n, k in ((2, 3), (2, 4), (3, 3)):
        N = 1 << n
        total_bases = N ** k
        expected_single = N ** (k - 1)
        expected_pair = N ** (k - 2)
        M = (1 << k) - 1
        # Precompute all bases R as tuples
        bases = []
        for idx in range(total_bases):
            cur = idx
            R = []
            for _ in range(k):
                R.append(cur & (N - 1))
                cur >>= n
            bases.append(tuple(R))
        # Precompute xor_query(R, a) for all bases and nonzero masks a
        qmat = [[xor_query_int(R, a) for a in range(1, M + 1)] for R in bases]
        single_checks = 0
        pair_checks = 0
        for j in range(n):
            ej = 1 << j
            for a_idx in range(M):
                cnt = [0] * N
                for b_idx in range(total_bases):
                    cnt[qmat[b_idx][a_idx] ^ ej] += 1
                assert all(c == expected_single for c in cnt)
                single_checks += 1
            for a_idx in range(M):
                for b_idx2 in range(a_idx + 1, M):
                    cnt2 = [0] * (N * N)
                    for r_idx in range(total_bases):
                        u = qmat[r_idx][a_idx] ^ ej
                        v = qmat[r_idx][b_idx2] ^ ej
                        cnt2[(u << n) | v] += 1
                    assert all(c == expected_pair for c in cnt2)
                    pair_checks += 1
        uniformity.append({
            "n": n, "k": k, "M": M, "total_bases": total_bases,
            "single_fiber": expected_single, "pair_fiber": expected_pair,
            "single_checks": single_checks, "pair_checks": pair_checks,
        })

    # Exact Fraction variance and failure rate vs Chebyshev on concrete predictors
    var_cases = []
    test_specs = [
        ("bent2_k3", 2, 3, [bent_ip(1, s) for s in range(4)], 0, 0),
        ("bent2_k4", 2, 4, [bent_ip(1, s) for s in range(4)], 0, 1),
        ("biased_n3_1err", 3, 3, [dot2_int(5, s) ^ (1 if s == 0 else 0) for s in range(8)], 5, 2),
        ("biased_n3_2err", 3, 3, [dot2_int(5, s) ^ (1 if s in (0, 3) else 0) for s in range(8)], 5, 0),
    ]
    for label, n, k, P, x, j in test_specs:
        N = 1 << n
        total_bases = N ** k
        M = (1 << k) - 1
        ej = 1 << j
        agree = sum(1 for s in range(N) if P[s] == dot2_int(x, s))
        adv = Fraction(agree, N) - Fraction(1, 2)
        mu = 2 * adv
        assert mu > 0
        sums = []
        for idx in range(total_bases):
            cur = idx
            R = []
            for _ in range(k):
                R.append(cur & (N - 1))
                cur >>= n
            s_val = 0
            for a in range(1, M + 1):
                q = xor_query_int(R, a) ^ ej
                s_val += sign_bit(P[q] ^ dot2_int(x, q))
            sums.append(s_val)
        mean_exact = Fraction(sum(sums), total_bases)
        assert mean_exact == M * mu
        var_exact = Fraction(sum((Fraction(s) - mean_exact) ** 2 for s in sums), total_bases)
        var_theory = Fraction(M) * (1 - mu * mu)
        assert var_exact == var_theory
        fail_exact = Fraction(sum(1 for s in sums if s <= 0), total_bases)
        cheb_sharp = (1 - mu * mu) / (Fraction(M) * mu * mu)
        cheb_simple = Fraction(1, 1) / (Fraction(M) * mu * mu)
        assert fail_exact <= cheb_sharp < cheb_simple
        var_cases.append({
            "label": label, "n": n, "k": k, "M": M,
            "mu": str(mu), "var_exact": str(var_exact),
            "fail_exact": str(fail_exact), "cheb_sharp": str(cheb_sharp),
            "cheb_simple": str(cheb_simple),
        })
    return {"all_passed": True, "uniformity": uniformity, "variance_cases": var_cases}


def verify_chebyshev_vs_binomial():
    rows = []
    for eps_num, eps_den in ((1, 4), (1, 8)):
        eps = Fraction(eps_num, eps_den)
        p = Fraction(1, 2) + eps
        q = Fraction(1, 2) - eps
        mu = 2 * eps
        for k in (3, 4, 5, 6, 7):
            M = (1 << k) - 1
            cheb_sharp = (1 - mu * mu) / (Fraction(M) * mu * mu)
            cheb_simple = Fraction(1, 1) / (Fraction(M) * mu * mu)
            binom_fail = sum(
                Fraction(math.comb(M, t)) * (p ** t) * (q ** (M - t))
                for t in range((M - 1) // 2 + 1)
            )
            assert Fraction(0) < binom_fail < cheb_sharp < cheb_simple
            ratio = float(cheb_sharp / binom_fail)
            rows.append({
                "eps": str(eps), "M": M,
                "binom_fail_f64": round(float(binom_fail), 10),
                "cheb_sharp_f64": round(float(cheb_sharp), 10),
                "cheb_simple_f64": round(float(cheb_simple), 10),
                "cheb_over_binom": round(ratio, 3),
            })
    return {"all_passed": True, "grid_count": len(rows), "rows": rows}


def is_prime_det(n: int) -> bool:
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


def ec_add(P, Q, a: int, p: int):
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


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def sha256_u32(tag: bytes) -> int:
    return int.from_bytes(hashlib.sha256(tag).digest()[:4], "big")


def verify_real_curve_gl():
    # 5 certified 16-24 bit prime-order short-Weierstrass curves E: y^2 = x^3 + a*x + b (mod p)
    CURVES = [
        {"bits": 16, "p": 65521,    "a": 1, "b": 80, "r": 65437,    "P": (2, 53738)},
        {"bits": 18, "p": 262139,   "a": 1, "b": 52, "r": 261439,   "P": (3, 249411)},
        {"bits": 20, "p": 1048573,  "a": 1, "b": 14, "r": 1048193,  "P": (1, 1048569)},
        {"bits": 22, "p": 4194301,  "a": 1, "b": 23, "r": 4190411,  "P": (1, 4194296)},
        {"bits": 24, "p": 16777213, "a": 1, "b": 94, "r": 16776623, "P": (2, 15147000)},
    ]
    REGIMES = [
        {"tag": "eps_025", "eps_num": 1, "eps_den": 4, "k": 7},   # M = 127
        {"tag": "eps_020", "eps_num": 1, "eps_den": 5, "k": 8},   # M = 255
    ]

    curve_summaries = []
    total_runs = 0
    total_recovered = 0
    total_ec_verified = 0
    rank_sum = 0
    max_rank = 0
    regime_stats = {r["tag"]: {"queries": 0, "agrees": 0, "runs": 0, "recovered": 0} for r in REGIMES}

    for c_idx, c in enumerate(CURVES):
        bits, p, a, b, r, P = c["bits"], c["p"], c["a"], c["b"], c["r"], c["P"]
        # Rigorous curve certification
        assert is_prime_det(p) and is_prime_det(r)
        assert r.bit_length() == bits and r <= (1 << bits)
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        assert ec_mul(r, P, a, p) is None
        s_bound = math.isqrt(p) + 1
        assert abs(p + 1 - r) <= 2 * s_bound
        assert 2 * r > p + 1 + 2 * s_bound  # Hasse-interval uniqueness => #E(F_p) = r

        # Deterministic planted targets Q_t = [x_t]P (4 per curve)
        targets = []
        for t_idx in range(4):
            h = int.from_bytes(hashlib.sha256(f"T2408:target:{c_idx}:{t_idx}".encode()).digest()[:8], "big")
            x_true = 1 + (h % (r - 1))
            Q = ec_mul(x_true, P, a, p)
            assert Q is not None
            targets.append((t_idx, x_true, Q))

        curve_rec = 0
        for reg in REGIMES:
            tag = reg["tag"]
            k = reg["k"]
            K = 1 << k
            M = K - 1
            # Threshold for flipping: oracle agrees with probability 1/2 + eps_num/eps_den
            agree_thresh = ((1 << 32) * (reg["eps_den"] + 2 * reg["eps_num"])) // (2 * reg["eps_den"])
            for t_idx, x_true, Q in targets:
                total_runs += 1
                # Genuine Goldreich-Levin noisy oracle (returns noisy <x_true, s> mod 2)
                prefix = f"T2408:oracle:{c_idx}:{t_idx}:{tag}:".encode()
                st_reg = regime_stats[tag]
                def query_oracle(s_val: int) -> int:
                    true_bit = dot2_int(x_true, s_val)
                    u = sha256_u32(prefix + s_val.to_bytes(4, "big"))
                    st_reg["queries"] += 1
                    if u < agree_thresh:
                        st_reg["agrees"] += 1
                        return true_bit
                    return true_bit ^ 1

                # Sample k random basis vectors R_0..R_{k-1} in {0..2^bits - 1}
                R = []
                for i in range(k):
                    h = int.from_bytes(
                        hashlib.sha256(f"T2408:basis:{c_idx}:{t_idx}:{tag}:{i}".encode()).digest()[:4],
                        "big",
                    )
                    R.append(h & ((1 << bits) - 1))
                # Precompute r_a = xor_query(R, a) for a in 0..2^k-1
                r_span = [0] * K
                for a_mask in range(1, K):
                    lsb = a_mask & -a_mask
                    bit_idx = lsb.bit_length() - 1
                    r_span[a_mask] = r_span[a_mask ^ lsb] ^ R[bit_idx]

                # Query oracle n * M times and run exact FWHT over a in 0..2^k-1 per bit j
                # For each g in 0..K-1, score_j[g] = sum_{a!=0} signBit(P(r_a ^ e_j)) * (-1)^<a, g>
                scores_by_bit = []
                for j in range(bits):
                    ej = 1 << j
                    vec = [0] * K
                    for a_mask in range(1, K):
                        vec[a_mask] = sign_bit(query_oracle(r_span[a_mask] ^ ej))
                    scores_by_bit.append(fwht_int(vec))

                # Rank all 2^k guesses g by total bit-margin confidence sum_j |score_j[g]|
                cands = []
                for g in range(K):
                    conf = 0
                    x_cand = 0
                    for j in range(bits):
                        sc = scores_by_bit[j][g]
                        conf += abs(sc)
                        if sc <= 0:
                            x_cand |= (1 << j)
                    cands.append((conf, g, x_cand))
                cands.sort(key=lambda item: item[0], reverse=True)

                x_rec = None
                win_rank = None
                for rank_i, (_, g, x_cand) in enumerate(cands, 1):
                    if 0 <= x_cand < r and ec_mul(x_cand, P, a, p) == Q:
                        x_rec = x_cand
                        win_rank = rank_i
                        break
                assert x_rec is not None
                assert x_rec == x_true
                assert ec_mul(x_rec, P, a, p) == Q
                total_recovered += 1
                total_ec_verified += 1
                curve_rec += 1
                st_reg["runs"] += 1
                st_reg["recovered"] += 1
                rank_sum += win_rank
                if win_rank > max_rank:
                    max_rank = win_rank

        curve_summaries.append({
            "bits": bits, "p": p, "r": r,
            "certified_hasse_unique": True,
            "runs": 4 * len(REGIMES),
            "ec_verified": curve_rec,
        })

    regime_summary = {}
    for tag, st_r in regime_stats.items():
        regime_summary[tag] = {
            "runs": st_r["runs"],
            "recovered": st_r["recovered"],
            "oracle_queries": st_r["queries"],
            "empirical_oracle_acc": round(st_r["agrees"] / st_r["queries"], 6),
        }

    return {
        "all_passed": True,
        "curves_certified": len(CURVES),
        "total_runs": total_runs,
        "total_recovered": total_recovered,
        "total_ec_verified": total_ec_verified,
        "mean_fwht_rank": round(rank_sum / total_runs, 3),
        "max_fwht_rank": max_rank,
        "regimes": regime_summary,
        "curves": curve_summaries,
    }


def main():
    bent = verify_bent_sharpness()
    xspan = verify_exhaustive_xor_span()
    cheb = verify_chebyshev_vs_binomial()
    rc = verify_real_curve_gl()
    report = {
        "task": "T-2408",
        "all_checks_passed": True,
        "bent_all_passed": bent["all_passed"],
        "bent_parseval_fhat": bent["parseval_fhat"],
        "bent_parseval_adv": bent["parseval_adv"],
        "bent_cases_count": len(bent["cases"]),
        "xor_span_all_passed": xspan["all_passed"],
        "xor_span_variance_cases": len(xspan["variance_cases"]),
        "cheb_vs_binom_all_passed": cheb["all_passed"],
        "cheb_vs_binom_grid_count": cheb["grid_count"],
        "real_curve_all_passed": rc["all_passed"],
        "curves_certified": rc["curves_certified"],
        "real_curve_total_runs": rc["total_runs"],
        "real_curve_total_recovered": rc["total_recovered"],
        "real_curve_total_ec_verified": rc["total_ec_verified"],
        "real_curve_mean_fwht_rank": rc["mean_fwht_rank"],
        "real_curve_max_fwht_rank": rc["max_fwht_rank"],
        "eps025_oracle_acc": rc["regimes"]["eps_025"]["empirical_oracle_acc"],
        "eps020_oracle_acc": rc["regimes"]["eps_020"]["empirical_oracle_acc"],
        "bent_sharpness": bent,
        "xor_span_exhaustive": xspan,
        "chebyshev_vs_binomial": cheb,
        "real_curve_gl_extraction": rc,
    }
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
