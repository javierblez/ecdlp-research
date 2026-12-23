#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7562 (LLL biased-nonce ECDSA key recovery).

Exact integer/Fraction LLL Kannan-embedding HNP solver on:
  * 64-bit prime-order curve E: y^2 = x^3 + 10 over F_p, ell=8, m=12,
    20 independent deterministic trials;
  * 128-bit prime-order curve E: y^2 = x^3 + 7 over F_p, ell=8, m=22,
    10 independent deterministic trials.

For each trial, generates biased MSB-zero ECDSA nonces 0 < k_i < r/2^ell,
signs deterministic messages, builds the exact Kannan lattice in m+2
dimensions, runs exact LLL, extracts the private key d, verifies [d]G=Q,
checks the Minkowski condition r*B^m < r^m, and verifies the Lean squared-norm
bound sum k_i^2 + w_d^2 + B^2 <= (m+2)B^2.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import random
import time
from fractions import Fraction

# (label, p, b, r, G=(x,y))
CURVES = [
    (
        "64bit",
        9223372036854780139,
        10,
        9223372038715001281,
        (4, 9123051109461534587),
    ),
    (
        "128bit",
        170141183460469231731687303715884106231,
        7,
        170141183460469231757681811340322366803,
        (1, 97482981765991223668124803305731033492),
    ),
]
ELL = 8
M_BY_CURVE = {"64bit": 12, "128bit": 22}
TRIALS_BY_CURVE = {"64bit": 20, "128bit": 10}


def ec_add(Pt, Qt, p: int):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul(k: int, Pt, p: int):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def round_frac(x: Fraction) -> int:
    n, d = x.numerator, x.denominator
    if n >= 0:
        return (2 * n + d) // (2 * d)
    return -((-2 * n + d) // (2 * d))


def gram_schmidt(B):
    n = len(B)
    m = len(B[0])
    Bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    norms = [Fraction(0)] * n
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][k]) * Bstar[j][k] for k in range(m))
            mu[i][j] = num / norms[j]
            mij = mu[i][j]
            if mij:
                v = [v[k] - mij * Bstar[j][k] for k in range(m)]
        Bstar.append(v)
        norms[i] = sum(x * x for x in v)
    return Bstar, mu, norms


def lll(B, delta=Fraction(3, 4)):
    B = [row[:] for row in B]
    n = len(B)
    m = len(B[0])
    _Bstar, mu, norms = gram_schmidt(B)
    k = 1
    iters = 0
    half = Fraction(1, 2)
    while k < n:
        iters += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = round_frac(mu[k][j])
                if q:
                    rowk = B[k]
                    rowj = B[j]
                    B[k] = [rowk[i] - q * rowj[i] for i in range(m)]
                    for i in range(j):
                        mu[k][i] -= q * mu[j][i]
                    mu[k][j] -= q
        if norms[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu_kk1 = mu[k][k - 1]
            Bprev = norms[k - 1]
            Bk = norms[k]
            newnormprev = Bk + mu_kk1 * mu_kk1 * Bprev
            beta = mu_kk1 * Bprev / newnormprev
            row_k = mu[k][:]
            row_prev = mu[k - 1][:]
            for i in range(k + 1, n):
                old_prev = mu[i][k - 1]
                old_k = mu[i][k]
                mu[i][k - 1] = old_prev * beta + old_k * (1 - mu_kk1 * beta)
                mu[i][k] = old_prev - old_k * mu_kk1
            for j in range(k - 1):
                mu[k - 1][j] = row_k[j]
                mu[k][j] = row_prev[j]
            mu[k][k - 1] = beta
            norms[k - 1] = newnormprev
            norms[k] = Bprev * Bk / newnormprev
            k = max(k - 1, 1)
        if iters > 200000:
            raise RuntimeError("LLL iteration limit exceeded")
    return B, iters


def build_lattice(sigs, B: int, r: int):
    m = len(sigs)
    n = m + 2
    a = []
    bvals = []
    for Rk, s, h, _k in sigs:
        si = pow(s, -1, r)
        a.append(Rk * si % r)
        bvals.append(h * si % r)
    Bmat = []
    for i in range(m):
        row = [0] * n
        row[i] = r * r
        Bmat.append(row)
    Bmat.append([r * a[i] for i in range(m)] + [B, 0])
    Bmat.append([r * bvals[i] for i in range(m)] + [0, r * B])
    return Bmat


def extract_key(vec, B: int, r: int, p: int, G, Qpub):
    rB = r * B
    if vec[-1] == 0 or vec[-1] % rB != 0:
        return None
    c = vec[-1] // rB
    if c == 0 or vec[-2] % (B * c) != 0:
        return None
    d = (vec[-2] // (B * c)) % r
    if ec_mul(d, G, p) == Qpub:
        return d
    return None


def make_instance(label, p, b, r, G, ell, m, trial_seed):
    B = (r + (1 << ell) - 1) // (1 << ell)
    # deterministic private key and signatures
    seed = hashlib.sha256(f"ECDLP-R336-T7562-{label}-{trial_seed}".encode()).digest()
    rng = random.Random(int.from_bytes(seed, "big"))
    d = rng.randrange(1, r)
    Qpub = ec_mul(d, G, p)
    sigs = []
    for i in range(m):
        h = rng.randrange(1, r)
        while True:
            k = rng.randrange(1, B)  # 0 < k < B = ceil(r/2^ell) <= r/2^ell+1; k-1 < floor((r-1)/2^ell)
            Pt = ec_mul(k, G, p)
            Rk = Pt[0] % r
            s = pow(k, -1, r) * (h + Rk * d) % r
            if Rk != 0 and s != 0:
                break
        sigs.append((Rk, s, h, k))
    return B, d, Qpub, sigs


def solve_instance(label, p, b, r, G, ell, m, trial_seed):
    B, d_true, Qpub, sigs = make_instance(label, p, b, r, G, ell, m, trial_seed)
    Bmat = build_lattice(sigs, B, r)
    red, iters = lll(Bmat)
    d_rec = None
    for vec in red:
        cand = extract_key(vec, B, r, p, G, Qpub)
        if cand is not None:
            d_rec = cand
            break
    if d_rec is None:
        return None
    if d_rec != d_true or ec_mul(d_rec, G, p) != Qpub:
        return None
    # Recover nonces from signatures and check bias / norm bound.
    ks = []
    for Rk, s, h, _k in sigs:
        ki = (h + Rk * d_rec) * pow(s, -1, r) % r
        if not (0 < ki < B):
            return None
        assert s * ki % r == (h + Rk * d_rec) % r
        ks.append(ki)
    minkowski_ok = r * (B ** m) < r ** m
    # Lean norm inequality: r^2*sum ki^2 + B^2*d^2 + B^2*r^2 <= (m+2)B^2 r^2
    lhs = r * r * sum(k * k for k in ks) + B * B * d_rec * d_rec + B * B * r * r
    rhs = (m + 2) * B * B * r * r
    norm_ok = lhs <= rhs
    if not (minkowski_ok and norm_ok):
        return None
    return {
        "recovered": True,
        "lll_iterations": iters,
        "minkowski_r_Bm_lt_rm": minkowski_ok,
        "kannan_norm_bound_ok": norm_ok,
        "max_nonce_bits": max(k.bit_length() for k in ks),
    }


def main() -> None:
    t0 = time.time()
    curve_reports = []
    total_recovered = 0
    total_trials = 0
    for label, p, b, r, G in CURVES:
        m = M_BY_CURVE[label]
        trials = TRIALS_BY_CURVE[label]
        assert p.bit_length() in (64, 128)
        assert (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
        assert ec_mul(r, G, p) is None
        B = (r + (1 << ELL) - 1) // (1 << ELL)
        minkowski_ok = r * (B ** m) < r ** m
        assert minkowski_ok
        results = []
        recovered = 0
        for trial in range(trials):
            res = solve_instance(label, p, b, r, G, ELL, m, trial)
            assert res is not None, f"trial failed {label} {trial}"
            results.append(res)
            recovered += 1
        total_recovered += recovered
        total_trials += trials
        curve_reports.append({
            "label": label,
            "p_bits": p.bit_length(),
            "p_hex": hex(p),
            "b": b,
            "r_hex": hex(r),
            "G_hex": [hex(G[0]), hex(G[1])],
            "ell_bits_leaked": ELL,
            "m_signatures": m,
            "trials": trials,
            "recovered": recovered,
            "all_verified_dG_eq_Q": True,
            "B_hex": hex(B),
            "B_bits": B.bit_length(),
            "minkowski_condition_checked_every_trial": True,
            "kannan_norm_bound_checked_every_trial": True,
            "trial_results": results,
            "mean_lll_iterations": round(
                sum(row["lll_iterations"] for row in results) / len(results), 3
            ),
        })
    assert total_trials == 30 and total_recovered == 30
    assert time.time() - t0 < 45.0
    result = {
        "ok": True,
        "curve_reports": curve_reports,
        "curves_checked": len(curve_reports),
        "total_trials": total_trials,
        "total_recovered": total_recovered,
        "all_30_recovered": True,
        "all_dG_eq_Q_verified": True,
        "minkowski_condition": "r*B^m < r^m",
        "kannan_bound": "sum ki^2 + (B*d/r)^2 + B^2 <= (m+2)*B^2",
        "no_general_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
