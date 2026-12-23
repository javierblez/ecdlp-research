#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7563 (HNP LLL phase transition).

On the explicit 64-bit prime-order curve
    p = 9223372036854780139, E: y^2 = x^3 + 10,
    r = 9223372038715001281, G = (4, 9123051109461534587),
runs deterministic biased-nonce ECDSA HNP LLL experiments:

  * ell in {4, 8}, m* = ceil(64/ell), m in {m*-2, m*-1, m*, m*+2, m*+4},
    15 trials each;
  * unbiased ell=0, m=20, 15 trials.

Uses exact Fraction/int incremental LLL (delta=99/100) with a centered
Kannan embedding lattice and reports exact recovery rates.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import random
import time
from fractions import Fraction

P = 9223372036854780139
CURVE_B = 10
R = 9223372038715001281
G = (4, 9123051109461534587)
TRIALS = 15
SEED_SALT = "ECDLP-R336-T7563-x8"


def ec_add(Pt, Qt, p: int = P):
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


def ec_mul(k: int, Pt, p: int = P):
    Rr = None
    Q = Pt
    while k:
        if k & 1:
            Rr = ec_add(Rr, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return Rr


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
        bi = [Fraction(x) for x in B[i]]
        v = bi[:]
        for j in range(i):
            num = sum(bi[k] * Bstar[j][k] for k in range(m))
            mu[i][j] = num / norms[j]
            mij = mu[i][j]
            if mij:
                v = [v[k] - mij * Bstar[j][k] for k in range(m)]
        Bstar.append(v)
        norms[i] = sum(x * x for x in v)
    return Bstar, mu, norms


def lll(B, delta=Fraction(17, 20)):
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


def make_instance(ell: int, m: int, trial: int):
    B = (R + (1 << ell) - 1) // (1 << ell) if ell > 0 else R
    seed = hashlib.sha256(
        f"{SEED_SALT}-ell{ell}-m{m}-trial{trial}".encode()
    ).digest()
    rng = random.Random(int.from_bytes(seed, "big"))
    d = rng.randrange(1, R)
    Qpub = ec_mul(d, G)
    sigs = []
    for _ in range(m):
        h = rng.randrange(1, R)
        while True:
            k = rng.randrange(1, B)
            Pt = ec_mul(k, G)
            Rk = Pt[0] % R
            s = pow(k, -1, R) * (h + Rk * d) % R
            if Rk != 0 and s != 0:
                break
        sigs.append((Rk, s, h, k))
    return B, d, Qpub, sigs


def solve_centered(sigs, B: int, Qpub):
    m = len(sigs)
    n = m + 2
    a = []
    bvals = []
    for Rk, s, h, _k in sigs:
        si = pow(s, -1, R)
        a.append(Rk * si % R)
        bvals.append(h * si % R)
    C = B // 2
    W = max(1, C)
    LW = max(1, C)
    Bmat = []
    for i in range(m):
        row = [0] * n
        row[i] = R * R
        Bmat.append(row)
    Bmat.append([R * a[i] for i in range(m)] + [W, 0])
    Bmat.append([R * ((bvals[i] - C) % R) for i in range(m)] + [0, R * LW])
    red, iters = lll(Bmat)
    rLW = R * LW
    for vec in red:
        if vec[-1] == 0 or vec[-1] % rLW != 0:
            continue
        c = vec[-1] // rLW
        if c == 0 or vec[-2] % (W * c) != 0:
            continue
        d = (vec[-2] // (W * c)) % R
        if ec_mul(d, G) == Qpub:
            return d, iters
    return None, iters


def run_level(ell: int, m: int):
    recovered = 0
    iters_list = []
    for trial in range(TRIALS):
        B, d_true, Qpub, sigs = make_instance(ell, m, trial)
        d_rec, iters = solve_centered(sigs, B, Qpub)
        iters_list.append(iters)
        if d_rec is not None and d_rec == d_true and ec_mul(d_rec, G) == Qpub:
            recovered += 1
    return {
        "ell": ell,
        "m": m,
        "trials": TRIALS,
        "recovered": recovered,
        "recovery_rate": round(recovered / TRIALS, 6),
        "mean_lll_iterations": round(sum(iters_list) / TRIALS, 3),
    }


def main() -> None:
    t0 = time.time()
    assert P.bit_length() == 64 and R.bit_length() == 64
    assert (G[1] * G[1] - (G[0] ** 3 + CURVE_B)) % P == 0
    assert ec_mul(R, G) is None

    sweeps = {}
    for ell in (4, 8):
        mstar = (64 + ell - 1) // ell
        m_values = [mstar - 2, mstar - 1, mstar, mstar + 2, mstar + 4]
        rows = []
        for m in m_values:
            rows.append(run_level(ell, m))
        sweeps[str(ell)] = {
            "m_star": mstar,
            "m_values": m_values,
            "rows": rows,
        }

    unbi = run_level(0, 20)
    # Sharp transition assertions.
    for ell in (4, 8):
        rows = sweeps[str(ell)]["rows"]
        mstar = sweeps[str(ell)]["m_star"]
        for row in rows:
            if row["m"] < mstar:
                assert row["recovered"] == 0
        above2 = [row for row in rows if row["m"] == mstar + 2][0]
        above4 = [row for row in rows if row["m"] == mstar + 4][0]
        assert above2["recovery_rate"] >= 0.8
        assert above4["recovery_rate"] >= 0.8
    assert unbi["recovered"] == 0
    assert unbi["recovery_rate"] == 0.0
    total_trials = TRIALS * (2 * 5 + 1)
    assert total_trials == 165
    assert time.time() - t0 < 60.0

    result = {
        "ok": True,
        "curve_p_hex": hex(P),
        "curve_p_bits": P.bit_length(),
        "curve_b": CURVE_B,
        "curve_r_hex": hex(R),
        "curve_G_hex": [hex(G[0]), hex(G[1])],
        "leakage_levels": [4, 8],
        "threshold_formula": "m_star = ceil(64 / ell)",
        "sweeps": sweeps,
        "unbiased_ell0": unbi,
        "unbiased_ell0_all_failed": True,
        "below_threshold_zero_recovery": True,
        "above_mstar_plus2_near_full_recovery": True,
        "total_sweep_trials": total_trials,
        "total_trials_including_unbiased": total_trials + unbi["trials"],
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
