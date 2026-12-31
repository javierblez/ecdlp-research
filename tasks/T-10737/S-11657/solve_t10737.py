#!/usr/bin/env python3
"""T-10737: Spectral expansion and 4th-moment return energy of
multiplicative-window Cayley graphs on prime-order E(F_p).

Pure deterministic computation. Uses numpy only for the FFT/DFT spectrum;
all additive energies E2 are computed exactly with integer pair-counts.
"""
import json
import math
import random
import numpy as np

SEED_BASE = 10737
M_CONTROLS = 60
CURVES = [
    (509, 1, 17, 503, 2, 63),
    (641, 3, 7, 683, 3, 80),
    (769, 1, 1, 809, 11, 96),
    (887, 2, 4, 907, 5, 110),
    (1021, 1, 6, 991, 10, 127),
    (1277, 1, 8, 1319, 2, 159),
]


def is_prime(n):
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


def mul_order(g, p):
    x = 1
    for k in range(1, p):
        x = x * g % p
        if x == 1:
            return k
    raise RuntimeError("order not found")


def curve_points(p, a, b):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
    return pts


def point_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def set_stats(vals, N):
    """Return spectral/energy invariants for symmetric S subset Z/NZ.

    vals: sorted list of distinct residues in S.
    """
    d = len(vals)
    # Exact symmetry check
    vset = set(vals)
    assert all((N - s) % N in vset for s in vset)
    # DFT: hat(k) = sum_{s in S} exp(2*pi*i*k*s/N), real because S=-S
    f = np.zeros(N, dtype=np.float64)
    f[vals] = 1.0
    F = np.fft.fft(f)
    hat = F[1:].real.copy()
    max_imag = float(np.max(np.abs(F[1:].imag))) if N > 1 else 0.0
    lam2 = float(np.max(np.abs(hat))) / d
    sum_sq = float(np.sum(hat ** 2))
    # Exact E2 by integer pair-count convolution
    r = np.zeros(N, dtype=np.int64)
    for i in vals:
        for j in vals:
            r[(i + j) % N] += 1
    E2 = int(np.sum(r * r))
    # mu4 per task definition: (N d^4)^-1 sum_{k=1}^{N-1} hat(k)^4
    mu4_spec = float(np.sum(hat ** 4)) / (N * d ** 4)
    # Correct exact Parseval identity implied by the stated definitions:
    # mu4 = E2/d^4 - 1/N  (equivalently (N*E2 - d^4)/(N*d^4))
    mu4_exact = E2 / (d ** 4) - 1.0 / N
    # Literal form printed in the task statement (E2/(N d^4) - 1/N)
    mu4_literal = E2 / (N * d ** 4) - 1.0 / N
    parseval_sq_err = abs(sum_sq - d * (N - d))
    parseval_mu4_err = abs(mu4_spec - mu4_exact)
    literal_err = abs(mu4_spec - mu4_literal)
    return {
        "d": d,
        "lambda2": lam2,
        "mu4": mu4_spec,
        "mu4_exact_card": mu4_exact,
        "mu4_literal_task_form": mu4_literal,
        "E2": E2,
        "sum_hat_sq": sum_sq,
        "parseval_sq_err": parseval_sq_err,
        "parseval_mu4_err": parseval_mu4_err,
        "literal_mu4_err": literal_err,
        "max_abs_imag": max_imag,
    }


def main():
    N_curves = len(CURVES)
    rows = []
    z_lam, z_mu = [], []
    max_sq_err = 0.0
    max_mu_err = 0.0
    max_imag = 0.0
    certs_ok = True
    for ci, (p, a, b, N, g, L) in enumerate(CURVES):
        p_prime = is_prime(p)
        N_prime = is_prime(N) and N != p
        ordg = mul_order(g, p)
        g_prim = (ordg == p - 1)
        pts = curve_points(p, a, b)
        count_ok = (len(pts) + 1 == N)  # affine points plus point at infinity
        certs_ok = certs_ok and p_prime and N_prime and g_prim and count_ok

        # Pick any nonzero point; N prime => it generates E(F_p)
        G = pts[0]
        dlog = {None: 0}
        cur = None
        for k in range(1, N):
            cur = point_add(cur, G, p, a)
            dlog[cur] = k
        assert len(dlog) == N

        # Multiplicative window {g^0,...,g^{L-1}} mod p
        win = set()
        v = 1
        for _ in range(L):
            win.add(v)
            v = v * g % p
        S = sorted({dlog[P] for P in pts if P[0] in win})
        st = set_stats(S, N)
        assert st["d"] % 2 == 0
        assert len(S) == st["d"]

        # Matched symmetric random controls: sample d/2 inverse pairs without replacement
        rng = random.Random(SEED_BASE + ci)
        pairs = [(u, N - u) for u in range(1, (N - 1) // 2 + 1)]
        c_lam, c_mu = [], []
        for _ in range(M_CONTROLS):
            sel = rng.sample(pairs, st["d"] // 2)
            vals = sorted(x for pr in sel for x in pr)
            cs = set_stats(vals, N)
            c_lam.append(cs["lambda2"])
            c_mu.append(cs["mu4"])
            max_sq_err = max(max_sq_err, cs["parseval_sq_err"])
            max_mu_err = max(max_mu_err, cs["parseval_mu4_err"])
            max_imag = max(max_imag, cs["max_abs_imag"])
        max_sq_err = max(max_sq_err, st["parseval_sq_err"])
        max_mu_err = max(max_mu_err, st["parseval_mu4_err"])
        max_imag = max(max_imag, st["max_abs_imag"])

        def zscore(val, arr):
            m = sum(arr) / len(arr)
            var = sum((x - m) ** 2 for x in arr) / (len(arr) - 1)  # ddof=1
            sd = math.sqrt(var)
            return (val - m) / sd, m, sd

        zl, ml, sdl = zscore(st["lambda2"], c_lam)
        zm, mm, sdm = zscore(st["mu4"], c_mu)
        z_lam.append(zl)
        z_mu.append(zm)
        rows.append({
            "p": p, "a": a, "b": b, "N": N, "g": g, "L": L,
            "certified": bool(p_prime and N_prime and g_prim and count_ok),
            "ord_g": ordg,
            "d": st["d"],
            "E2": st["E2"],
            "lambda2_mult": st["lambda2"],
            "lambda2_ctrl_mean": ml,
            "lambda2_ctrl_sd": sdl,
            "z_lambda2": zl,
            "mu4_mult": st["mu4"],
            "mu4_ctrl_mean": mm,
            "mu4_ctrl_sd": sdm,
            "z_mu4": zm,
            "parseval_sq_err": st["parseval_sq_err"],
            "parseval_mu4_err": st["parseval_mu4_err"],
            "literal_mu4_task_err": st["literal_mu4_err"],
        })

    Z_lam = sum(z_lam) / math.sqrt(N_curves)
    Z_mu = sum(z_mu) / math.sqrt(N_curves)
    max_abs_z = max(max(abs(z) for z in z_lam), max(abs(z) for z in z_mu))
    threshold_ok = (max_abs_z <= 3.0 and abs(Z_lam) <= 2.5 and abs(Z_mu) <= 2.5)
    identities_ok = (max_sq_err < 1e-9 and max_mu_err < 1e-9)
    verdict = "supports" if (certs_ok and identities_ok and threshold_ok) else "refutes"

    out = {
        "ok": bool(certs_ok and identities_ok and threshold_ok),
        "verdict": verdict,
        "M_controls": M_CONTROLS,
        "seed_base": SEED_BASE,
        "max_abs_z": max_abs_z,
        "Z_pool_lambda2": Z_lam,
        "Z_pool_mu4": Z_mu,
        "max_parseval_sq_err": max_sq_err,
        "max_parseval_mu4_err": max_mu_err,
        "max_abs_imag_fft": max_imag,
        "curves": rows,
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
