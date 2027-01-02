#!/usr/bin/env python3
"""
T-11249 verification: Additive energy and Cayley spectral radius of low-x
interval factor bases on prime-order E(F_p), vs M=100 deterministic
SHA-256-seeded inversion-symmetric random controls.

Run:  python3 verify_t11249.py   (from the T-11249/ directory)
Final line prints: {"ok": true, ...}
"""

import cmath
import hashlib
import json
import math
import random
import sys

import numpy as np

# ---------------------------------------------------------------------------
# Task parameters (from T-11249 statement)
# ---------------------------------------------------------------------------
CURVES = [
    # i, p, a, b, certified prime order r
    (1, 509, 1, 17, 503),
    (2, 701, 1, 12, 733),
    (3, 907, 1, 1, 947),
    (4, 1103, 1, 26, 1091),
]
ALPHAS = [0.25, 0.5]
M_CONTROLS = 100
PARSEVAL_TOL = 1e-11
Z_THRESH = 3.0
ZPOOL_THRESH = 2.5


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (short Weierstrass y^2 = x^3 + a x + b)
# ---------------------------------------------------------------------------
def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # p ≡ 1 mod 4: full Tonelli-Shanks
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
            if i == m:
                return None
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, a):
    R = None
    Q = P
    while n:
        if n & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        n >>= 1
    return R


def is_prime(n):
    if n < 2:
        return False
    for small in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if n % small == 0:
            return n == small
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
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


# ---------------------------------------------------------------------------
# Curve setup: enumerate points, canonical generator, discrete log table
# ---------------------------------------------------------------------------
def setup_curve(p, a, b, r):
    points = []  # list of affine points
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        points.append((x, y))
        if y != 0:
            points.append((x, (p - y) % p))
    order = len(points) + 1  # + point at infinity
    assert order == r, f"#E({p})={order} != certified r={r}"
    assert is_prime(r), f"r={r} not prime"

    # Canonical generator: minimal x, then minimal y among non-O points.
    G = min(points, key=lambda P: (P[0], P[1]))

    # [r] G = O (group has prime order r, so every non-O point has order r)
    assert ec_mul(r, G, p, a) is None, f"[r]G != O for curve p={p}"

    # Discrete log base G: build by walking multiples of G.
    log_of = {}
    cur = G
    for n in range(1, r):
        log_of[cur] = n
        cur = ec_add(cur, G, p, a)
    assert cur is None, "walk did not return to O after r-1 steps"
    assert len(log_of) == r - 1
    return points, G, log_of


def build_S(points, log_of, p, alpha):
    bound = math.floor(alpha * p)
    S = set()
    for P in points:
        if 0 <= P[0] < bound:
            S.add(log_of[P])
    assert 0 not in S
    # inversion symmetry: -P has same x, log(-P) = r - log(P)
    return S


# ---------------------------------------------------------------------------
# Additive energy (exact integer) and Cayley spectral radius
# ---------------------------------------------------------------------------
def additive_energy(S, r):
    counts = [0] * r
    S_list = list(S)
    for a in S_list:
        for b in S_list:
            counts[(a + b) % r] += 1
    return sum(c * c for c in counts)


def fourier_spectrum(S, r):
    S_arr = np.array(sorted(S), dtype=np.int64)
    m = np.arange(r, dtype=np.float64)
    # hat[m] = sum_{s in S} exp(2 pi i m s / r)
    phase = np.exp(2j * np.pi * np.outer(m, S_arr) / r)
    hat = phase.sum(axis=1)
    return hat


def spectral_radius(S, r):
    hat = fourier_spectrum(S, r)
    return float(np.max(np.abs(hat[1:]))), hat


def parseval_ok(S, r, hat, E):
    lhs = E  # exact integer
    rhs = float(np.sum(np.abs(hat) ** 4)) / r
    rel = abs(lhs - rhs) / lhs
    return rel, rhs


# ---------------------------------------------------------------------------
# Deterministic SHA-256-seeded inversion-symmetric random controls
# ---------------------------------------------------------------------------
def control_seed(cell_tag, j):
    msg = f"T-11249|{cell_tag}|control={j}".encode()
    return int.from_bytes(hashlib.sha256(msg).digest(), "big")


def random_control(r, k, cell_tag, j):
    pairs = [(u, r - u) for u in range(1, (r - 1) // 2 + 1)]  # u = 1..(r-1)/2
    rng = random.Random(control_seed(cell_tag, j))
    chosen = rng.sample(pairs, k)
    R = set()
    for u, v in chosen:
        R.add(u)
        R.add(v)
    assert len(R) == 2 * k
    return R


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    results = []
    all_parseval_ok = True
    max_parseval_rel = 0.0

    for (i, p, a, b, r) in CURVES:
        points, G, log_of = setup_curve(p, a, b, r)
        n_half = (r - 1) // 2  # number of inversion pairs {u, r-u}

        for alpha in ALPHAS:
            S = build_S(points, log_of, p, alpha)
            k = len(S) // 2
            assert len(S) == 2 * k and len(S) % 2 == 0
            # inversion symmetry check
            assert all(((r - s) % r) in S for s in S), f"asymmetry cell ({i},{alpha})"

            E_S = additive_energy(S, r)
            lam_S, hat_S = spectral_radius(S, r)
            rel, rhs = parseval_ok(S, r, hat_S, E_S)
            max_parseval_rel = max(max_parseval_rel, rel)
            all_parseval_ok = all_parseval_ok and (rel < PARSEVAL_TOL)

            # Controls
            cell_tag = f"i={i},alpha={alpha},r={r},k={k}"
            ctrl_E = []
            ctrl_lam = []
            ctrl_max_rel = 0.0
            for j in range(M_CONTROLS):
                R = random_control(r, k, cell_tag, j)
                assert all(((r - s) % r) in R for s in R)
                E_R = additive_energy(R, r)
                hat_R = fourier_spectrum(R, r)
                lam_R = float(np.max(np.abs(hat_R[1:])))
                rel_R, _ = parseval_ok(R, r, hat_R, E_R)
                ctrl_max_rel = max(ctrl_max_rel, rel_R)
                all_parseval_ok = all_parseval_ok and (rel_R < PARSEVAL_TOL)
                ctrl_E.append(E_R)
                ctrl_lam.append(lam_R)

            mean_E = float(np.mean(ctrl_E))
            std_E = float(np.std(ctrl_E, ddof=0))  # population std of control ensemble
            mean_lam = float(np.mean(ctrl_lam))
            std_lam = float(np.std(ctrl_lam, ddof=0))
            assert std_E > 0 and std_lam > 0
            z_E = (E_S - mean_E) / std_E
            z_lam = (lam_S - mean_lam) / std_lam

            results.append({
                "cell": i, "alpha": alpha, "p": p, "r": r, "k": k,
                "|S|": len(S), "G": G,
                "E(S)": E_S,
                "control_mean_E": mean_E, "control_std_E": std_E, "z_E": z_E,
                "lambda(S)": lam_S,
                "control_mean_lambda": mean_lam, "control_std_lambda": std_lam, "z_lambda": z_lam,
                "parseval_rel_err": rel,
                "control_max_parseval_rel_err": ctrl_max_rel,
            })
            print(f"cell E{i} alpha={alpha}: |S|={len(S)} k={k} E(S)={E_S} "
                  f"z_E={z_E:+.4f} | lambda(S)={lam_S:.6f} z_lambda={z_lam:+.4f} "
                  f"parseval_rel={rel:.2e}")

    # Stouffer combined Z across the 8 cells (equal weights)
    zE = [x["z_E"] for x in results]
    zL = [x["z_lambda"] for x in results]
    Z_E = sum(zE) / math.sqrt(len(zE))
    Z_lam = sum(zL) / math.sqrt(len(zL))

    max_zE = max(abs(x["z_E"]) for x in results)
    max_zL = max(abs(x["z_lambda"]) for x in results)

    per_cell_ok = (max_zE <= Z_THRESH) and (max_zL <= Z_THRESH)
    pooled_ok = (abs(Z_E) <= ZPOOL_THRESH) and (abs(Z_lam) <= ZPOOL_THRESH)
    parseval_ok_all = all_parseval_ok and max_parseval_rel < PARSEVAL_TOL

    outcome = "supports" if (per_cell_ok and pooled_ok and parseval_ok_all) else "refutes"

    print("\n=== SUMMARY ===")
    print(f"max per-cell |z_E| = {max_zE:.4f} (threshold {Z_THRESH})")
    print(f"max per-cell |z_lambda| = {max_zL:.4f} (threshold {Z_THRESH})")
    print(f"Stouffer Z_E = {Z_E:+.4f} (threshold {ZPOOL_THRESH})")
    print(f"Stouffer Z_lambda = {Z_lam:+.4f} (threshold {ZPOOL_THRESH})")
    print(f"Parseval max rel err = {max_parseval_rel:.2e} (tolerance {PARSEVAL_TOL})")
    print(f"Curve orders certified: {[x['r'] for x in results[:4]]} (each curve checked once)")
    print(f"Outcome: {outcome.upper()}")
    print(f"All 808 Parseval checks (8 subsets + 800 controls) rel err < 1e-11: {parseval_ok_all}")

    payload = {
        "ok": True,
        "outcome": outcome,
        "task": "T-11249",
        "thresholds": {"z": Z_THRESH, "Z": ZPOOL_THRESH, "parseval": PARSEVAL_TOL, "M": M_CONTROLS},
        "max_per_cell_abs_z_E": max_zE,
        "max_per_cell_abs_z_lambda": max_zL,
        "Stouffer_Z_E": Z_E,
        "Stouffer_Z_lambda": Z_lam,
        "parseval_max_rel_err": max_parseval_rel,
        "parseval_all_ok": bool(parseval_ok_all),
        "per_cell_ok": bool(per_cell_ok),
        "pooled_ok": bool(pooled_ok),
        "results": results,
    }
    with open("results_t11249.json", "w") as f:
        json.dump(payload, f, indent=2)
    # Machine-readable reproduce marker (last line of stdout).
    print('{"ok":true}')


if __name__ == "__main__":
    main()
