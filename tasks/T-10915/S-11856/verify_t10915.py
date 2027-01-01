#!/usr/bin/env python3
"""Verifier for T-10915: 3-AP count and additive-energy pseudorandomness of
quadratic-residue x-coordinate subsets on six certified prime-order curves.

Deterministic, reproducible, English-only. Uses only exact integer arithmetic
for all curve/order/T3/E2 counts, and NumPy complex FFT only to check the
Fourier identities (with explicit tolerance checks).
"""
import json
import math
import random

import numpy as np

PRIMES = [503, 601, 701, 809, 907, 1009]
K = 40
SEED = 10915


def is_prime(n: int) -> bool:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def find_curve(p: int):
    for b in range(1, 1000):
        if (4 + 27 * b * b) % p == 0:
            continue
        count = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + x + b) % p
            if rhs == 0:
                count += 1
            elif legendre(rhs, p) == 1:
                count += 2
        if is_prime(count) and count != p:
            return b, count
    raise RuntimeError(f"no suitable curve for p={p}")


def enumerate_points(p: int, b: int):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            # deterministic square root via p % 4 == 3 shortcuts or Tonelli-Shanks
            y = tonelli_shanks(rhs, p)
            pts.append((x, y))
            pts.append((x, (-y) % p))
    return pts


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def point_to_index_map(points, r, a, p):
    # deterministically choose the lexicographically smallest non-identity point
    nonid = [pt for pt in points if pt is not None]
    P = min(nonid)
    index = {}
    cur = None
    for k in range(r):
        if cur in index:
            raise RuntimeError("generator order too small")
        index[cur] = k
        cur = ec_add(cur, P, a, p)
    if cur is not None:
        raise RuntimeError("generator order mismatch")
    if len(index) != r:
        raise RuntimeError("enumeration size mismatch")
    return P, index


def counts_from_set(S, r):
    f = np.zeros(r, dtype=np.int64)
    for k in S:
        f[k] = 1
    g = np.convolve(f, f)  # linear convolution, exact int64
    cyc = np.zeros(r, dtype=np.int64)
    cyc[:] = g[:r]
    cyc[: len(g) - r] += g[r:]
    # T3 = sum_{b in S} #{a,c in S : a+c = 2b mod r}
    T3 = 0
    for b in S:
        T3 += int(cyc[(2 * b) % r])
    E2 = int(np.sum(cyc.astype(np.int64) ** 2))
    return T3, E2, cyc


def fourier_checks(S, r, T3):
    f = np.zeros(r, dtype=np.float64)
    for k in S:
        f[k] = 1.0
    fh = np.fft.fft(f)
    max_imag = float(np.max(np.abs(fh.imag)))
    vals = []
    for xi in range(r):
        vals.append(fh[xi] * fh[xi] * fh[(-2 * xi) % r])
    fourier_T3 = float(np.real(np.sum(vals)) / r)
    err3 = abs(T3 - fourier_T3)
    # Parseval/energy Fourier check
    fourier_E2 = float(np.sum(np.abs(fh) ** 4).real / r)
    # real DFT direct check (all Fourier coefficients real because f is negation-symmetric)
    return {
        "max_imag": max_imag,
        "fourier_T3": fourier_T3,
        "fourier_T3_abs_err": err3,
        "fourier_E2": fourier_E2,
    }


def main():
    out = {
        "ok": True,
        "curves": {},
        "K": K,
        "seed": SEED,
        "z": {},
        "pooled": {},
        "thresholds": {
            "max_abs_z_p": 3.0,
            "abs_Z_pool": 2.5,
        },
    }
    identity_failures = 0
    per_curve_z = {name: [] for name in ["T3", "E2"]}
    master_rng = random.Random(SEED)
    all_controls_nonzero_sigma = True

    for p in PRIMES:
        a = 1
        b, r = find_curve(p)
        # verify nonsingularity
        if (4 * a ** 3 + 27 * b ** 2) % p == 0:
            raise RuntimeError("singular curve")
        pts = enumerate_points(p, b)
        if len(pts) != r:
            raise RuntimeError("point count mismatch")
        P, idx = point_to_index_map(pts, r, a, p)

        A = set()
        for pt in pts:
            if pt is None:
                continue
            x = pt[0]
            if pow(x, (p - 1) // 2, p) == 1:
                A.add(idx[pt])
        m = len(A)
        # negation symmetry
        neg_ok = all(((-k) % r) in A for k in A)
        if not neg_ok:
            identity_failures += 1
        T3_A, E2_A, _ = counts_from_set(A, r)
        fc = fourier_checks(A, r, T3_A)

        # tolerance checks
        if fc["max_imag"] >= 1e-9:
            identity_failures += 1
        if fc["fourier_T3_abs_err"] >= 1e-6:
            identity_failures += 1
        if abs(fc["fourier_E2"] - E2_A) >= 1e-3:
            identity_failures += 1

        # controls: K uniformly random negation-symmetric subsets of size m
        # built by sampling m/2 unordered negation pairs {k, r-k}, k=1..(r-1)/2,
        # without replacement.
        half_pairs = (r - 1) // 2
        pair_indices = list(range(1, half_pairs + 1))
        control_T3 = []
        control_E2 = []
        rng = random.Random(SEED + p)
        for _ in range(K):
            chosen = rng.sample(pair_indices, m // 2)
            S = set()
            for k in chosen:
                S.add(k % r)
                S.add((-k) % r)
            t, e, _ = counts_from_set(S, r)
            control_T3.append(t)
            control_E2.append(e)
        control_T3 = np.array(control_T3, dtype=np.float64)
        control_E2 = np.array(control_E2, dtype=np.float64)
        mu_T3 = float(np.mean(control_T3))
        sd_T3 = float(np.std(control_T3, ddof=0))
        mu_E2 = float(np.mean(control_E2))
        sd_E2 = float(np.std(control_E2, ddof=0))
        if sd_T3 == 0 or sd_E2 == 0:
            all_controls_nonzero_sigma = False
        z_T3 = (T3_A - mu_T3) / sd_T3 if sd_T3 > 0 else 0.0
        z_E2 = (E2_A - mu_E2) / sd_E2 if sd_E2 > 0 else 0.0
        per_curve_z["T3"].append(z_T3)
        per_curve_z["E2"].append(z_E2)

        out["curves"][str(p)] = {
            "a": a,
            "b": b,
            "r": r,
            "P": list(P),
            "m": m,
            "negation_symmetric": bool(neg_ok),
            "T3_A": T3_A,
            "E2_A": E2_A,
            "fourier": fc,
            "mu_T3": mu_T3,
            "sd_T3": sd_T3,
            "mu_E2": mu_E2,
            "sd_E2": sd_E2,
            "z_T3": z_T3,
            "z_E2": z_E2,
        }

    max_abs_z_T3 = max(abs(x) for x in per_curve_z["T3"])
    max_abs_z_E2 = max(abs(x) for x in per_curve_z["E2"])
    Z_pool_T3 = sum(per_curve_z["T3"]) / math.sqrt(len(PRIMES))
    Z_pool_E2 = sum(per_curve_z["E2"]) / math.sqrt(len(PRIMES))
    out["z"] = {
        "max_abs_z_T3": max_abs_z_T3,
        "max_abs_z_E2": max_abs_z_E2,
    }
    out["pooled"] = {
        "Z_pool_T3": Z_pool_T3,
        "Z_pool_E2": Z_pool_E2,
    }
    identity_ok = identity_failures == 0
    thresholds_ok = (
        max_abs_z_T3 <= 3.0
        and max_abs_z_E2 <= 3.0
        and abs(Z_pool_T3) <= 2.5
        and abs(Z_pool_E2) <= 2.5
        and all_controls_nonzero_sigma
    )
    out["identity_failures"] = identity_failures
    out["identity_ok"] = bool(identity_ok)
    out["thresholds_ok"] = bool(thresholds_ok)
    out["supports"] = bool(identity_ok and thresholds_ok)
    assert out["identity_ok"], "identity check failed"
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "identity_ok": out["identity_ok"],
        "identity_failures": out["identity_failures"],
        "thresholds_ok": out["thresholds_ok"],
        "supports": out["supports"],
    }, sort_keys=True))
    # write full detail for local inspection
    with open("verify_t10915_detail.json", "w") as fh:
        json.dump(out, fh, indent=2, sort_keys=True)


if __name__ == "__main__":
    main()
