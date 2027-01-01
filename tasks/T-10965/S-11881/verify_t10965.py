#!/usr/bin/env python3
"""T-10965: p-adic r-torsion formal-group defect on four certified
non-anomalous prime-order elliptic curves, both Z/p^2 lifts.

Pure Python (stdlib + numpy for FFT) deterministic verification script.
No local execution of untrusted code; all arithmetic is exact modulo p or p^2.
"""
import json
import math
import random
import time

import numpy as np

# Deterministic curve data from TASK.md
CURVES = [
    (1009, 1, 14, 1013),
    (1511, 1, 22, 1571),
    (2003, 1, 20, 2083),
    (2503, 1, 97, 2477),
]
K_CONTROLS = 40
BASE_SEED = 20270101
LAG1_THRESHOLD = 3.0
DFT_THRESHOLD = 3.0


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
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        raise ValueError("not a quadratic residue")
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    c = pow(z, q, p)
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        x = (x * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return x


def point_count(p: int, a: int, b: int) -> int:
    total = p + 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += legendre(rhs, p)
    return total


def find_generator(p: int, a: int, b: int):
    """Affine point with smallest x>=0 and then smallest y>0."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            y = min(y, p - y)
            if y > 0:
                return (x, y)
    raise RuntimeError("no affine point found")


def add_aff(P, Q, a, mod):
    """Affine addition on y^2=x^3+a*x+b mod mod.

    Assumes the standard non-singular cases for the scalar multiples used
    here (all intermediate reductions are non-O and non-opposite); returns
    None for the identity when P == -Q.
    """
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 % mod == x2 % mod:
        if (y1 + y2) % mod == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % mod, -1, mod)) % mod
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % mod, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def mul_aff(P, n: int, a: int, mod: int):
    """MSB-first double-and-add with affine additions.

    For n <= r-1 on a lift whose reduction has prime order r, every
    intermediate scalar is in [1, n] < r, hence affine and non-singular.
    """
    if n == 0:
        return None
    R = P
    for bit in bin(n)[3:]:
        R = add_aff(R, R, a, mod)
        if bit == "1":
            R = add_aff(R, P, a, mod)
    return R


def hensel_lift(P, a: int, b: int, p: int):
    """Canonical-x Hensel lift of P=(x0,y0) to y^2=x^3+a*x+b mod p^2."""
    mod = p * p
    x0, y0 = P
    al = a % mod
    bl = b % mod
    rhs = (x0 * x0 * x0 + al * x0 + bl) % mod
    num = (rhs - y0 * y0) % mod
    if num % p != 0:
        raise AssertionError("Hensel numerator not divisible by p")
    q = (num // p) % p
    y1 = (q * pow((2 * y0) % p, -1, p)) % p
    yl = (y0 + p * y1) % mod
    if (yl * yl - (x0 * x0 * x0 + al * x0 + bl)) % mod != 0:
        raise AssertionError("Hensel lift equation failed")
    return (x0, yl)


def defect_and_lift(P, a: int, b: int, p: int, r: int):
    """Compute d = ell_r(P_std) and the corrected r-torsion lift P_hat.

    Let P_std=(x0,y_lift), Q=[r-1]P_std=(x_Q,y_Q) in E~(Z/p^2).
    Since Q reduces to -P, write x_Q=x0+p*A and y_Q=y_P mod p = -2 y0.
    The formal parameter t=-X/Y of R=Q+P is t = p*(A/(-2 y0)) mod p^2,
    so d = A * (-2 y0)^{-1} mod p.

    The correction K in E_1 has formal parameter p*r^{-1}*d; subtracting K
    from P_std via the chord through P_std and -K=(tau:1:0), tau=p*r^{-1}d,
    gives the affine point
        x_hat = x0 - 2*tau*y_lift,
        y_hat = y_lift - (3*x0^2+a)*tau   (mod p^2).
    """
    mod = p * p
    x0, y0 = P
    Pl = hensel_lift(P, a, b, p)
    Q = mul_aff(Pl, r - 1, a % mod, mod)
    if Q is None:
        raise AssertionError("unexpected identity at r-1")
    xq, yq = Q
    # Exact reduction checks: Q reduces to -P in E(F_p).
    if xq % p != x0 % p or yq % p != (-y0) % p:
        raise AssertionError("Q reduction is not -P")
    A = ((xq - x0) % mod) // p
    D = (-2 * y0) % p
    d = (A * pow(D, -1, p)) % p
    # Corrected lift P_hat = P_std - K
    tau = (p * ((d * pow(r % p, -1, p)) % p)) % mod
    Ax = (3 * x0 * x0 + (a % p)) % p
    xhat = (x0 - 2 * tau * Pl[1]) % mod
    yhat = (Pl[1] - Ax * tau) % mod
    return d, Pl, (xhat, yhat)


def centered_signed(vals, p: int):
    """Map F_p representatives to centered signed integers in [-(p-1)/2,(p-1)/2]."""
    half = (p - 1) // 2
    out = [0] * len(vals)
    for i, v in enumerate(vals):
        out[i] = v if v <= half else v - p
    return out


def lag1_circular(vals, p: int, r: int) -> float:
    """Lag-1 circular autocorrelation on Z/rZ with f(0)=0.

    vals[k] for k=1..r-1 are F_p values of an odd function.  Center to
    signed residues s_k, extend s_0=0; then sum s_k=0 and
    rho = sum_{k=0}^{r-1} s_k s_{k+1 mod r} / sum_{k=0}^{r-1} s_k^2.
    """
    s = [0] * r
    half = (p - 1) // 2
    for k in range(1, r):
        v = vals[k] if isinstance(vals, list) and len(vals) == r else vals[k - 1]
        s[k] = v if v <= half else v - p
    num = 0
    den = 0
    for k in range(r):
        num += s[k] * s[(k + 1) % r]
        den += s[k] * s[k]
    return num / den if den else 0.0


def dft_max_norm(vals, p: int, r: int) -> float:
    """M = max_{1<=xi<=r-1} |(r-1)^{-1/2} sum_{k=1}^{r-1} exp(2pi i d_k/p - 2pi i xi k/r)|."""
    arr = np.zeros(r, dtype=np.complex128)
    if isinstance(vals, list) and len(vals) == r:
        seq = vals[1:]
    else:
        seq = vals
    # A[0]=0, A[k]=exp(2*pi*i*d_k/p)
    idx = np.arange(1, r)
    arr[1:] = np.exp(2j * np.pi * np.asarray(seq, dtype=np.float64) / p)
    F = np.fft.fft(arr)
    mag = np.abs(F[1:r])
    return float(np.max(mag) / math.sqrt(r - 1))


def random_odd_function(rng, p: int, r: int):
    """Deterministic seeded random odd function f:{1..r-1}->F_p."""
    f = [0] * r
    half = (r - 1) // 2
    for k in range(1, half + 1):
        v = rng.randrange(p)
        f[k] = v
        f[r - k] = (-v) % p
    return f


def stats_against_controls(seq_vals, p: int, r: int, kind: int):
    """Compute observed lag1 and DFT M, z-scores against K_CONTROLS odd functions."""
    seed = BASE_SEED + 31 * p + 1000003 * kind
    rng = random.Random(seed)
    obs_lag1 = lag1_circular(seq_vals, p, r)
    obs_dft = dft_max_norm(seq_vals, p, r)
    ctrl_lag1 = []
    ctrl_dft = []
    for _ in range(K_CONTROLS):
        f = random_odd_function(rng, p, r)
        ctrl_lag1.append(lag1_circular(f, p, r))
        ctrl_dft.append(dft_max_norm(f, p, r))

    def z_score(obs, arr):
        n = len(arr)
        mean = sum(arr) / n
        var = sum((x - mean) ** 2 for x in arr) / (n - 1)
        sd = math.sqrt(var)
        return (obs - mean) / sd if sd > 0 else 0.0, mean, sd

    z_lag1, mean_lag1, sd_lag1 = z_score(obs_lag1, ctrl_lag1)
    z_dft, mean_dft, sd_dft = z_score(obs_dft, ctrl_dft)
    return {
        "seed": seed,
        "K": K_CONTROLS,
        "obs_lag1": obs_lag1,
        "ctrl_lag1_mean": mean_lag1,
        "ctrl_lag1_sd": sd_lag1,
        "z_lag1": z_lag1,
        "obs_dft": obs_dft,
        "ctrl_dft_mean": mean_dft,
        "ctrl_dft_sd": sd_dft,
        "z_dft": z_dft,
    }


def main():
    t_start = time.time()
    out = {
        "task": "T-10965",
        "ok": True,
        "curves": [],
        "all_z_pass": True,
        "max_abs_z": 0.0,
        "z_scores_count": 0,
        "failures": [],
    }
    all_seq_stats = []

    for (p, a, b, r) in CURVES:
        curve_rec = {
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "p_prime": is_prime(p),
            "r_prime": is_prime(r),
            "r_ne_p": r != p,
            "delta_nonzero": (4 * a**3 + 27 * b**2) % p != 0,
            "point_count": point_count(p, a, b),
        }
        if not (curve_rec["p_prime"] and curve_rec["r_prime"] and curve_rec["r_ne_p"]
                and curve_rec["delta_nonzero"] and curve_rec["point_count"] == r):
            out["ok"] = False
            out["failures"].append(f"certification failed for p={p}")
        G = find_generator(p, a, b)
        curve_rec["G"] = G
        # certify generator lies on curve and has order r in E(F_p)
        if (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p != 0:
            out["ok"] = False
            out["failures"].append(f"G not on curve p={p}")
        rG = mul_aff(G, r, a % p, p)
        curve_rec["rG_is_O"] = (rG is None)
        if rG is not None:
            out["ok"] = False
            out["failures"].append(f"[r]G != O p={p}")

        lifts_data = {}
        neg_violations = 0
        torsion_violations = 0
        affine_points_checked = 0
        zero_defects = 0
        curve_rec["lifts"] = {}

        for m in (0, 1):
            mod = p * p
            al = (a + m * p) % mod
            bl = (b + m * p) % mod
            d_arr = [0] * r
            n_checked = 0
            n_torsion_ok = 0
            n_hensel_ok = 0
            n_zero = 0
            t_lift0 = time.time()
            P = G
            for k in range(1, r):
                # P = [k]G in E(F_p)
                d, Pl, Phat = defect_and_lift(P, al, bl, p, r)
                d_arr[k] = d
                if d == 0:
                    n_zero += 1
                # independent check of Hensel lift equation again
                if (Pl[1] * Pl[1] - (Pl[0] ** 3 + al * Pl[0] + bl)) % mod != 0:
                    out["ok"] = False
                    out["failures"].append(f"Hensel failed p={p} m={m} k={k}")
                else:
                    n_hensel_ok += 1
                # check Phat lies on lifted curve and reduces to P
                if ((Phat[1] * Phat[1] - (Phat[0] ** 3 + al * Phat[0] + bl)) % mod != 0
                        or Phat[0] % p != P[0] % p or Phat[1] % p != P[1] % p):
                    out["ok"] = False
                    out["failures"].append(f"Phat curve/reduction failed p={p} m={m} k={k}")
                # verify [r]Phat = O by exact affine equality [r-1]Phat == -Phat mod p^2
                Qh = mul_aff(Phat, r - 1, al, mod)
                if Qh is not None and Qh[0] == Phat[0] % mod and (Qh[1] + Phat[1]) % mod == 0:
                    n_torsion_ok += 1
                else:
                    torsion_violations += 1
                affine_points_checked += 1
                n_checked += 1
                # advance P = [k+1]G in E(F_p)
                P = add_aff(P, G, a, p)
            # negation oddness over all k=1..r-1
            nv = 0
            for k in range(1, r):
                if d_arr[r - k] != (-d_arr[k]) % p:
                    nv += 1
            neg_violations += nv
            lifts_data[m] = d_arr
            curve_rec["lifts"][str(m)] = {
                "a_lift": al,
                "b_lift": bl,
                "points_checked": n_checked,
                "hensel_ok": n_hensel_ok,
                "torsion_ok": n_torsion_ok,
                "zero_defects": n_zero,
                "negation_violations": nv,
                "runtime_s": round(time.time() - t_lift0, 4),
            }

        # lift difference Delta_k = (d1 - d0) mod p
        delta = [0] * r
        for k in range(1, r):
            delta[k] = (lifts_data[1][k] - lifts_data[0][k]) % p
        delta_nonconstant = len({delta[k] for k in range(1, r)}) > 1
        delta_odd_viol = sum(1 for k in range(1, r) if delta[r - k] != (-delta[k]) % p)
        curve_rec["negation_violations_total"] = neg_violations
        curve_rec["torsion_violations_total"] = torsion_violations
        curve_rec["affine_points_checked"] = affine_points_checked
        curve_rec["delta_nonconstant"] = delta_nonconstant
        curve_rec["delta_value_count"] = len({delta[k] for k in range(1, r)})
        curve_rec["delta_odd_violations"] = delta_odd_viol

        if neg_violations != 0:
            out["ok"] = False
            out["failures"].append(f"negation oddness violations p={p}: {neg_violations}")
        if torsion_violations != 0:
            out["ok"] = False
            out["failures"].append(f"torsion splitting violations p={p}: {torsion_violations}")
        if not delta_nonconstant:
            out["ok"] = False
            out["failures"].append(f"Delta constant p={p}")
        if delta_odd_viol != 0:
            out["ok"] = False
            out["failures"].append(f"Delta oddness violations p={p}: {delta_odd_viol}")

        # Statistics for d^(0), d^(1), Delta on full k=1..r-1
        seq_specs = [
            ("d_lift0", lifts_data[0], 0),
            ("d_lift1", lifts_data[1], 1),
            ("Delta", delta, 2),
        ]
        curve_stats = {}
        for name, vals, kind in seq_specs:
            st = stats_against_controls(vals, p, r, kind)
            curve_stats[name] = st
            for metric_key, threshold in (("z_lag1", LAG1_THRESHOLD), ("z_dft", DFT_THRESHOLD)):
                z = st[metric_key]
                out["z_scores_count"] += 1
                out["max_abs_z"] = max(out["max_abs_z"], abs(z))
                if abs(z) > threshold:
                    out["all_z_pass"] = False
                    out["failures"].append(
                        f"z threshold failed p={p} seq={name} metric={metric_key} z={z:.6f}"
                    )
            all_seq_stats.append({
                "p": p, "sequence": name, **st
            })
        curve_rec["stats"] = curve_stats
        out["curves"].append(curve_rec)

    # cross-curve validation counts
    out["total_affine_points"] = sum(c["affine_points_checked"] for c in out["curves"])
    out["total_negation_violations"] = sum(c["negation_violations_total"] for c in out["curves"])
    out["total_torsion_violations"] = sum(c["torsion_violations_total"] for c in out["curves"])
    out["all_curves_certified"] = all(
        c["p_prime"] and c["r_prime"] and c["r_ne_p"] and c["delta_nonzero"]
        and c["point_count"] == c["r"] and c["rG_is_O"]
        for c in out["curves"]
    )
    if out["total_negation_violations"] != 0 or out["total_torsion_violations"] != 0:
        out["ok"] = False
    if out["z_scores_count"] != 24:
        out["ok"] = False
        out["failures"].append(f"expected 24 z-scores, got {out['z_scores_count']}")
    out["runtime_s"] = round(time.time() - t_start, 4)
    out["verdict"] = (
        "supports" if (out["ok"] and out["all_z_pass"]) else "refutes"
    )
    # concise per-curve z table for report
    out["z_table"] = [
        {
            "p": c["p"],
            "seq": name,
            "z_lag1": round(c["stats"][name]["z_lag1"], 4),
            "z_dft": round(c["stats"][name]["z_dft"], 4),
            "obs_lag1": round(c["stats"][name]["obs_lag1"], 6),
            "obs_dft": round(c["stats"][name]["obs_dft"], 6),
        }
        for c in out["curves"]
        for name in ("d_lift0", "d_lift1", "Delta")
    ]
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))
    return out


if __name__ == "__main__":
    main()
