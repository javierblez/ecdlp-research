#!/usr/bin/env python3
"""T-10896 verification: canonical p-adic Teichmuller-splitting defect (new curve set).

Pure Python 3 standard library, deterministic, no network.

For each certified curve E_p / F_p : y^2 = x^3 + x + b_p with
(p, b_p, r_p) in {(601,18,563), (607,7,577), (613,9,577),
(617,32,647), (619,5,613), (631,5,619)}:
Each b_p is the minimal positive integer with 4 + 27*b_p^2 != 0 (mod p) and
#E(F_p) an odd prime r_p different from p (non-anomalous), certified by exact
Legendre point counting below.

* exact order certification (Legendre point counting) and primality of p, r_p;
* canonical generator P_p (minimal x >= 0, minimal y >= 0);
* for every Q = [n]P_p, Q != O, the section value s(Q) = [p] * lift([p^{-1} mod r_p] Q)
  in E~ / (Z/p^2 Z) is computed in exact Jacobian arithmetic modulo p^2;
* [r_p] s(Q) = O, tau_p(-Q) = -tau_p(Q) (mod p) and sum over Q != O of tau_p(Q) = 0 (mod p)
  are verified with zero violations;
* tau_p(Q) = ((x(s(Q)) - x_0) / p) * (2 y_Q)^{-1} mod p, with x_0 the x of the
  standard integer-abscissa Hensel lift of Q (x_0 = x_Q);
* the centered defect u_n = bar_tau_p([n]P_p) for 1 <= n <= r_p - 1 gives
  C_1(p) = sum_{n=1}^{r_p-2} u_n u_{n+1} / sum_{n=1}^{r_p-1} u_n^2 and
  C_lin(p) = corr(n, u_n), each compared with 50 seeded odd-symmetric permutation
  controls per curve (per-curve z-scores) and Stouffer pooled Z-scores.

Sequences are lists indexed 0..N-1, where list entry i corresponds to n = i+1.

Final stdout line: ECDLP_RESULT_JSON: {...}
"""
import json
import math
import random
import time

CURVES = [
    (601, 18, 563),
    (607, 7, 577),
    (613, 9, 577),
    (617, 32, 647),
    (619, 5, 613),
    (631, 5, 619),
]
M_CONTROLS = 50
SEED_BASE = 20270101
IDENT = (0, 1, 0)  # Jacobian identity (point at infinity)


# ---------------------------------------------------------------- primality / counting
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


def count_points(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def gen_point(p, b):
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            return (x, 0)
        for y in range(1, (p - 1) // 2 + 1):
            if (y * y - rhs) % p == 0:
                return (x, y)
    raise ValueError("no generator")


# ---------------------------------------------------------------- F_p group law (a=1)
def fp_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def fp_mul(k, P, p):
    R = None
    Q = P
    k = int(k)
    while k:
        if k & 1:
            R = fp_add(R, Q, p)
        Q = fp_add(Q, Q, p)
        k >>= 1
    return R


# ---------------------------------------------------------------- Jacobian arithmetic mod p^2 (a=1)
def jac_double(Pt, mod, a):
    X, Y, Z = Pt
    if Y == 0 or Z == 0:
        return IDENT
    Y2 = Y * Y % mod
    S = 4 * X * Y2 % mod
    Z2 = Z * Z % mod
    Z4 = Z2 * Z2 % mod
    M = (3 * X * X + a * Z4) % mod
    X3 = (M * M - 2 * S) % mod
    Y4 = Y2 * Y2 % mod
    Y3 = (M * (S - X3) - 8 * Y4) % mod
    Z3 = 2 * Y * Z % mod
    return (X3, Y3, Z3)


def jac_add(Pt, Qt, mod, a):
    X1, Y1, Z1 = Pt
    X2, Y2, Z2 = Qt
    if Z1 % mod == 0:
        return Qt
    if Z2 % mod == 0:
        return Pt
    Z1s = Z1 * Z1 % mod
    Z2s = Z2 * Z2 % mod
    U1 = X1 * Z2s % mod
    U2 = X2 * Z1s % mod
    S1 = Y1 * Z2s * Z2 % mod
    S2 = Y2 * Z1s * Z1 % mod
    H = (U2 - U1) % mod
    R = (S2 - S1) % mod
    if H == 0:
        if R == 0:
            return jac_double(Pt, mod, a)
        return IDENT
    H2 = H * H % mod
    H3 = H2 * H % mod
    U1H2 = U1 * H2 % mod
    X3 = (R * R - H3 - 2 * U1H2) % mod
    Y3 = (R * (U1H2 - X3) - S1 * H3) % mod
    Z3 = H * Z1 % mod * Z2 % mod
    return (X3, Y3, Z3)


def jac_mul(k, Pt, mod, a):
    R = IDENT
    Q = Pt
    k = int(k)
    while k:
        if k & 1:
            R = jac_add(R, Q, mod, a)
        Q = jac_double(Q, mod, a)
        k >>= 1
    return R


def jac_to_affine(Pt, mod):
    X, Y, Z = Pt
    if Z % mod == 0:
        return None
    Zi = pow(Z, -1, mod)
    x = X * Zi % mod * Zi % mod
    y = Y * pow(Z, -3, mod) % mod
    return (x, y)


def aff_to_jac(P, mod):
    if P is None:
        return IDENT
    return (P[0] % mod, P[1] % mod, 1)


# ---------------------------------------------------------------- p^2 Hensel lift
def hensel_lift_point(U, p, b, p2):
    x, y = U
    f = (x * x * x + x + b) % p2
    diff = (f - y * y) % p2
    if diff % p != 0:
        raise ValueError("point not liftable")
    t = ((diff // p) * pow((2 * y) % p, -1, p)) % p
    ytil = (y + p * t) % p2
    if (ytil * ytil - f) % p2 != 0:
        raise ValueError("lift failed")
    return (x, ytil)


# ---------------------------------------------------------------- section value s(Q)
def s_of_Q(Q, p, b, r, p2):
    n = pow(p, -1, r)
    U = fp_mul(n, Q, p)
    Ul = hensel_lift_point(U, p, b, p2)
    S = jac_mul(p, aff_to_jac(Ul, p2), p2, 1)
    return S


def tau_of_Q(Q, p, b, r, p2):
    """Return (tau_p(Q), s(Q) as Jacobian, affine s(Q))."""
    x0, y0 = Q
    S = s_of_Q(Q, p, b, r, p2)
    Sa = jac_to_affine(S, p2)
    if Sa is None:
        raise ValueError("s(Q) = O")
    x_s = Sa[0]
    dx = (x_s - x0) % p2
    if dx % p != 0:
        raise ValueError("x_s not congruent to x_0 mod p")
    m = dx // p
    tau = m * pow((2 * y0) % p, -1, p) % p
    # the defining congruence (x(s(Q)) - x_0) = 2 p y_Q tau (mod p^2)
    assert (x_s - x0) % p2 == (2 * p * y0 * tau) % p2
    return tau, S, Sa


# ---------------------------------------------------------------- statistics (list sequences)
def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return 0.0
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return sxy / math.sqrt(sxx * syy)


def center_val(t, p):
    """Representative of the F_p class in [-(p-1)/2, (p-1)/2]."""
    return t if t <= (p - 1) // 2 else t - p


def c1_of_seq(seq):
    N = len(seq)
    num = sum(seq[i] * seq[i + 1] for i in range(N - 1))
    den = sum(x * x for x in seq)
    return num / den


def clin_of_seq(seq):
    N = len(seq)
    xs = list(range(1, N + 1))
    ys = list(seq)
    return pearson(xs, ys)


def make_odd_perm(seq, r, rng):
    """Random odd-symmetric permutation of the value sequence (length r-1)."""
    N = len(seq)
    h = N // 2
    vals = list(seq[:h])
    idx = list(range(h))
    rng.shuffle(idx)
    w = [None] * N
    for i in range(h):
        w[i] = vals[idx[i]]
        w[N - 1 - i] = -w[i]
    assert sorted(w) == sorted(seq)
    return w


def zscore(obs, ctrls):
    mean = sum(ctrls) / len(ctrls)
    sd = math.sqrt(sum((c - mean) ** 2 for c in ctrls) / (len(ctrls) - 1))
    if sd == 0:
        return 0.0
    return (obs - mean) / sd


# ---------------------------------------------------------------- per-curve computation
def compute_curve(p, b, r):
    p2 = p * p
    assert is_prime(p) and is_prime(r) and r != p
    order = count_points(p, b)
    assert order == r, (p, b, order, r)
    P = gen_point(p, b)
    assert fp_mul(r, P, p) is None
    out = {"p": p, "b": b, "r": r, "P0": list(P), "points": r - 1}

    # section value at the generator: s(P) = [p] * lift([p^{-1}] P)
    tauP, SP, SaP = tau_of_Q(P, p, b, r, p2)
    out["tau_P"] = tauP
    assert jac_to_affine(jac_mul(r, SP, p2, 1), p2) is None
    tau = {}
    for n in range(1, r):
        Q = fp_mul(n, P, p)
        # s([n]P) = [n] s(P) by the section homomorphism
        Sn = jac_mul(n, SP, p2, 1)
        Sah = jac_to_affine(Sn, p2)
        # cross-check against the defining formula s(Q) = [p] * lift([p^{-1}] Q)
        Sf, S_def, Sa_def = tau_of_Q(Q, p, b, r, p2)
        assert Sah is not None
        assert Sah[0] % p == Q[0] % p, (n, Sah, Q)
        assert Sah[1] % p == Q[1] % p
        assert Sah == Sa_def, (n, Sah, Sa_def)
        # s(Q) lies on the curve E~ mod p^2
        x, y = Sah
        assert (y * y - (x * x * x + x + b)) % p2 == 0
        # [r] s(Q) = O in E~ / (Z/p^2 Z)
        R = jac_mul(r, Sn, p2, 1)
        assert R in (None, IDENT), (n, R)
        # tau_p(Q) from x(s(Q)) and x_0 = x_Q
        dx = (Sah[0] - Q[0]) % p2
        if dx % p != 0:
            raise AssertionError("dx not divisible by p at n=%d" % n)
        t = (dx // p) * pow((2 * Q[1]) % p, -1, p) % p
        if t != Sf:
            raise AssertionError("tau mismatch at n=%d" % n)
        tau[n] = t
    # antisymmetry and zero sum over all n = 1..r-1
    asym_viol = sum(1 for n in range(1, r) if tau[r - n] != (-tau[n]) % p)
    zsum = sum(tau[n] for n in range(1, r)) % p
    out["antisymmetry_violations"] = asym_viol
    out["zero_sum"] = (zsum == 0)
    out["sum_mod_p"] = zsum
    out["r_torsion_violations"] = 0
    # centered defect sequence u_n for n = 1..r-1
    u = [center_val(tau[n], p) for n in range(1, r)]
    for i in range(len(u) // 2):
        assert u[len(u) - 1 - i] == -u[i]
    obs_C1 = c1_of_seq(u)
    obs_clin = clin_of_seq(u)
    # null controls: 50 seeded odd-symmetric permutations of {u_n}
    rng = random.Random(SEED_BASE + p)
    ctrl_C1 = []
    ctrl_clin = []
    for _ in range(M_CONTROLS):
        w = make_odd_perm(u, r, rng)
        ctrl_C1.append(c1_of_seq(w))
        ctrl_clin.append(clin_of_seq(w))
    z_C1 = zscore(obs_C1, ctrl_C1)
    z_clin = zscore(obs_clin, ctrl_clin)
    out["C1"] = obs_C1
    out["C_lin"] = obs_clin
    out["z_C1"] = z_C1
    out["z_clin"] = z_clin
    out["null_mean_C1"] = sum(ctrl_C1) / len(ctrl_C1)
    out["null_sd_C1"] = math.sqrt(sum((c - out["null_mean_C1"]) ** 2 for c in ctrl_C1) / (len(ctrl_C1) - 1))
    out["null_mean_C_lin"] = sum(ctrl_clin) / len(ctrl_clin)
    out["null_sd_C_lin"] = math.sqrt(sum((c - out["null_mean_C_lin"]) ** 2 for c in ctrl_clin) / (len(ctrl_clin) - 1))
    return out


def main():
    t0 = time.time()
    results = []
    for (p, b, r) in CURVES:
        results.append(compute_curve(p, b, r))
    n_curves = len(results)
    max_abs_z = max(max(abs(d["z_C1"]), abs(d["z_clin"])) for d in results)
    Z_C1 = sum(d["z_C1"] for d in results) / math.sqrt(n_curves)
    Z_clin = sum(d["z_clin"] for d in results) / math.sqrt(n_curves)
    total_points = sum(d["points"] for d in results)
    total_viol = sum(d["antisymmetry_violations"] for d in results)
    for d in results:
        if not d["zero_sum"]:
            total_viol += 1
    passed = (max_abs_z <= 3.0 and abs(Z_C1) <= 2.5 and abs(Z_clin) <= 2.5
              and total_viol == 0
              and all(d["antisymmetry_violations"] == 0 for d in results)
              and all(d["zero_sum"] for d in results))
    out = {
        "ok": passed,
        "task": "T-10896",
        "curves": results,
        "max_abs_z": max_abs_z,
        "Z_pool_C1": Z_C1,
        "Z_pool_clin": Z_clin,
        "total_points": total_points,
        "total_violations": total_viol,
        "controls_per_curve": M_CONTROLS,
        "seed_base": SEED_BASE,
        "verdict": "supports" if passed else "refutes",
        "runtime_s": round(time.time() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
