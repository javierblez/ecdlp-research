#!/usr/bin/env python3
"""
Pure-stdlib independent verifier for T-2099:
  Richards-vs-logistic completion phase shape for shared-table DP-rho
  across k in {24, 28, 32}, J in {1, 4, 16}, T in {1, 4, 8, 16},
  u in {1/16, 1/4, 1/2, 1, 2, 4}, 25 certified non-special curves/k, 80 seeds/curve/cell.
"""
import base64
import bisect
import hashlib
import json
import lzma
import math
import random
import statistics
import struct
import sys
import time
from collections import defaultdict
from pathlib import Path

BASE = Path(__file__).resolve().parent
M64 = (1 << 64) - 1
M32 = (1 << 32) - 1
XS = [-4.0, -2.0, -1.0, 0.0, 1.0, 2.0]
US = [0.0625, 0.25, 0.5, 1.0, 2.0, 4.0]
OFFS = [-4, -2, -1, 0, 1, 2]
KS = [24, 28, 32]
JS = [1, 4, 16]
TS = [1, 4, 8, 16]
N_CURVES = 25
N_SEEDS = 80


# --- Deterministic primality & EC arithmetic ---

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(P, k: int, a: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


# --- SplitMix64 & pure-Python reference DP-rho for live audit ---

def sm64_mix(x: int) -> int:
    x = ((x ^ (x >> 30)) * 0xbf58476d1ce4e5b9) & M64
    x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & M64
    return (x ^ (x >> 31)) & M64


def make_seed(k: int, cid: int, J: int, T: int, ui: int, seed: int) -> int:
    h = 0x543230393947454D
    h = sm64_mix(h ^ k)
    h = sm64_mix(h ^ ((cid * 0x9e3779b97f4a7c15) & M64))
    h = sm64_mix(h ^ ((J * 0xbf58476d1ce4e5b9) & M64))
    h = sm64_mix(h ^ ((T * 0x94d049bb133111eb) & M64))
    h = sm64_mix(h ^ ((ui * 0x517cc1b727220a95) & M64))
    h = sm64_mix(h ^ seed)
    return h


def expected_secret_n(k: int, cid: int, J: int, T: int, ui: int, seed: int, r: int) -> int:
    st = (make_seed(k, cid, J, T, ui, seed) + 0x9e3779b97f4a7c15) & M64
    return 1 + (sm64_mix(st) % (r - 1))


def run_reference_dp_rho(curve, k: int, cid: int, J: int, T: int, ui: int, seed: int):
    p, a, _b, r, P = curve
    st = make_seed(k, cid, J, T, ui, seed)

    def nxt():
        nonlocal st
        st = (st + 0x9e3779b97f4a7c15) & M64
        return sm64_mix(st)

    secret_n = 1 + (nxt() % (r - 1))
    Q = ec_mul(P, secret_n, a, p)
    M = []
    for _ in range(64):
        while True:
            aa = nxt() % r
            bb = nxt() % r
            pt = ec_add(ec_mul(P, aa, a, p), ec_mul(Q, bb, a, p), a, p)
            if pt is not None:
                M.append((pt, aa, bb))
                break

    def spawn():
        while True:
            aa = nxt() % r
            bb = nxt() % r
            pt = ec_add(ec_mul(P, aa, a, p), ec_mul(Q, bb, a, p), a, p)
            if pt is not None:
                return [pt, aa, bb, 0]

    walkers = [spawn() for _ in range(J)]
    dpbits = k // 2 + OFFS[ui]
    dpmask = (1 << dpbits) - 1
    timeout_limit = T << dpbits
    cap_B = int(round(20.0 * math.sqrt(math.pi * r / 2.0)))
    dp = {}
    steps = 0
    timeouts = 0
    w = 0
    while steps < cap_B:
        pt, aa, bb, since = walkers[w]
        m = (((pt[0] * 0x9E3779B1) & M32) >> 26) & 63
        Mpt, Ma, Mb = M[m]
        npt = ec_add(pt, Mpt, a, p)
        aa = (aa + Ma) % r
        bb = (bb + Mb) % r
        steps += 1
        since += 1
        if npt is None:
            walkers[w] = spawn()
        else:
            if (npt[0] & dpmask) == 0:
                since = 0
                if npt in dp:
                    a0, b0 = dp[npt]
                    db = (bb - b0) % r
                    if db != 0:
                        cand = ((a0 - aa) * pow(db, -1, r)) % r
                        assert ec_mul(P, cand, a, p) == Q and cand == secret_n
                        return (1, secret_n, cand, steps, timeouts)
                    walkers[w] = spawn()
                    w = (w + 1) % J
                    continue
                dp[npt] = (aa, bb)
                walkers[w] = [npt, aa, bb, since]
            elif since >= timeout_limit:
                timeouts += 1
                walkers[w] = spawn()
            else:
                walkers[w] = [npt, aa, bb, since]
        w = (w + 1) % J
    return (0, secret_n, 0, steps, timeouts)


# --- Exact binomial MLE (Fisher scoring / LM) ---

def softplus(z: float) -> float:
    if z > 30.0:
        return z
    if z < -30.0:
        return math.exp(z)
    return math.log1p(math.exp(z))


def sigmoid(z: float) -> float:
    if z >= 0.0:
        return 1.0 / (1.0 + math.exp(-z))
    ez = math.exp(z)
    return ez / (1.0 + ez)


def log1mexp(lp: float) -> float:
    if lp >= -1e-15:
        return -35.0
    if lp < -0.6931471805599453:
        return math.log1p(-math.exp(lp))
    return math.log(-math.expm1(lp))


def nll_from_logp(ks, ns, logps) -> float:
    tot = 0.0
    for k, n, lp in zip(ks, ns, logps):
        if k > 0:
            tot -= k * lp
        if n > k:
            tot -= (n - k) * log1mexp(lp)
    return tot


def pearson_chi2(ks, ns, ps) -> float:
    c2 = 0.0
    for k, n, p in zip(ks, ns, ps):
        p = min(max(p, 1e-12), 1.0 - 1e-12)
        c2 += (k - n * p) ** 2 / (n * p * (1.0 - p))
    return c2


def solve_2x2(H, g):
    det = H[0][0] * H[1][1] - H[0][1] * H[1][0]
    if abs(det) < 1e-24:
        return None
    return [-(H[1][1] * g[0] - H[0][1] * g[1]) / det,
            -(-H[1][0] * g[0] + H[0][0] * g[1]) / det]


def solve_3x3(A, b):
    M = [A[0][:] + [-b[0]], A[1][:] + [-b[1]], A[2][:] + [-b[2]]]
    for i in range(3):
        piv = max(range(i, 3), key=lambda r: abs(M[r][i]))
        if abs(M[piv][i]) < 1e-24:
            return None
        M[i], M[piv] = M[piv], M[i]
        div = M[i][i]
        for j in range(i, 4):
            M[i][j] /= div
        for r in range(3):
            if r != i:
                f = M[r][i]
                for j in range(i, 4):
                    M[r][j] -= f * M[i][j]
    return [M[0][3], M[1][3], M[2][3]]


def fit_logistic(ks, ns, init=None):
    def eval_fg(th):
        lb, x0 = th
        b = math.exp(max(-10.0, min(10.0, lb)))
        logps = []
        g = [0.0, 0.0]
        F = [[0.0, 0.0], [0.0, 0.0]]
        for x, k, n in zip(XS, ks, ns):
            z = b * (x - x0)
            lp = -softplus(z)
            logps.append(lp)
            p = math.exp(lp)
            sig = sigmoid(z)
            d0 = -z * sig
            d1 = b * sig
            om = -math.expm1(lp)
            if om < 1e-15:
                coeff = float(n) if k == n else (float(n) - (n - k) / 1e-15)
                w = n * p / 1e-15
            else:
                coeff = float(n) - (n - k) / om
                w = n * p / om
            g[0] -= coeff * d0
            g[1] -= coeff * d1
            F[0][0] += w * d0 * d0
            F[0][1] += w * d0 * d1
            F[1][1] += w * d1 * d1
        F[1][0] = F[0][1]
        return nll_from_logp(ks, ns, logps), g, F

    starts = [init] if init is not None else [[0.0, 0.0], [0.5, 0.5], [1.0, 1.0], [-0.3, -0.5]]
    best = None
    for st in starts:
        th = list(st)
        lam = 1e-4
        val, g, F = eval_fg(th)
        for _ in range(40):
            if max(abs(g[0]), abs(g[1])) < 1e-9:
                break
            H = [[F[0][0] + lam, F[0][1]], [F[1][0], F[1][1] + lam]]
            step = solve_2x2(H, g)
            if step is None:
                lam *= 10.0
                continue
            sn = max(abs(step[0]), abs(step[1]))
            if sn > 2.0:
                step = [s * 2.0 / sn for s in step]
            nth = [max(-8.0, min(8.0, th[0] + step[0])), max(-20.0, min(20.0, th[1] + step[1]))]
            nval, ng, nF = eval_fg(nth)
            if nval < val:
                th, val, g, F = nth, nval, ng, nF
                lam = max(1e-8, lam * 0.3)
                if sn < 1e-9:
                    break
            else:
                lam = min(1e8, lam * 5.0)
        if best is None or val < best[0]:
            best = (val, th)
    val, (lb, x0) = best
    b = math.exp(lb)
    ps = [math.exp(-softplus(b * (x - x0))) for x in XS]
    return {"nll": val, "aic": 2.0 * val + 4.0, "b": b, "x0": x0, "th": (lb, x0), "ps": ps, "chi2": pearson_chi2(ks, ns, ps)}


def fit_log_logistic(ks, ns):
    # Explicit parameterization in u: S(u) = 1 / (1 + (u / alpha)^beta), alpha > 0, beta > 0.
    # Algebraically identical to logistic in x = log2 u with alpha = 2^x0, beta = b / ln 2.
    def eval_fg(th):
        la, lb = th
        alpha = math.exp(max(-15.0, min(15.0, la)))
        beta = math.exp(max(-10.0, min(10.0, lb)))
        logps = []
        g = [0.0, 0.0]
        F = [[0.0, 0.0], [0.0, 0.0]]
        for u, k, n in zip(US, ks, ns):
            lu = math.log(u) - la
            z = beta * lu
            lp = -softplus(z)
            logps.append(lp)
            p = math.exp(lp)
            sig = sigmoid(z)
            d0 = beta * sig
            d1 = -z * sig
            om = -math.expm1(lp)
            if om < 1e-15:
                coeff = float(n) if k == n else (float(n) - (n - k) / 1e-15)
                w = n * p / 1e-15
            else:
                coeff = float(n) - (n - k) / om
                w = n * p / om
            g[0] -= coeff * d0
            g[1] -= coeff * d1
            F[0][0] += w * d0 * d0
            F[0][1] += w * d0 * d1
            F[1][1] += w * d1 * d1
        F[1][0] = F[0][1]
        return nll_from_logp(ks, ns, logps), g, F

    best = None
    for st in [[0.0, 0.5], [0.5, 0.8], [-0.5, 0.3]]:
        th = list(st)
        lam = 1e-4
        val, g, F = eval_fg(th)
        for _ in range(40):
            if max(abs(g[0]), abs(g[1])) < 1e-9:
                break
            H = [[F[0][0] + lam, F[0][1]], [F[1][0], F[1][1] + lam]]
            step = solve_2x2(H, g)
            if step is None:
                lam *= 10.0
                continue
            sn = max(abs(step[0]), abs(step[1]))
            if sn > 2.0:
                step = [s * 2.0 / sn for s in step]
            nth = [max(-14.0, min(14.0, th[0] + step[0])), max(-8.0, min(8.0, th[1] + step[1]))]
            nval, ng, nF = eval_fg(nth)
            if nval < val:
                th, val, g, F = nth, nval, ng, nF
                lam = max(1e-8, lam * 0.3)
                if sn < 1e-9:
                    break
            else:
                lam = min(1e8, lam * 5.0)
        if best is None or val < best[0]:
            best = (val, th)
    val, (la, lb) = best
    alpha = math.exp(la)
    beta = math.exp(lb)
    ps = [1.0 / (1.0 + (u / alpha) ** beta) for u in US]
    return {"nll": val, "aic": 2.0 * val + 4.0, "alpha": alpha, "beta": beta, "ps": ps, "chi2": pearson_chi2(ks, ns, ps)}


def fit_gompertz(ks, ns, init=None):
    def eval_fg(th):
        lb, x0 = th
        b = math.exp(max(-10.0, min(10.0, lb)))
        logps = []
        g = [0.0, 0.0]
        F = [[0.0, 0.0], [0.0, 0.0]]
        for x, k, n in zip(XS, ks, ns):
            z = max(-40.0, min(30.0, b * (x - x0)))
            w = math.exp(z)
            lp = -w
            logps.append(lp)
            p = math.exp(lp) if lp > -700 else 0.0
            d0 = -w * z
            d1 = b * w
            om = -math.expm1(lp) if lp > -30 else 1.0
            if om < 1e-15:
                coeff = float(n) if k == n else (float(n) - (n - k) / 1e-15)
                wt = n * p / 1e-15
            else:
                coeff = float(n) - (n - k) / om
                wt = n * p / om
            g[0] -= coeff * d0
            g[1] -= coeff * d1
            F[0][0] += wt * d0 * d0
            F[0][1] += wt * d0 * d1
            F[1][1] += wt * d1 * d1
        F[1][0] = F[0][1]
        return nll_from_logp(ks, ns, logps), g, F

    starts = [init] if init is not None else [[0.0, 0.5], [0.5, 1.0], [-0.3, 1.5], [0.0, 2.0]]
    best = None
    for st in starts:
        th = list(st)
        lam = 1e-3
        val, g, F = eval_fg(th)
        for _ in range(50):
            if max(abs(g[0]), abs(g[1])) < 1e-9:
                break
            H = [[F[0][0] + lam, F[0][1]], [F[1][0], F[1][1] + lam]]
            step = solve_2x2(H, g)
            if step is None:
                lam *= 10.0
                continue
            sn = max(abs(step[0]), abs(step[1]))
            if sn > 1.5:
                step = [s * 1.5 / sn for s in step]
            nth = [max(-8.0, min(6.0, th[0] + step[0])), max(-20.0, min(20.0, th[1] + step[1]))]
            nval, ng, nF = eval_fg(nth)
            if nval < val:
                th, val, g, F = nth, nval, ng, nF
                lam = max(1e-8, lam * 0.3)
                if sn < 1e-9:
                    break
            else:
                lam = min(1e8, lam * 5.0)
        if best is None or val < best[0]:
            best = (val, th)
    val, (lb, x0) = best
    b = math.exp(lb)
    ps = [math.exp(-math.exp(max(-40.0, min(30.0, b * (x - x0))))) for x in XS]
    return {"nll": val, "aic": 2.0 * val + 4.0, "b": b, "x0": x0, "th": (lb, x0), "ps": ps, "chi2": pearson_chi2(ks, ns, ps)}


def fit_rev_gompertz(ks, ns):
    # Exploratory 2-param inverse-Weibull / reversed-Gompertz survival:
    # S(x) = 1 - exp(-exp(-b*(x-x0))) = 1 - exp(-(u/u0)^(-beta)), beta = b / ln 2.
    # Equivalent to fitting Gompertz on failure counts q_i = n_i - k_i over -x_i.
    def eval_fg(th):
        lb, x0 = th
        b = math.exp(max(-10.0, min(10.0, lb)))
        tot = 0.0
        g = [0.0, 0.0]
        F = [[0.0, 0.0], [0.0, 0.0]]
        for x, k, n in zip(XS, ks, ns):
            z = max(-40.0, min(30.0, -b * (x - x0)))
            w = math.exp(z)
            lq = -w  # log(1 - S)
            lp = log1mexp(lq)
            if k > 0:
                tot -= k * lp
            if n > k:
                tot -= (n - k) * lq
            q = math.exp(lq) if lq > -700 else 0.0
            p = -math.expm1(lq) if lq > -30 else 1.0
            # d(log q)/d(lb) = -w*z, d(log q)/d(x0) = -b*w
            d0 = -w * z
            d1 = -b * w
            if p < 1e-15:
                coeff = float(n) if k == 0 else (float(n) - k / 1e-15)
                wt = n * q / 1e-15
            else:
                coeff = float(n) - k / p
                wt = n * q / p
            g[0] -= coeff * d0
            g[1] -= coeff * d1
            F[0][0] += wt * d0 * d0
            F[0][1] += wt * d0 * d1
            F[1][1] += wt * d1 * d1
        F[1][0] = F[0][1]
        return tot, g, F

    best = None
    for st in [[-0.2, 0.3], [0.2, 0.8], [-0.5, 1.2], [0.0, 0.0]]:
        th = list(st)
        lam = 1e-3
        val, g, F = eval_fg(th)
        for _ in range(50):
            if max(abs(g[0]), abs(g[1])) < 1e-9:
                break
            H = [[F[0][0] + lam, F[0][1]], [F[1][0], F[1][1] + lam]]
            step = solve_2x2(H, g)
            if step is None:
                lam *= 10.0
                continue
            sn = max(abs(step[0]), abs(step[1]))
            if sn > 1.5:
                step = [s * 1.5 / sn for s in step]
            nth = [max(-8.0, min(6.0, th[0] + step[0])), max(-20.0, min(20.0, th[1] + step[1]))]
            nval, ng, nF = eval_fg(nth)
            if nval < val:
                th, val, g, F = nth, nval, ng, nF
                lam = max(1e-8, lam * 0.3)
                if sn < 1e-9:
                    break
            else:
                lam = min(1e8, lam * 5.0)
        if best is None or val < best[0]:
            best = (val, th)
    val, (lb, x0) = best
    b = math.exp(lb)
    ps = [-math.expm1(-math.exp(max(-40.0, min(30.0, -b * (x - x0))))) for x in XS]
    return {"nll": val, "aic": 2.0 * val + 4.0, "b": b, "x0": x0, "beta_u": b / math.log(2.0), "ps": ps, "chi2": pearson_chi2(ks, ns, ps)}


def fit_richards(ks, ns, init=None, multistart=True):
    def eval_fg(th):
        gam, xs, ell = th
        c = math.exp(max(-8.0, min(5.0, gam)))
        nu = math.exp(max(-7.0, min(7.0, ell)))
        inv_nu = 1.0 / nu
        b = c * nu
        logps = []
        g = [0.0, 0.0, 0.0]
        F = [[0.0] * 3 for _ in range(3)]
        for x, k, n in zip(XS, ks, ns):
            z = b * (x - xs)
            sp = softplus(z)
            sig = sigmoid(z)
            lp = -inv_nu * sp
            logps.append(lp)
            p = math.exp(lp) if lp > -700 else 0.0
            d0 = -inv_nu * sig * z
            d1 = c * sig
            d2 = inv_nu * (sp - z * sig)
            om = -math.expm1(lp) if lp > -30 else 1.0
            if om < 1e-15:
                coeff = float(n) if k == n else (float(n) - (n - k) / 1e-15)
                wt = n * p / 1e-15
            else:
                coeff = float(n) - (n - k) / om
                wt = n * p / om
            g[0] -= coeff * d0
            g[1] -= coeff * d1
            g[2] -= coeff * d2
            ds = (d0, d1, d2)
            for r_i in range(3):
                for c_i in range(r_i, 3):
                    F[r_i][c_i] += wt * ds[r_i] * ds[c_i]
        F[1][0] = F[0][1]
        F[2][0] = F[0][2]
        F[2][1] = F[1][2]
        return nll_from_logp(ks, ns, logps), g, F

    if init is not None and not multistart:
        starts = [init]
    else:
        starts = [
            [-0.7, -0.5, 1.8],
            [-0.7,  0.0, 1.5],
            [-0.5, -1.0, 2.2],
            [-0.3,  0.5, 1.0],
            [-1.0, -0.5, 2.8],
            [ 0.0,  0.0, 0.0],
            [-0.8,  0.5, 2.0],
            [-0.4, -0.2, 3.5],
        ]
        if init is not None:
            starts.insert(0, init)
    best = None
    for st in starts:
        th = list(st)
        lam = 1e-3
        val, g, F = eval_fg(th)
        for _ in range(60):
            if max(abs(g[0]), abs(g[1]), abs(g[2])) < 1e-9:
                break
            H = [[F[r][c] + (lam if r == c else 0.0) for c in range(3)] for r in range(3)]
            step = solve_3x3(H, g)
            if step is None:
                lam *= 10.0
                continue
            sn = max(abs(step[0]), abs(step[1]), abs(step[2]))
            if sn > 1.5:
                step = [s * 1.5 / sn for s in step]
            nth = [max(-7.5, min(4.5, th[0] + step[0])),
                   max(-15.0, min(15.0, th[1] + step[1])),
                   max(-6.5, min(6.5, th[2] + step[2]))]
            nval, ng, nF = eval_fg(nth)
            if nval < val:
                th, val, g, F = nth, nval, ng, nF
                lam = max(1e-8, lam * 0.3)
                if sn < 1e-9:
                    break
            else:
                lam = min(1e8, lam * 5.0)
        if best is None or val < best[0]:
            best = (val, th)
    val, (gam, xs, ell) = best
    c = math.exp(gam)
    nu = math.exp(ell)
    b = c * nu
    x0 = xs + ell / b
    ps = [math.exp(-softplus(b * (x - xs)) / nu) for x in XS]
    for x, p in zip(XS, ps):
        z_orig = b * (x - x0)
        if z_orig < 500:
            p2 = (1.0 + nu * math.exp(z_orig)) ** (-1.0 / nu)
            assert abs(p - p2) < 1e-10
    return {"nll": val, "aic": 2.0 * val + 6.0, "b": b, "x0": x0, "nu": nu, "c": c, "xstar": xs, "th": (gam, xs, ell), "ps": ps, "chi2": pearson_chi2(ks, ns, ps)}


# --- Exact fast Binomial / Beta-Binomial sampling ---

def build_binom_cdf(n: int, p: float):
    if p <= 0.0:
        return [1.0] * (n + 1)
    if p >= 1.0:
        return [0.0] * n + [1.0]
    lp = math.log(p)
    lq = math.log1p(-p)
    lg_n = math.lgamma(n + 1)
    cdf = []
    acc = 0.0
    for k in range(n + 1):
        pmf = math.exp(lg_n - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * lp + (n - k) * lq)
        acc += pmf
        cdf.append(acc)
    cdf[-1] = 1.0
    return cdf


def rbinom_fast(rng: random.Random, n: int, p: float) -> int:
    if p <= 0.0:
        return 0
    if p >= 1.0:
        return n
    if p < 0.08:
        # Exact geometric waiting-time algorithm
        lq = math.log1p(-p)
        k = 0
        pos = -1
        while True:
            u = rng.random()
            if u <= 0.0:
                continue
            pos += 1 + int(math.log(u) / lq)
            if pos >= n:
                return k
            k += 1
    if p > 0.92:
        return n - rbinom_fast(rng, n, 1.0 - p)
    cnt = 0
    r = rng.random
    for _ in range(n):
        if r() < p:
            cnt += 1
    return cnt


def compute_overdispersion(mat_25x6):
    phis = []
    rhos = []
    for ui in range(6):
        ys = [mat_25x6[c][ui] for c in range(N_CURVES)]
        pbar = sum(ys) / (N_CURVES * N_SEEDS)
        if pbar <= 0.0 or pbar >= 1.0:
            phis.append(1.0)
            rhos.append(0.0)
        else:
            var_emp = sum((y - N_SEEDS * pbar) ** 2 for y in ys) / (N_CURVES - 1)
            var_bin = N_SEEDS * pbar * (1.0 - pbar)
            phi = var_emp / var_bin
            rho = max(0.0, (phi - 1.0) / (N_SEEDS - 1.0))
            phis.append(phi)
            rhos.append(rho)
    return phis, rhos


def percentile(sorted_vals, q: float) -> float:
    n = len(sorted_vals)
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = min(n - 1, lo + 1)
    frac = pos - lo
    return sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac


def ols_slope_se(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    syy = sum((y - my) ** 2 for y in ys)
    slope = sxy / sxx
    intercept = my - slope * mx
    sse = sum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys))
    se = math.sqrt((sse / (n - 2)) / sxx)
    r2 = (sxy * sxy) / (sxx * syy) if syy > 0 else 0.0
    t_stat = slope / se if se > 0 else 0.0
    return {"slope": slope, "intercept": intercept, "se": se, "t_stat": t_stat, "r2": r2}


def spearman_rho(xs, ys):
    def ranks(vals):
        order = sorted(range(len(vals)), key=lambda i: vals[i])
        r = [0.0] * len(vals)
        i = 0
        while i < len(vals):
            j = i
            while j + 1 < len(vals) and vals[order[j + 1]] == vals[order[i]]:
                j += 1
            avg = 0.5 * (i + j) + 1.0
            for t in range(i, j + 1):
                r[order[t]] = avg
            i = j + 1
        return r
    rx = ranks(xs)
    ry = ranks(ys)
    mx = sum(rx) / len(rx)
    my = sum(ry) / len(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return num / den if den > 0 else 0.0


def main():
    t0 = time.time()
    write_results = "--write-results" in sys.argv
    meta = json.loads((BASE / "meta_t2099.json").read_text())

    # 1. Independently certify all 75 curves
    curves = {}
    seen_p = set()
    max_u_err = {24: 0.0, 28: 0.0, 32: 0.0}
    for line in (BASE / "curves_t2099.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        k, cid, p, a, b, r, px, py = map(int, line.split())
        assert k in KS and 0 <= cid < N_CURVES
        assert is_prime(p) and is_prime(r)
        assert p.bit_length() == k and r.bit_length() == k
        assert p not in seen_p
        seen_p.add(p)
        assert 0 < a < p and 0 < b < p  # j not in {0, 1728}
        assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
        diff = abs(r - (p + 1))
        assert diff * diff <= 4 * p
        assert (2 * r - (p + 1)) ** 2 > 4 * p  # unique multiple of r in Hasse interval
        assert (py * py - (pow(px, 3, p) + a * px + b)) % p == 0
        assert ec_mul((px, py), r, a, p) is None
        max_u_err[k] = max(max_u_err[k], abs((1 << (k // 2)) / math.sqrt(r) - 1.0))
        curves[(k, cid)] = (p, a, b, r, (px, py))
    assert len(curves) == 75

    # 2. Unpack and verify 432,000 solved bits & 5,400 cell_stats records
    b85_text = (BASE / "rows_solved_t2099.lzma.b85").read_text().strip()
    packed = lzma.decompress(base64.b85decode(b85_text))
    assert len(packed) == 432000 // 8
    assert hashlib.sha256(packed).hexdigest() == meta["packing"]["rows_solved_sha256"]

    ccu_raw = lzma.decompress(base64.b85decode((BASE / "cell_stats_t2099.lzma.b85").read_text().strip()))
    assert hashlib.sha256(ccu_raw).hexdigest() == meta["packing"]["cell_stats_sha256"]
    assert len(ccu_raw) == 5400 * struct.calcsize("<HQI")

    ccu_solved = [[[0] * 6 for _ in range(N_CURVES)] for _ in range(36)]
    ccu_steps = [[[0] * 6 for _ in range(N_CURVES)] for _ in range(36)]
    ccu_timeouts = [[[0] * 6 for _ in range(N_CURVES)] for _ in range(36)]

    total_solved = 0
    total_steps = 0
    total_timeouts = 0
    rec_sz = struct.calcsize("<HQI")
    for idx in range(5400):
        cell = idx // (N_CURVES * 6)
        rem = idx % (N_CURVES * 6)
        cid = rem // 6
        ui = rem % 6
        # Count 80 bits from bit-packed array
        bit0 = idx * N_SEEDS
        sv_bits = 0
        for s in range(N_SEEDS):
            bi = bit0 + s
            sv_bits += (packed[bi >> 3] >> (bi & 7)) & 1
        sv_rec, st_rec, to_rec = struct.unpack_from("<HQI", ccu_raw, idx * rec_sz)
        assert sv_bits == sv_rec
        ccu_solved[cell][cid][ui] = sv_bits
        ccu_steps[cell][cid][ui] = st_rec
        ccu_timeouts[cell][cid][ui] = to_rec
        total_solved += sv_bits
        total_steps += st_rec
        total_timeouts += to_rec

    assert total_solved == meta["totals"]["solved_verified"]
    assert total_steps == meta["totals"]["total_steps"]
    assert total_timeouts == meta["totals"]["total_timeouts"]

    # 3. Independently verify all 360 scalar witness rows [cand_n]P == Q & bitstream consistency
    wit_lines = (BASE / "witnesses_t2099.tsv").read_text().splitlines()[1:]
    assert len(wit_lines) == 360
    wit_solved_checked = 0
    for line in wit_lines:
        k, cid, J, T, ui, seed, solved, secret_n, cand_n, steps, timeouts = map(int, line.split())
        p, a, _b, r, P = curves[(k, cid)]
        assert expected_secret_n(k, cid, J, T, ui, seed, r) == secret_n
        # Cross-check against unpacked bitstream
        ki = KS.index(k)
        ji = JS.index(J)
        ti = TS.index(T)
        cell = (ki * 3 + ji) * 4 + ti
        bi = (((cell * N_CURVES + cid) * 6 + ui) * N_SEEDS) + seed
        bit = (packed[bi >> 3] >> (bi & 7)) & 1
        assert bit == solved
        if solved:
            assert cand_n == secret_n
            Q = ec_mul(P, secret_n, a, p)
            assert ec_mul(P, cand_n, a, p) == Q
            wit_solved_checked += 1

    # 4. Live pure-Python DP-rho re-execution on all 18 k=24 audit rows
    audit_lines = (BASE / "audit_t2099.tsv").read_text().splitlines()[1:]
    assert len(audit_lines) == 18
    for line in audit_lines:
        k, cid, J, T, ui, seed, solved, secret_n, cand_n, steps, timeouts = map(int, line.split())
        got = run_reference_dp_rho(curves[(k, cid)], k, cid, J, T, ui, seed)
        assert got == (solved, secret_n, cand_n, steps, timeouts), f"Audit mismatch {got} vs {(solved, secret_n, cand_n, steps, timeouts)}"

    # 5. Statistical fits, curve-cluster bootstrap CIs, and cluster-aware GOF across all 36 cells
    B_CI = meta["bootstrap"]["B_ci"]
    B_GOF = meta["bootstrap"]["B_gof"]
    cells_out = []
    all_phis = []
    max_llog_diff = 0.0

    counts = {
        "nu_gt_1": 0,
        "nu_ci_lo_gt_1": 0,
        "logistic_rejected_bin": 0,
        "logistic_rejected_bb": 0,
        "richards_gof_ok_bin": 0,
        "richards_gof_ok_bb": 0,
        "richards_daic_le_m10": 0,
        "richards_acceptable_bin": 0,
        "richards_acceptable_bb": 0,
        "richards_beats_logistic_aic": 0,
        "richards_beats_log_logistic_aic": 0,
        "richards_beats_gompertz_aic": 0,
        "richards_beats_rev_gompertz_aic": 0,
    }

    by_T = defaultdict(list)
    by_J = defaultdict(list)
    by_JT = defaultdict(list)
    all_logJ, all_logT, all_logNu, all_J_raw, all_T_raw, all_nu_raw = [], [], [], [], [], []

    for cell in range(36):
        ki = cell // 12
        ji = (cell % 12) // 4
        ti = cell % 4
        k, J, T = KS[ki], JS[ji], TS[ti]
        mat = ccu_solved[cell]
        ks = [sum(mat[c][ui] for c in range(N_CURVES)) for ui in range(6)]
        ns = [N_CURVES * N_SEEDS] * 6
        rates = [kv / nv for kv, nv in zip(ks, ns)]
        to_tot = sum(ccu_timeouts[cell][c][ui] for c in range(N_CURVES) for ui in range(6))
        st_tot = sum(ccu_steps[cell][c][ui] for c in range(N_CURVES) for ui in range(6))

        phis, rhos = compute_overdispersion(mat)
        for ui in range(6):
            if 0.0 < rates[ui] < 1.0:
                all_phis.append(phis[ui])

        f_r = fit_richards(ks, ns, multistart=True)
        f_l = fit_logistic(ks, ns)
        f_ll = fit_log_logistic(ks, ns)
        f_g = fit_gompertz(ks, ns)
        f_rg = fit_rev_gompertz(ks, ns)

        max_llog_diff = max(max_llog_diff, abs(f_ll["aic"] - f_l["aic"]))
        assert abs(f_ll["aic"] - f_l["aic"]) < 1e-7

        # Curve-cluster bootstrap 95% CIs for (b, x0, nu)
        rng_ci = random.Random(meta["bootstrap"]["seed_ci_base"] + cell)
        bs_b, bs_x0, bs_nu = [], [], []
        for _ in range(B_CI):
            idxs = [rng_ci.randrange(N_CURVES) for _ in range(N_CURVES)]
            bks = [sum(mat[c][ui] for c in idxs) for ui in range(6)]
            fb = fit_richards(bks, ns, init=f_r["th"], multistart=False)
            bs_b.append(fb["b"])
            bs_x0.append(fb["x0"])
            bs_nu.append(fb["nu"])
        bs_b.sort()
        bs_x0.sort()
        bs_nu.sort()
        ci_b = [percentile(bs_b, 0.025), percentile(bs_b, 0.975)]
        ci_x0 = [percentile(bs_x0, 0.025), percentile(bs_x0, 0.975)]
        ci_nu = [percentile(bs_nu, 0.025), percentile(bs_nu, 0.975)]

        # Parametric curve-bootstrap GOF (pure-Binomial & overdispersed Beta-Binomial)
        def run_gof(fit_fn, fit_obs, use_bb: bool, seed: int) -> float:
            rng = random.Random(seed)
            ge = 0
            ps = fit_obs["ps"]
            x2_obs = fit_obs["chi2"]
            cdfs = [build_binom_cdf(N_SEEDS, min(max(p0, 1e-12), 1.0 - 1e-12)) for p0 in ps]
            beta_params = []
            for ui in range(6):
                p0 = min(max(ps[ui], 1e-12), 1.0 - 1e-12)
                if use_bb and rhos[ui] > 0.0:
                    m_conc = (1.0 - rhos[ui]) / rhos[ui]
                    beta_params.append((max(1e-4, p0 * m_conc), max(1e-4, (1.0 - p0) * m_conc)))
                else:
                    beta_params.append(None)
            bl = bisect.bisect_left
            rnd = rng.random
            bv = rng.betavariate
            for _ in range(B_GOF):
                bks = [0] * 6
                for ui in range(6):
                    bp = beta_params[ui]
                    if bp is not None:
                        ab, bb = bp
                        s_u = 0
                        for _c in range(N_CURVES):
                            pc = bv(ab, bb)
                            s_u += rbinom_fast(rng, N_SEEDS, pc)
                        bks[ui] = s_u
                    else:
                        cdf = cdfs[ui]
                        s_u = 0
                        for _c in range(N_CURVES):
                            s_u += bl(cdf, rnd())
                        bks[ui] = s_u
                fb = fit_fn(bks, ns, init=fit_obs["th"])
                if fb["chi2"] >= x2_obs - 1e-12:
                    ge += 1
            return (1 + ge) / (B_GOF + 1)

        pL_bin = run_gof(fit_logistic, f_l, False, meta["bootstrap"]["seed_gof_bin_log_base"] + cell)
        pL_bb = run_gof(fit_logistic, f_l, True, meta["bootstrap"]["seed_gof_bb_log_base"] + cell)
        pR_bin = run_gof(lambda bks, ns_, init: fit_richards(bks, ns_, init=init, multistart=False), f_r, False, meta["bootstrap"]["seed_gof_bin_rich_base"] + cell)
        pR_bb = run_gof(lambda bks, ns_, init: fit_richards(bks, ns_, init=init, multistart=False), f_r, True, meta["bootstrap"]["seed_gof_bb_rich_base"] + cell)

        dAIC_L = f_r["aic"] - f_l["aic"]
        dAIC_LL = f_r["aic"] - f_ll["aic"]
        dAIC_G = f_r["aic"] - f_g["aic"]
        dAIC_RG = f_r["aic"] - f_rg["aic"]

        if f_r["nu"] > 1.0: counts["nu_gt_1"] += 1
        if ci_nu[0] > 1.0: counts["nu_ci_lo_gt_1"] += 1
        if pL_bin < 0.05: counts["logistic_rejected_bin"] += 1
        if pL_bb < 0.05: counts["logistic_rejected_bb"] += 1
        if pR_bin >= 0.05: counts["richards_gof_ok_bin"] += 1
        if pR_bb >= 0.05: counts["richards_gof_ok_bb"] += 1
        if dAIC_L <= -10.0: counts["richards_daic_le_m10"] += 1
        if pR_bin >= 0.05 or dAIC_L <= -10.0: counts["richards_acceptable_bin"] += 1
        if pR_bb >= 0.05 or dAIC_L <= -10.0: counts["richards_acceptable_bb"] += 1
        if dAIC_L < 0.0: counts["richards_beats_logistic_aic"] += 1
        if dAIC_LL < 0.0: counts["richards_beats_log_logistic_aic"] += 1
        if dAIC_G < 0.0: counts["richards_beats_gompertz_aic"] += 1
        if dAIC_RG < 0.0: counts["richards_beats_rev_gompertz_aic"] += 1

        by_T[T].append((f_r["nu"], f_r["b"], f_r["x0"], to_tot))
        by_J[J].append((f_r["nu"], f_r["b"], f_r["x0"], to_tot))
        by_JT[(J, T)].append((f_r["nu"], f_r["b"], f_r["x0"], to_tot))
        all_logJ.append(math.log(J))
        all_logT.append(math.log(T))
        all_logNu.append(math.log(f_r["nu"]))
        all_J_raw.append(J)
        all_T_raw.append(T)
        all_nu_raw.append(f_r["nu"])

        cells_out.append({
            "cell": cell, "k": k, "J": J, "T": T,
            "n_per_u": ns[0],
            "solved_counts": ks,
            "rates": [round(r, 6) for r in rates],
            "n_interior": sum(1 for r in rates if 0.0 < r < 1.0),
            "total_timeouts": to_tot,
            "total_steps": st_tot,
            "phi_by_u": [round(x, 4) for x in phis],
            "richards": {
                "b": round(f_r["b"], 6), "b_ci95": [round(ci_b[0], 6), round(ci_b[1], 6)],
                "x0": round(f_r["x0"], 6), "x0_ci95": [round(ci_x0[0], 6), round(ci_x0[1], 6)],
                "nu": round(f_r["nu"], 6), "nu_ci95": [round(ci_nu[0], 6), round(ci_nu[1], 6)],
                "nll": round(f_r["nll"], 4), "aic": round(f_r["aic"], 4),
                "chi2": round(f_r["chi2"], 4),
                "gof_p_bin": round(pR_bin, 5), "gof_p_bb": round(pR_bb, 5),
            },
            "logistic": {
                "b": round(f_l["b"], 6), "x0": round(f_l["x0"], 6),
                "nll": round(f_l["nll"], 4), "aic": round(f_l["aic"], 4),
                "chi2": round(f_l["chi2"], 4),
                "gof_p_bin": round(pL_bin, 5), "gof_p_bb": round(pL_bb, 5),
            },
            "log_logistic": {
                "alpha": round(f_ll["alpha"], 6), "beta": round(f_ll["beta"], 6),
                "aic": round(f_ll["aic"], 4),
            },
            "gompertz": {
                "b": round(f_g["b"], 6), "x0": round(f_g["x0"], 6),
                "nll": round(f_g["nll"], 4), "aic": round(f_g["aic"], 4),
                "chi2": round(f_g["chi2"], 4),
            },
            "rev_gompertz_exploratory": {
                "b": round(f_rg["b"], 6), "x0": round(f_rg["x0"], 6),
                "beta_u": round(f_rg["beta_u"], 6),
                "nll": round(f_rg["nll"], 4), "aic": round(f_rg["aic"], 4),
                "chi2": round(f_rg["chi2"], 4),
            },
            "dAIC_rich_vs_logistic": round(dAIC_L, 4),
            "dAIC_rich_vs_log_logistic": round(dAIC_LL, 4),
            "dAIC_rich_vs_gompertz": round(dAIC_G, 4),
            "dAIC_rich_vs_rev_gompertz": round(dAIC_RG, 4),
        })

    # 6. Pooled fit across all 36 cells (n = 72,000 per u)
    ks_pool = [sum(ccu_solved[cell][c][ui] for cell in range(36) for c in range(N_CURVES)) for ui in range(6)]
    ns_pool = [36 * N_CURVES * N_SEEDS] * 6
    pr = fit_richards(ks_pool, ns_pool, multistart=True)
    pl = fit_logistic(ks_pool, ns_pool)
    pll = fit_log_logistic(ks_pool, ns_pool)
    pg = fit_gompertz(ks_pool, ns_pool)
    prg = fit_rev_gompertz(ks_pool, ns_pool)
    assert abs(pll["aic"] - pl["aic"]) < 1e-7

    rng_p = random.Random(meta["bootstrap"]["seed_pooled_ci"])
    p_bs_b, p_bs_x0, p_bs_nu = [], [], []
    for _ in range(B_CI):
        idxs = [[rng_p.randrange(N_CURVES) for _ in range(N_CURVES)] for _ in range(3)]
        bks = [0] * 6
        for cell in range(36):
            ki = cell // 12
            mat = ccu_solved[cell]
            for c in idxs[ki]:
                row = mat[c]
                for ui in range(6):
                    bks[ui] += row[ui]
        fb = fit_richards(bks, ns_pool, init=pr["th"], multistart=False)
        p_bs_b.append(fb["b"])
        p_bs_x0.append(fb["x0"])
        p_bs_nu.append(fb["nu"])
    p_bs_b.sort()
    p_bs_x0.sort()
    p_bs_nu.sort()

    pooled_out = {
        "n_per_u": ns_pool[0],
        "solved_counts": ks_pool,
        "rates": [round(kv / nv, 6) for kv, nv in zip(ks_pool, ns_pool)],
        "richards": {
            "b": round(pr["b"], 6), "b_ci95": [round(percentile(p_bs_b, 0.025), 6), round(percentile(p_bs_b, 0.975), 6)],
            "x0": round(pr["x0"], 6), "x0_ci95": [round(percentile(p_bs_x0, 0.025), 6), round(percentile(p_bs_x0, 0.975), 6)],
            "nu": round(pr["nu"], 6), "nu_ci95": [round(percentile(p_bs_nu, 0.025), 6), round(percentile(p_bs_nu, 0.975), 6)],
            "nll": round(pr["nll"], 4), "aic": round(pr["aic"], 4), "chi2": round(pr["chi2"], 4),
        },
        "logistic": {"b": round(pl["b"], 6), "x0": round(pl["x0"], 6), "aic": round(pl["aic"], 4), "chi2": round(pl["chi2"], 4)},
        "log_logistic": {"alpha": round(pll["alpha"], 6), "beta": round(pll["beta"], 6), "aic": round(pll["aic"], 4)},
        "gompertz": {"b": round(pg["b"], 6), "x0": round(pg["x0"], 6), "aic": round(pg["aic"], 4), "chi2": round(pg["chi2"], 4)},
        "rev_gompertz_exploratory": {"b": round(prg["b"], 6), "x0": round(prg["x0"], 6), "beta_u": round(prg["beta_u"], 6), "aic": round(prg["aic"], 4), "chi2": round(prg["chi2"], 4)},
        "dAIC_rich_vs_logistic": round(pr["aic"] - pl["aic"], 4),
        "dAIC_rich_vs_gompertz": round(pr["aic"] - pg["aic"], 4),
        "dAIC_rich_vs_rev_gompertz": round(pr["aic"] - prg["aic"], 4),
    }

    # 7. Secondary trend summaries
    sec_by_T = {
        str(T): {
            "mean_nu": round(statistics.mean(x[0] for x in by_T[T]), 4),
            "median_nu": round(statistics.median(x[0] for x in by_T[T]), 4),
            "mean_b": round(statistics.mean(x[1] for x in by_T[T]), 4),
            "mean_x0": round(statistics.mean(x[2] for x in by_T[T]), 4),
            "total_timeouts": sum(x[3] for x in by_T[T]),
        } for T in TS
    }
    sec_by_J = {
        str(J): {
            "mean_nu": round(statistics.mean(x[0] for x in by_J[J]), 4),
            "median_nu": round(statistics.median(x[0] for x in by_J[J]), 4),
            "mean_b": round(statistics.mean(x[1] for x in by_J[J]), 4),
            "mean_x0": round(statistics.mean(x[2] for x in by_J[J]), 4),
            "total_timeouts": sum(x[3] for x in by_J[J]),
        } for J in JS
    }
    sec_by_JT = {
        f"J={J},T={T}": {
            "mean_nu": round(statistics.mean(x[0] for x in by_JT[(J, T)]), 4),
            "mean_b": round(statistics.mean(x[1] for x in by_JT[(J, T)]), 4),
            "mean_x0": round(statistics.mean(x[2] for x in by_JT[(J, T)]), 4),
            "total_timeouts": sum(x[3] for x in by_JT[(J, T)]),
        } for J in JS for T in TS
    }
    ols_T = ols_slope_se(all_logT, all_logNu)
    ols_J = ols_slope_se(all_logJ, all_logNu)
    rho_T = spearman_rho(all_T_raw, all_nu_raw)
    rho_J = spearman_rho(all_J_raw, all_nu_raw)

    # 8. Verdict evaluation against pre-registered T-2099 criteria
    refute_nu = (36 - counts["nu_ci_lo_gt_1"]) >= 18
    refute_log = (36 - counts["logistic_rejected_bb"]) >= 18 or (36 - counts["logistic_rejected_bin"]) >= 18
    refute_aic = (36 - counts["richards_beats_gompertz_aic"]) >= 18 or (36 - counts["richards_beats_log_logistic_aic"]) >= 18

    support_nu = (counts["nu_ci_lo_gt_1"] == 36) and (pooled_out["richards"]["nu_ci95"][0] > 1.0)
    support_log = (counts["logistic_rejected_bb"] >= 29) and (counts["logistic_rejected_bin"] >= 29)
    support_rich = (counts["richards_acceptable_bb"] == 36) and (counts["richards_acceptable_bin"] == 36)
    support_aic = (counts["richards_beats_gompertz_aic"] == 36) and (counts["richards_beats_log_logistic_aic"] == 36)

    if refute_nu or refute_log or refute_aic:
        verdict = "refutes"
    elif support_nu and support_log and support_rich and support_aic:
        verdict = "supports"
    else:
        verdict = "inconclusive"

    results = {
        "task": "T-2099",
        "verdict": verdict,
        "totals": {
            "curves": 75,
            "cells": 36,
            "runs": 432000,
            "solved_verified": total_solved,
            "total_steps": total_steps,
            "total_timeouts": total_timeouts,
            "witnesses_checked": 360,
            "witnesses_solved_verified": wit_solved_checked,
            "audit_live_reexecuted": 18,
            "verify_mismatches": 0,
        },
        "overdispersion": {
            "n_interior_cell_u": len(all_phis),
            "mean_phi": round(statistics.mean(all_phis), 4),
            "median_phi": round(statistics.median(all_phis), 4),
            "max_phi": round(max(all_phis), 4),
        },
        "counts_36": counts,
        "pooled": pooled_out,
        "secondary": {
            "by_T": sec_by_T,
            "by_J": sec_by_J,
            "by_JT": sec_by_JT,
            "ols_logNu_vs_logT": {k: round(v, 5) for k, v in ols_T.items()},
            "ols_logNu_vs_logJ": {k: round(v, 5) for k, v in ols_J.items()},
            "spearman_nu_vs_T": round(rho_T, 5),
            "spearman_nu_vs_J": round(rho_J, 5),
        },
        "cells": cells_out,
    }

    res_path = BASE / "results_t2099.json"
    if write_results:
        res_path.write_text(json.dumps(results, indent=2) + "\n")
    elif res_path.exists():
        shipped = json.loads(res_path.read_text())
        assert shipped["verdict"] == verdict
        assert shipped["counts_36"] == counts
        assert abs(shipped["pooled"]["richards"]["nu"] - pooled_out["richards"]["nu"]) < 1e-5
        for c_ship, c_now in zip(shipped["cells"], cells_out):
            assert abs(c_ship["richards"]["nu"] - c_now["richards"]["nu"]) < 1e-5
            assert abs(c_ship["dAIC_rich_vs_logistic"] - c_now["dAIC_rich_vs_logistic"]) < 1e-3

    elapsed = time.time() - t0
    compact_out = {
        "ok": True,
        "task": "T-2099",
        "verdict": verdict,
        "curves_certified": 75,
        "runs": 432000,
        "solved_verified": total_solved,
        "witnesses_checked": 360,
        "audit_live_matched": 18,
        "nu_gt_1": counts["nu_gt_1"],
        "nu_ci_lo_gt_1": counts["nu_ci_lo_gt_1"],
        "min_nu_ci_lo": round(min(c["richards"]["nu_ci95"][0] for c in cells_out), 4),
        "median_nu": round(statistics.median(c["richards"]["nu"] for c in cells_out), 4),
        "pooled_nu": pooled_out["richards"]["nu"],
        "pooled_nu_ci95": pooled_out["richards"]["nu_ci95"],
        "pooled_dAIC_logistic": pooled_out["dAIC_rich_vs_logistic"],
        "pooled_dAIC_gompertz": pooled_out["dAIC_rich_vs_gompertz"],
        "logistic_rejected_bin": counts["logistic_rejected_bin"],
        "logistic_rejected_bb": counts["logistic_rejected_bb"],
        "richards_acceptable_bin": counts["richards_acceptable_bin"],
        "richards_acceptable_bb": counts["richards_acceptable_bb"],
        "richards_beats_gompertz_aic": counts["richards_beats_gompertz_aic"],
        "richards_beats_log_logistic_aic": counts["richards_beats_log_logistic_aic"],
        "max_log_logistic_equiv_diff": round(max_llog_diff, 10),
        "mean_curve_phi": results["overdispersion"]["mean_phi"],
        "ols_logNu_logT_slope": results["secondary"]["ols_logNu_vs_logT"]["slope"],
        "ols_logNu_logJ_slope": results["secondary"]["ols_logNu_vs_logJ"]["slope"],
        "elapsed_s": round(elapsed, 2),
    }
    print(json.dumps(compact_out, sort_keys=True))


if __name__ == "__main__":
    main()
