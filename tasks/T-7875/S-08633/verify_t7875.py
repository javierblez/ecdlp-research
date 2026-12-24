#!/usr/bin/env python3
"""Pure-stdlib deterministic comparison for T-7875 (Shoup-GGM.3 / R988).

Compares Teske 20-adding Pollard-rho walks on 4 inline certified prime-order curves
E / F_p of bit-lengths 16, 18, 20, and 22 against matched trials in Shoup's ideal
Generic Group Model oracle (64-bit bijective SplitMix64 handle encoding) of identical
prime order r:
  - 30 deterministic trials per curve on real E(F_p) (120/120 verified [k]G = Q)
  - 30 matched trials per curve in ideal GGM oracle (120/120 verified secret recovery)
Reports mean steps, std devs, ratio to sqrt(pi*r/2), real/GGM ratio (~1.00 +- 0.10),
Welch two-sample z-score, and fitted log-log scaling slopes (~0.50) in ECDLP_RESULT_JSON.
"""
import json
import math
import random

MASK64 = (1 << 64) - 1

# 4 inline non-anomalous prime-order elliptic curves E: y^2 = x^3 + a*x + b over F_p
CURVES = [
    {"bits": 16, "p": 65521, "a": 1, "b": 80, "r": 65437, "G": (2, 53738)},
    {"bits": 18, "p": 262139, "a": 1, "b": 52, "r": 261439, "G": (3, 249411)},
    {"bits": 20, "p": 1048573, "a": 1, "b": 14, "r": 1048193, "G": (1, 1048569)},
    {"bits": 22, "p": 4194301, "a": 1, "b": 23, "r": 4190411, "G": (1, 4194296)},
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def certify_curve(cfg: dict) -> bool:
    p, a, b, r, G = cfg["p"], cfg["a"], cfg["b"], cfg["r"], cfg["G"]
    if p.bit_length() != cfg["bits"] or r.bit_length() != cfg["bits"]:
        return False
    if not (is_prime(p) and is_prime(r)) or r == p:
        return False
    if (4 * a * a * a + 27 * b * b) % p == 0:
        return False
    if (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p != 0:
        return False
    if ec_mul(r, G, a, p) is not None:
        return False
    # Hasse interval uniqueness: r in [p+1-2*sqrt(p), p+1+2*sqrt(p)] and 2*r > p+1+2*sqrt(p)
    lo = p + 1 - 2 * math.isqrt(p)
    hi = p + 1 + 2 * math.isqrt(p)
    return (lo <= r <= hi) and (2 * r > hi)


def splitmix64_bijection(v: int, k1: int, k2: int) -> int:
    x = (v * k1 + k2) & MASK64
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK64
    x = (x ^ (x >> 31)) & MASK64
    return x


class IdealGGMOracle:
    """Bijective 64-bit Shoup GGM oracle of prime order r."""

    __slots__ = ("r", "_x", "_k1", "_k2", "_h2v")

    def __init__(self, r: int, secret_x: int, rng: random.Random):
        self.r = r
        self._x = secret_x % r
        self._k1 = (rng.getrandbits(64) | 1) & MASK64
        self._k2 = rng.getrandbits(64) & MASK64
        self._h2v = {}

    def _encode(self, v: int) -> int:
        v %= self.r
        h = splitmix64_bijection(v, self._k1, self._k2)
        self._h2v[h] = v
        return h

    def linear(self, a: int, b: int) -> int:
        return self._encode(a + b * self._x)

    def add(self, h1: int, h2: int) -> int:
        return self._encode(self._h2v[h1] + self._h2v[h2])

    def verify(self, guess: int) -> bool:
        return (guess % self.r) == self._x


def solve_curve_teske_rho(cfg: dict, Q, seed: int) -> tuple[int, int]:
    """Teske 20-adding Pollard-rho on real E(F_p) with full collision table.
    Returns (recovered_k, steps)."""
    p, a, r, G = cfg["p"], cfg["a"], cfg["r"], cfg["G"]
    n_branches = 20
    rng = random.Random(seed)
    ca = [rng.randrange(1, r) for _ in range(n_branches)]
    cb = [rng.randrange(1, r) for _ in range(n_branches)]
    jumps = [ec_add(ec_mul(ca[i], G, a, p), ec_mul(cb[i], Q, a, p), a, p) for i in range(n_branches)]

    total_steps = 0
    while True:
        a_cur = rng.randrange(r)
        b_cur = rng.randrange(1, r)
        pt = ec_add(ec_mul(a_cur, G, a, p), ec_mul(b_cur, Q, a, p), a, p)
        seen = {pt: (a_cur, b_cur)}
        while True:
            idx = 0 if pt is None else (pt[0] % n_branches)
            pt = ec_add(pt, jumps[idx], a, p)
            a_cur = (a_cur + ca[idx]) % r
            b_cur = (b_cur + cb[idx]) % r
            total_steps += 1
            prev = seen.get(pt)
            if prev is not None:
                pa, pb = prev
                if pb != b_cur:
                    k = ((a_cur - pa) * pow((pb - b_cur) % r, -1, r)) % r
                    if ec_mul(k, G, a, p) == Q:
                        return k, total_steps
                break  # fruitless cycle: restart walk
            seen[pt] = (a_cur, b_cur)


def solve_ggm_teske_rho(r: int, secret_x: int, seed: int) -> tuple[int, int]:
    """Matched Teske 20-adding Pollard-rho in Shoup's ideal GGM oracle of order r.
    Uses identical (ca, cb) jump coefficients and starting (a0, b0) as real E(F_p),
    differing only in the group representation (64-bit random handle vs x-coordinate).
    Returns (recovered_k, steps)."""
    n_branches = 20
    rng = random.Random(seed)
    ca = [rng.randrange(1, r) for _ in range(n_branches)]
    cb = [rng.randrange(1, r) for _ in range(n_branches)]
    oracle = IdealGGMOracle(r, secret_x, random.Random(seed ^ 0x5A5A5A5A))
    jumps = [oracle.linear(ca[i], cb[i]) for i in range(n_branches)]

    total_steps = 0
    while True:
        a_cur = rng.randrange(r)
        b_cur = rng.randrange(1, r)
        h = oracle.linear(a_cur, b_cur)
        seen = {h: (a_cur, b_cur)}
        while True:
            idx = h % n_branches
            h = oracle.add(h, jumps[idx])
            a_cur = (a_cur + ca[idx]) % r
            b_cur = (b_cur + cb[idx]) % r
            total_steps += 1
            prev = seen.get(h)
            if prev is not None:
                pa, pb = prev
                if pb != b_cur:
                    k = ((a_cur - pa) * pow((pb - b_cur) % r, -1, r)) % r
                    if oracle.verify(k):
                        return k, total_steps
                break  # fruitless cycle: restart walk
            seen[h] = (a_cur, b_cur)


def mean_std(vals: list[int]) -> tuple[float, float]:
    n = len(vals)
    mu = sum(vals) / n
    var = sum((v - mu) ** 2 for v in vals) / (n - 1)
    return mu, math.sqrt(var)


def ols_slope(xs: list[float], ys: list[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main() -> None:
    n_trials = 30
    violations = 0
    real_solved = 0
    ggm_solved = 0
    log_rs = []
    log_real_means = []
    log_ggm_means = []
    ratios = []

    out = {
        "ok": True,
        "violations": 0,
        "curves_tested": len(CURVES),
        "trials_per_curve": n_trials,
        "real_solved": 0,
        "ggm_solved": 0,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    for cidx, cfg in enumerate(CURVES):
        bits = cfg["bits"]
        r = cfg["r"]
        if not certify_curve(cfg):
            violations += 1
            continue

        bday = math.sqrt(math.pi * r / 2.0)
        secret_rng = random.Random(7875000 + bits)
        secrets = [secret_rng.randrange(2, r - 1) for _ in range(n_trials)]

        real_steps = []
        ggm_steps = []
        for tidx, k_true in enumerate(secrets):
            trial_seed = 787500 + cidx * 100 + tidx
            Q = ec_mul(k_true, cfg["G"], cfg["a"], cfg["p"])
            k_real, st_real = solve_curve_teske_rho(cfg, Q, seed=trial_seed)
            if k_real == k_true and ec_mul(k_real, cfg["G"], cfg["a"], cfg["p"]) == Q:
                real_solved += 1
            else:
                violations += 1
            real_steps.append(st_real)

            k_ggm, st_ggm = solve_ggm_teske_rho(r, k_true, seed=trial_seed)
            if k_ggm == k_true:
                ggm_solved += 1
            else:
                violations += 1
            ggm_steps.append(st_ggm)

        mu_real, sd_real = mean_std(real_steps)
        mu_ggm, sd_ggm = mean_std(ggm_steps)
        ratio = mu_real / mu_ggm
        ratios.append(ratio)
        se_diff = math.sqrt((sd_real ** 2 + sd_ggm ** 2) / n_trials)
        welch_z = (mu_real - mu_ggm) / se_diff if se_diff > 0 else 0.0

        log_rs.append(math.log(r))
        log_real_means.append(math.log(mu_real))
        log_ggm_means.append(math.log(mu_ggm))

        out[f"b{bits}_p"] = cfg["p"]
        out[f"b{bits}_r"] = r
        out[f"b{bits}_sqrt_pi_r_2"] = round(bday, 2)
        out[f"b{bits}_real_mean_steps"] = round(mu_real, 2)
        out[f"b{bits}_real_std_steps"] = round(sd_real, 2)
        out[f"b{bits}_real_over_bday"] = round(mu_real / bday, 4)
        out[f"b{bits}_ggm_mean_steps"] = round(mu_ggm, 2)
        out[f"b{bits}_ggm_std_steps"] = round(sd_ggm, 2)
        out[f"b{bits}_ggm_over_bday"] = round(mu_ggm / bday, 4)
        out[f"b{bits}_real_over_ggm"] = round(ratio, 4)
        out[f"b{bits}_welch_z"] = round(welch_z, 4)

    overall_real_over_ggm = sum(ratios) / len(ratios)
    real_slope = ols_slope(log_rs, log_real_means)
    ggm_slope = ols_slope(log_rs, log_ggm_means)

    if not (0.90 <= overall_real_over_ggm <= 1.10):
        violations += 1
    if not (0.45 <= real_slope <= 0.55 and 0.45 <= ggm_slope <= 0.55):
        violations += 1

    out["real_solved"] = real_solved
    out["ggm_solved"] = ggm_solved
    out["overall_real_over_ggm"] = round(overall_real_over_ggm, 4)
    out["real_log_log_slope"] = round(real_slope, 4)
    out["ggm_log_log_slope"] = round(ggm_slope, 4)
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and real_solved == len(CURVES) * n_trials
        and ggm_solved == len(CURVES) * n_trials
    )

    print(
        f"T-7875 Real E(F_p) vs Ideal GGM (16..22-bit, 30 trials/curve): "
        f"real={real_solved}/120, ggm={ggm_solved}/120, "
        f"overall real/GGM={overall_real_over_ggm:.4f}, "
        f"slopes: real={real_slope:.4f}, ggm={ggm_slope:.4f}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
