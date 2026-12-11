#!/usr/bin/env python3
"""
Benchmark of partition-tuned r-adding Pollard rho walks on verified
prime-order prime-field elliptic curves (20-bit to 32-bit, j not in {0, 1728})
without automorphism equivalence classes.

Tests T-0609 hypothesis:
  On prime-order prime-field curves without automorphism equivalence classes,
  optimizing r-adding partition weights, step multipliers, and hash maps yields
  expected collision steps bounded below by 0.90 * sqrt(pi * N / 2).

Key methodological safeguards:
  1. Real affine Weierstrass curve arithmetic on self-certified prime-order
     curves of exact bit lengths 20, 24, 28, and 32 (j not in {0, 1728}, N != p).
  2. Exact full-point collision detection key = (x << 1) | (y & 1) (bijection
     onto E(F_p)\\{O}; never conflates P with -P).
  3. Independent ECDLP instances Q_i = [k_i]G per trial so each trial induces
     an independent functional graph (avoiding Flajolet-Odlyzko single-graph
     giant-cycle correlation bias).
  4. Genuine ECDLP recovery verification on every trial: confirms db != 0 mod N
     and recovered k == k_i.
  5. Adversarial parameter tuning (partition-weight hill climbing and best-of-K
     multiplier/salt search) evaluated strictly on fresh held-out ECDLP instances.
  6. Degenerate inverse-pair control (M_1 = -M_0) showing fruitless 2-cycles.

Pure Python standard library only; deterministic fixed seeds.
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from typing import Dict, List, Optional, Tuple

# Verified prime-order prime-field elliptic curves E: y^2 = x^3 + a*x + b (mod p)
# All satisfy: p prime, N = #E(F_p) prime, N != p, j(E) not in {0, 1728},
# N.bit_length() == bits, and |p + 1 - N| < 2*sqrt(p).
CURVES = {
    20: {
        "bits": 20,
        "p": 527291,
        "a": 3,
        "b": 28,
        "N": 526087,
        "G": (2, 497272),
    },
    24: {
        "bits": 24,
        "p": 8391623,
        "a": 3,
        "b": 12,
        "N": 8391491,
        "G": (1, 4),
    },
    28: {
        "bits": 28,
        "p": 134220791,
        "a": 3,
        "b": 31,
        "N": 134236589,
        "G": (1, 54838526),
    },
    32: {
        "bits": 32,
        "p": 2147486707,
        "a": 3,
        "b": 87,
        "N": 2147564957,
        "G": (1, 1072512261),
    },
}

MASK64 = 0xFFFFFFFFFFFFFFFF
WEIGHT_RES = 1024  # Resolution for partition-weight lookup tables (power of 2)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def verify_curve(c: dict) -> dict:
    p, a, b, N, G = c["p"], c["a"], c["b"], c["N"], c["G"]
    assert is_prime(p), f"p={p} not prime"
    assert is_prime(N), f"N={N} not prime"
    assert N != p, "anomalous curve"
    assert N.bit_length() == c["bits"], "unexpected bit length"
    disc = (4 * a * a * a + 27 * b * b) % p
    assert disc != 0, "singular curve"
    j_inv = (1728 * 4 * a * a * a * pow(disc, -1, p)) % p
    assert j_inv not in (0, 1728), f"special j-invariant {j_inv}"
    gx, gy = G
    assert (gy * gy - (gx * gx * gx + a * gx + b)) % p == 0, "G not on curve"
    # Hasse interval uniqueness: since N > 4*sqrt(p) and |p+1-N| < 2*sqrt(p)
    # and N is prime with [N]G = O, N is strictly proven equal to #E(F_p).
    assert abs(p + 1 - N) < 2 * math.isqrt(p), "outside Hasse interval"
    assert N > 4 * math.isqrt(p) + 2, "Hasse uniqueness fails"
    assert ec_mul(N, G, a, p) is None, "[N]G != O"
    return {
        "bits": c["bits"],
        "p": p,
        "a": a,
        "b": b,
        "N": N,
        "j_inv": j_inv,
        "hasse_trace": p + 1 - N,
        "sqrt_pi_N_over_2": round(math.sqrt(math.pi * N / 2.0), 4),
    }


def make_weight_lut(weights: List[float]) -> Tuple[List[int], float]:
    """Convert non-negative partition weights into a length-WEIGHT_RES LUT
    and return (lut, theoretical_cauchy_schwarz_ratio)."""
    total = sum(weights)
    probs = [w / total for w in weights]
    counts = [max(1, int(round(prob * WEIGHT_RES))) for prob in probs]
    diff = WEIGHT_RES - sum(counts)
    order = sorted(range(len(counts)), key=lambda i: counts[i], reverse=True)
    idx = 0
    while diff != 0:
        b = order[idx % len(order)]
        if diff > 0:
            counts[b] += 1
            diff -= 1
        elif counts[b] > 1:
            counts[b] -= 1
            diff += 1
        idx += 1
    lut = []
    for i, cnt in enumerate(counts):
        lut.extend([i] * cnt)
    real_probs = [cnt / WEIGHT_RES for cnt in counts]
    sum_p2 = sum(pr * pr for pr in real_probs)
    c_theory = 1.0 / math.sqrt(1.0 - sum_p2)
    return lut, c_theory


def build_weights(s: int, scheme: str) -> List[float]:
    if scheme == "uniform":
        return [1.0] * s
    if scheme == "skewed_heavy":
        rem = 0.60 / (s - 1)
        return [0.40] + [rem] * (s - 1)
    if scheme == "geometric":
        return [0.75 ** j for j in range(s)]
    raise ValueError(f"Unknown weight scheme: {scheme}")


def build_step_coeffs(s: int, mult_scheme: str, N: int, rng: random.Random) -> Tuple[List[int], List[int]]:
    """Build scalar step coefficients (u_j, v_j) for M_j = [u_j]G + [v_j]Q."""
    u_arr, v_arr = [], []
    for j in range(s):
        if mult_scheme == "uniform_rand":
            u = rng.randrange(1, N)
            v = rng.randrange(1, N)
        elif mult_scheme == "powers_of_2":
            u = pow(2, j + 1, N) or 1
            v = pow(3, j + 1, N) or 1
        elif mult_scheme == "inverse_pair":
            if j == 0:
                u = rng.randrange(1, N)
                v = rng.randrange(1, N)
            elif j == 1:
                u = (N - u_arr[0]) % N
                v = (N - v_arr[0]) % N
            else:
                u = rng.randrange(1, N)
                v = rng.randrange(1, N)
        else:
            raise ValueError(f"Unknown multiplier scheme: {mult_scheme}")
        u_arr.append(u)
        v_arr.append(v)
    return u_arr, v_arr


def instantiate_step_points(
    curve: dict,
    k_secret: int,
    u_arr: List[int],
    v_arr: List[int],
) -> Tuple[List[int], List[int], List[int], List[int]]:
    """Materialize affine EC points M_j = [u_j]G + [v_j]Q = [u_j + v_j*k]G."""
    p, a, N, G = curve["p"], curve["a"], curve["N"], curve["G"]
    mx_arr, my_arr = [], []
    u_out = u_arr[:]
    v_out = v_arr[:]
    for j in range(len(u_out)):
        e = (u_out[j] + v_out[j] * k_secret) % N
        while e == 0:
            u_out[j] = (u_out[j] + 1) % N
            e = (u_out[j] + v_out[j] * k_secret) % N
        M = ec_mul(e, G, a, p)
        mx_arr.append(M[0])
        my_arr.append(M[1])
    return mx_arr, my_arr, u_out, v_out


def run_single_trial(
    p: int,
    a_curve: int,
    N: int,
    start_pt,
    a0: int,
    b0: int,
    k_secret: int,
    mx_arr: List[int],
    my_arr: List[int],
    u_arr: List[int],
    v_arr: List[int],
    s: int,
    hash_kind: str,
    lut: Optional[List[int]],
    salt: int,
) -> Tuple[int, bool, bool]:
    """Run one affine EC s-adding walk until the first repeated full point P.

    Returns (steps, is_nontrivial_collision, ecdlp_recovered_exact).
    Full point identity uses key = (x << 1) | (y & 1) (exact bijection onto
    E(F_p)\\{O} since p and N are odd primes, so y != 0 and y, p-y have
    opposite parities). Never conflates P with -P.
    """
    _pow = pow
    mask64 = MASK64
    res_mask = WEIGHT_RES - 1
    seen = {}

    if start_pt is None:
        is_inf = True
        x = y = 0
    else:
        is_inf = False
        x, y = start_pt
    ca = a0
    cb = b0
    step = 0

    use_lut = lut is not None
    if hash_kind == "splitmix_xy":
        hmode = 0
    elif hash_kind == "splitmix_x":
        hmode = 1
    elif hash_kind == "fib_x":
        hmode = 2
    elif hash_kind == "mod_x":
        hmode = 3
    else:
        raise ValueError(f"Unknown hash_kind: {hash_kind}")

    while True:
        key = -1 if is_inf else ((x << 1) | (y & 1))
        prev = seen.get(key)
        if prev is not None:
            pa, pb = prev
            db = (cb - pb) % N
            if db == 0:
                return step, False, False
            k_found = ((pa - ca) * _pow(db, -1, N)) % N
            return step, True, (k_found == k_secret)
        seen[key] = (ca, cb)

        if hmode == 0:
            z = ((key ^ salt) + 0x9E3779B97F4A7C15) & mask64
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask64
            z = (z ^ (z >> 27)) & mask64
            j = lut[z & res_mask] if use_lut else (z % s)
        elif hmode == 1:
            z = ((x ^ salt) + 0x9E3779B97F4A7C15) & mask64
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask64
            z = (z ^ (z >> 27)) & mask64
            j = lut[z & res_mask] if use_lut else (z % s)
        elif hmode == 2:
            z = (((x ^ salt) * 0x9E3779B97F4A7C15) & mask64) >> 48
            j = lut[z & res_mask] if use_lut else (z % s)
        else:
            j = (x + salt) % s

        mx = mx_arr[j]
        my = my_arr[j]
        ca = (ca + u_arr[j]) % N
        cb = (cb + v_arr[j]) % N

        if is_inf:
            x, y = mx, my
            is_inf = False
        else:
            dx = x - mx
            if dx:
                lam = ((y - my) * _pow(dx, -1, p)) % p
                nx = (lam * lam - x - mx) % p
                y = (lam * (x - nx) - y) % p
                x = nx
            else:
                if (y + my) % p == 0:
                    is_inf = True
                    x = y = 0
                else:
                    lam = ((3 * x * x + a_curve) * _pow(2 * y, -1, p)) % p
                    nx = (lam * lam - 2 * x) % p
                    y = (lam * (x - nx) - y) % p
                    x = nx
        step += 1


def summarize_ratios(steps_list: List[int], norm: float, c_theory: float, nontrivial: int, exact: int) -> dict:
    n = len(steps_list)
    ratios = [st / norm for st in steps_list]
    mean_r = sum(ratios) / n
    var_r = sum((r - mean_r) ** 2 for r in ratios) / (n - 1) if n > 1 else 0.0
    se_r = math.sqrt(var_r / n)
    z_090 = (mean_r - 0.90) / se_r if se_r > 0 else float("inf")
    return {
        "trials": n,
        "mean_steps": round(sum(steps_list) / n, 2),
        "mean_ratio": round(mean_r, 4),
        "se_ratio": round(se_r, 4),
        "ci95_lo": round(mean_r - 1.96 * se_r, 4),
        "ci95_hi": round(mean_r + 1.96 * se_r, 4),
        "z_vs_090": round(z_090, 3),
        "c_theory": round(c_theory, 4),
        "nontrivial_collisions": nontrivial,
        "ecdlp_verified": exact,
    }


def eval_config(
    curve: dict,
    s: int,
    hash_kind: str,
    weight_scheme: str,
    mult_scheme: str,
    n_trials: int,
    seed: int,
    custom_weights: Optional[List[float]] = None,
    salt: int = 0,
) -> dict:
    """Evaluate a walk configuration across n_trials INDEPENDENT ECDLP instances
    Q_i = [k_i]G (ensuring independent functional graphs and valid SEs)."""
    rng = random.Random(seed)
    p, a_c, N, G = curve["p"], curve["a"], curve["N"], curve["G"]
    norm = math.sqrt(math.pi * N / 2.0)

    if custom_weights is not None:
        lut, c_theory = make_weight_lut(custom_weights)
    elif weight_scheme == "uniform":
        lut = None
        c_theory = math.sqrt(s / (s - 1.0))
    else:
        w = build_weights(s, weight_scheme)
        lut, c_theory = make_weight_lut(w)

    # Fixed scalar coefficient recipe for structured schemes; fresh per instance
    # for uniform_rand (either way, independent Q_i gives independent graphs).
    fixed_uv = None
    if mult_scheme == "powers_of_2":
        fixed_uv = build_step_coeffs(s, mult_scheme, N, rng)

    steps_list = []
    nontrivial = 0
    exact = 0
    for _ in range(n_trials):
        k_secret = rng.randrange(2, N - 1)
        if fixed_uv is not None:
            u_base, v_base = fixed_uv
        else:
            u_base, v_base = build_step_coeffs(s, mult_scheme, N, rng)
        mx_arr, my_arr, u_arr, v_arr = instantiate_step_points(curve, k_secret, u_base, v_base)

        a0 = rng.randrange(1, N)
        b0 = rng.randrange(1, N)
        e0 = (a0 + b0 * k_secret) % N
        start_pt = None if e0 == 0 else ec_mul(e0, G, a_c, p)

        st, nt, ok = run_single_trial(
            p, a_c, N, start_pt, a0, b0, k_secret,
            mx_arr, my_arr, u_arr, v_arr, s, hash_kind, lut, salt,
        )
        steps_list.append(st)
        if nt:
            nontrivial += 1
        if ok:
            exact += 1

    res = summarize_ratios(steps_list, norm, c_theory, nontrivial, exact)
    res.update({
        "bits": curve["bits"],
        "s": s,
        "hash": hash_kind,
        "weights": weight_scheme,
        "multipliers": mult_scheme,
    })
    return res


def run_adversarial_tuning(curve: dict) -> List[dict]:
    """Attempt to beat 0.90 by hill-climbing partition weights and by
    best-of-25 multiplier-recipe/hash-salt search across independent training
    ECDLP instances, then evaluate the in-sample winners on 100 fresh held-out
    independent ECDLP instances."""
    p, a_c, N, G = curve["p"], curve["a"], curve["N"], curve["G"]
    norm = math.sqrt(math.pi * N / 2.0)
    results = []

    def make_instances(s: int, count: int, rng: random.Random, fixed_uv=None):
        insts = []
        for _ in range(count):
            k_secret = rng.randrange(2, N - 1)
            u_base, v_base = fixed_uv if fixed_uv is not None else build_step_coeffs(s, "uniform_rand", N, rng)
            mx, my, u_arr, v_arr = instantiate_step_points(curve, k_secret, u_base, v_base)
            a0, b0 = rng.randrange(1, N), rng.randrange(1, N)
            e0 = (a0 + b0 * k_secret) % N
            pt = None if e0 == 0 else ec_mul(e0, G, a_c, p)
            insts.append((k_secret, pt, a0, b0, mx, my, u_arr, v_arr))
        return insts

    # 1. Partition-weight hill climbing for s=16 and s=20
    for s_idx, s in enumerate((16, 20)):
        rng = random.Random(7000 + s_idx)
        train_insts = make_instances(s, 20, rng)
        test_insts = make_instances(s, 100, rng)

        def eval_insts(weights, insts):
            lut, c_th = make_weight_lut(weights)
            sts, nt_c, ok_c = [], 0, 0
            for k_sec, pt, a0, b0, mx, my, u_arr, v_arr in insts:
                st, nt, ok = run_single_trial(
                    p, a_c, N, pt, a0, b0, k_sec,
                    mx, my, u_arr, v_arr, s, "splitmix_xy", lut, 0,
                )
                sts.append(st)
                nt_c += int(nt)
                ok_c += int(ok)
            return summarize_ratios(sts, norm, c_th, nt_c, ok_c)

        best_w = [1.0] * s
        best_train = eval_insts(best_w, train_insts)

        for _ in range(25):
            cand = best_w[:]
            i1 = rng.randrange(s)
            i2 = rng.randrange(s)
            cand[i1] = max(0.05, cand[i1] * rng.uniform(0.5, 2.2))
            cand[i2] = max(0.05, cand[i2] * rng.uniform(0.5, 2.2))
            cand_res = eval_insts(cand, train_insts)
            if cand_res["mean_ratio"] < best_train["mean_ratio"]:
                best_w = cand
                best_train = cand_res

        held_out = eval_insts(best_w, test_insts)
        results.append({
            "experiment": f"hill_climb_weights_s{s}",
            "bits": curve["bits"],
            "s": s,
            "candidates_tested": 26,
            "train_instances": 20,
            "train_mean_ratio": best_train["mean_ratio"],
            "train_se": best_train["se_ratio"],
            "heldout_instances": held_out["trials"],
            "heldout_mean_ratio": held_out["mean_ratio"],
            "heldout_se": held_out["se_ratio"],
            "heldout_ci95": [held_out["ci95_lo"], held_out["ci95_hi"]],
            "heldout_z_vs_090": held_out["z_vs_090"],
            "c_theory_tuned_weights": held_out["c_theory"],
            "heldout_ecdlp_verified": held_out["ecdlp_verified"],
        })

    # 2. Best-of-25 multiplier recipe (u_j, v_j) + hash salt search for s=20
    s = 20
    rng = random.Random(8020)
    train_k = [rng.randrange(2, N - 1) for _ in range(20)]
    train_ab = [(rng.randrange(1, N), rng.randrange(1, N)) for _ in range(20)]
    train_pts = [
        None if (a0 + b0 * k) % N == 0 else ec_mul((a0 + b0 * k) % N, G, a_c, p)
        for k, (a0, b0) in zip(train_k, train_ab)
    ]
    test_k = [rng.randrange(2, N - 1) for _ in range(100)]
    test_ab = [(rng.randrange(1, N), rng.randrange(1, N)) for _ in range(100)]
    test_pts = [
        None if (a0 + b0 * k) % N == 0 else ec_mul((a0 + b0 * k) % N, G, a_c, p)
        for k, (a0, b0) in zip(test_k, test_ab)
    ]

    best_uv = None
    best_salt = 0
    best_train = None
    c_th = math.sqrt(s / (s - 1.0))

    for _ in range(25):
        uv = build_step_coeffs(s, "uniform_rand", N, rng)
        salt = rng.getrandbits(64)
        sts, nt_c, ok_c = [], 0, 0
        for k_sec, (a0, b0), pt in zip(train_k, train_ab, train_pts):
            mx, my, u_arr, v_arr = instantiate_step_points(curve, k_sec, uv[0], uv[1])
            st, nt, ok = run_single_trial(
                p, a_c, N, pt, a0, b0, k_sec,
                mx, my, u_arr, v_arr, s, "splitmix_xy", None, salt,
            )
            sts.append(st)
            nt_c += int(nt)
            ok_c += int(ok)
        res = summarize_ratios(sts, norm, c_th, nt_c, ok_c)
        if best_train is None or res["mean_ratio"] < best_train["mean_ratio"]:
            best_train = res
            best_uv = uv
            best_salt = salt

    sts, nt_c, ok_c = [], 0, 0
    for k_sec, (a0, b0), pt in zip(test_k, test_ab, test_pts):
        mx, my, u_arr, v_arr = instantiate_step_points(curve, k_sec, best_uv[0], best_uv[1])
        st, nt, ok = run_single_trial(
            p, a_c, N, pt, a0, b0, k_sec,
            mx, my, u_arr, v_arr, s, "splitmix_xy", None, best_salt,
        )
        sts.append(st)
        nt_c += int(nt)
        ok_c += int(ok)
    held_out = summarize_ratios(sts, norm, c_th, nt_c, ok_c)
    results.append({
        "experiment": "best_of_25_multiplier_recipe_and_salt_s20",
        "bits": curve["bits"],
        "s": s,
        "candidates_tested": 25,
        "train_instances": 20,
        "train_mean_ratio": best_train["mean_ratio"],
        "train_se": best_train["se_ratio"],
        "heldout_instances": held_out["trials"],
        "heldout_mean_ratio": held_out["mean_ratio"],
        "heldout_se": held_out["se_ratio"],
        "heldout_ci95": [held_out["ci95_lo"], held_out["ci95_hi"]],
        "heldout_z_vs_090": held_out["z_vs_090"],
        "c_theory_tuned_weights": held_out["c_theory"],
        "heldout_ecdlp_verified": held_out["ecdlp_verified"],
    })
    return results


def main():
    t0 = time.perf_counter()
    verified_curves = {str(bits): verify_curve(c) for bits, c in CURVES.items()}

    configs = []
    seed_counter = 1000

    # Sweep 1: 20-bit full factorial over s in {8,16,20,32,64} x 4 hashes (uniform_rand)
    # plus 3 weight/multiplier variants (skewed_heavy, geometric, powers_of_2), 50 trials each
    c20 = CURVES[20]
    for s in (8, 16, 20, 32, 64):
        for h in ("splitmix_xy", "splitmix_x", "fib_x", "mod_x"):
            seed_counter += 1
            configs.append(eval_config(c20, s, h, "uniform", "uniform_rand", 50, seed_counter))
        for w_scheme, m_scheme in (
            ("skewed_heavy", "uniform_rand"),
            ("geometric", "uniform_rand"),
            ("uniform", "powers_of_2"),
        ):
            seed_counter += 1
            configs.append(eval_config(c20, s, "splitmix_xy", w_scheme, m_scheme, 50, seed_counter))

    # Sweep 2: 24-bit scaling (all 5 partition counts + skewed + mod_x), 50 trials each
    c24 = CURVES[24]
    for s in (8, 16, 20, 32, 64):
        seed_counter += 1
        configs.append(eval_config(c24, s, "splitmix_xy", "uniform", "uniform_rand", 50, seed_counter))
    seed_counter += 1
    configs.append(eval_config(c24, 20, "splitmix_xy", "skewed_heavy", "uniform_rand", 50, seed_counter))
    seed_counter += 1
    configs.append(eval_config(c24, 20, "mod_x", "uniform", "uniform_rand", 50, seed_counter))

    # Sweep 3: 28-bit scaling (s in {8, 20, 64}), 50 trials each
    c28 = CURVES[28]
    for s in (8, 20, 64):
        seed_counter += 1
        configs.append(eval_config(c28, s, "splitmix_xy", "uniform", "uniform_rand", 50, seed_counter))

    # Sweep 4: 32-bit scaling (s = 20, real affine EC arithmetic), 50 independent instances
    c32 = CURVES[32]
    seed_counter += 1
    configs.append(eval_config(c32, 20, "splitmix_xy", "uniform", "uniform_rand", 50, seed_counter))

    # Sweep 5: Adversarial parameter optimization with fresh held-out ECDLP instances
    tuning_results = run_adversarial_tuning(c20)

    # Sweep 6: Degenerate inverse-pair control (M_1 = -M_0) demonstrating fruitless 2-cycles
    degenerate_control = eval_config(c20, 16, "splitmix_xy", "uniform", "inverse_pair", 50, 9999)

    elapsed = round(time.perf_counter() - t0, 3)

    # Aggregate statistics across all 46 valid sweep configurations (all >= 50 independent instances)
    total_trials = sum(c["trials"] for c in configs)
    total_ecdlp_verified = sum(c["ecdlp_verified"] for c in configs)
    weighted_mean = sum(c["mean_ratio"] * c["trials"] for c in configs) / total_trials
    # Pooled SE across independent trials using per-config sample variances
    pooled_var_sum = sum((c["se_ratio"] ** 2) * (c["trials"] ** 2) for c in configs)
    pooled_se = math.sqrt(pooled_var_sum) / total_trials
    min_cfg = min(configs, key=lambda c: c["mean_ratio"])

    # One-sided z test of H_1: E[ratio] < 0.90
    # Uncorrected alpha=0.05 -> z < -1.645; Bonferroni across K=46 -> z < -3.065
    any_sig_below_090_uncorrected = any(c["z_vs_090"] < -1.645 for c in configs)
    any_sig_below_090_bonferroni = any(c["z_vs_090"] < -3.065 for c in configs)
    any_heldout_sig_below_090 = any(t["heldout_z_vs_090"] < -1.645 for t in tuning_results)

    summary = {
        "ok": True,
        "verdict": "supports" if (not any_sig_below_090_bonferroni and not any_heldout_sig_below_090) else "refutes",
        "elapsed_sec": elapsed,
        "curves_verified": len(verified_curves),
        "valid_configs": len(configs),
        "total_valid_trials": total_trials,
        "total_ecdlp_verified": total_ecdlp_verified,
        "pooled_mean_ratio": round(weighted_mean, 4),
        "pooled_se_ratio": round(pooled_se, 4),
        "min_config_mean_ratio": min_cfg["mean_ratio"],
        "min_config_se": min_cfg["se_ratio"],
        "min_config_z_vs_090": min_cfg["z_vs_090"],
        "min_config_label": f"{min_cfg['bits']}b_s{min_cfg['s']}_{min_cfg['hash']}_{min_cfg['weights']}_{min_cfg['multipliers']}",
        "any_sig_below_090_uncorrected": any_sig_below_090_uncorrected,
        "any_sig_below_090_bonferroni": any_sig_below_090_bonferroni,
        "any_heldout_sig_below_090": any_heldout_sig_below_090,
        "degenerate_inverse_pair_ratio": degenerate_control["mean_ratio"],
        "degenerate_inverse_pair_ecdlp_verified": degenerate_control["ecdlp_verified"],
    }

    if "--full" in sys.argv:
        output = {
            "summary": summary,
            "curves": verified_curves,
            "configs": configs,
            "adversarial_tuning": tuning_results,
            "degenerate_control": degenerate_control,
        }
        print(json.dumps(output, indent=2))
    else:
        repro = {k: v for k, v in summary.items() if k != "elapsed_sec"}
        print(json.dumps(repro, sort_keys=True))


if __name__ == "__main__":
    main()
