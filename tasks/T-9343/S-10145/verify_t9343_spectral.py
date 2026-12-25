#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9343 (D-09):
Exact DFT Cayley spectral gap |lambda_2| over Z/1013Z for Teske L-adding walks
(L in {4, 8, 16, 32}, 10 seeded branch tables) on certified prime-order curve
E/F_1009 : y^2 = x^3 + x + 14 (r = 1013), paired with 200 empirical Pollard-rho
solves per L (800 total verified solves)."""

import json
import math
import random
import sys
import time

SEED = 9343
P = 1009
A = 1
B = 14
R_EXPECTED = 1013
L_VALUES = (4, 8, 16, 32)
N_TABLES = 10
N_SOLVES_PER_L = 200


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def legendre(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def exact_order_legendre(a: int, b: int, p: int) -> int:
    total = p + 1
    for x in range(p):
        total += legendre((x * x * x + a * x + b) % p, p)
    return total


def ec_add(P1, P2, a: int, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(Pt, p: int):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def ec_mul(k: int, Pt, a: int, p: int):
    # Intentionally NO k %= r so [1013]G = O and [n]G = Q are genuinely checked.
    assert k >= 0
    res = None
    acc = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, a, p)
        acc = ec_add(acc, acc, a, p)
        k >>= 1
    return res


def exact_cayley_lambda2(offsets, r: int, cos_tab, sin_tab) -> float:
    """Exact second-largest eigenvalue modulus |lambda_2| of Cayley operator
    T_L = (1/L) sum_{j=1}^L S_{c_j} over Z/rZ via exact DFT over all k = 1..r-1."""
    L = len(offsets)
    inv_L = 1.0 / L
    max_mod = 0.0
    for k in range(1, r):
        re = 0.0
        im = 0.0
        for c in offsets:
            idx = (k * c) % r
            re += cos_tab[idx]
            im += sin_tab[idx]
        mod = math.hypot(re, im) * inv_L
        if mod > max_mod:
            max_mod = mod
    return max_mod


def teske_rho_solve(G, Q, r: int, a: int, p: int, L: int, rng: random.Random):
    """Exact deterministic Teske L-adding walk (partition x mod L) measuring total
    group additions until a non-degenerate collision extracts discrete log n."""
    # Sample L distinct branch steps M_j = [u_j]G + [v_j]Q
    branches = []
    for _ in range(L):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        M = ec_add(ec_mul(u, G, a, p), ec_mul(v, Q, a, p), a, p)
        while M is None:
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            M = ec_add(ec_mul(u, G, a, p), ec_mul(v, Q, a, p), a, p)
        branches.append((M, u, v))

    total_ops = 0
    for _attempt in range(64):
        seen = {}
        cur_a = rng.randrange(1, r)
        cur_b = rng.randrange(1, r)
        cur = ec_add(ec_mul(cur_a, G, a, p), ec_mul(cur_b, Q, a, p), a, p)
        while cur is None:
            cur_a = rng.randrange(1, r)
            cur_b = rng.randrange(1, r)
            cur = ec_add(ec_mul(cur_a, G, a, p), ec_mul(cur_b, Q, a, p), a, p)

        while True:
            if cur in seen:
                prev_a, prev_b = seen[cur]
                db = (prev_b - cur_b) % r
                if db != 0:
                    n = ((cur_a - prev_a) * pow(db, -1, r)) % r
                    return n, total_ops
                # Degenerate cycle (zero-sum loop in branch offsets): restart & count ops
                break
            seen[cur] = (cur_a, cur_b)
            idx = 0 if cur is None else (cur[0] % L)
            M, u, v = branches[idx]
            cur = ec_add(cur, M, a, p)
            cur_a = (cur_a + u) % r
            cur_b = (cur_b + v) % r
            total_ops += 1
    raise RuntimeError(f"Teske L={L} rho exceeded restart limit")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    # 1. Certify E/F_1009 : y^2 = x^3 + x + 14 has exact prime order r = 1013
    assert is_prime(P)
    assert (4 * pow(A, 3, P) + 27 * B * B) % P != 0
    r = exact_order_legendre(A, B, P)
    assert r == R_EXPECTED and is_prime(r)
    assert abs(P + 1 - r) <= 2 * math.isqrt(P)

    # Find smallest-x generator G
    G = None
    for x in range(1, P):
        y = tonelli_shanks((x * x * x + A * x + B) % P, P)
        if y is not None and y != 0:
            G = (x, y)
            break
    assert G is not None
    assert ec_mul(r, G, A, P) is None
    assert ec_mul(r - 1, G, A, P) == ec_neg(G, P)

    # Precompute exact cos/sin table for DFT over Z/1013Z
    two_pi_over_r = 2.0 * math.pi / r
    cos_tab = [math.cos(two_pi_over_r * j) for j in range(r)]
    sin_tab = [math.sin(two_pi_over_r * j) for j in range(r)]

    ideal_birthday = math.sqrt(math.pi * r / 2.0)
    violations = 0
    stats = {}

    for L in L_VALUES:
        # 2. Exact DFT spectral gaps |lambda_2| across 10 seeded distinct branch tables
        lam2_list = []
        for _ in range(N_TABLES):
            offsets = rng.sample(range(1, r), L)
            lam2_list.append(exact_cayley_lambda2(offsets, r, cos_tab, sin_tab))

        # 3. 200 empirical Teske L-adding Pollard-rho solves on E(F_1009)
        ops_list = []
        for _ in range(N_SOLVES_PER_L):
            n = rng.randrange(1, r)
            Q = ec_mul(n, G, A, P)
            n_rec, ops = teske_rho_solve(G, Q, r, A, P, L, rng)
            if n_rec != n or ec_mul(n_rec, G, A, P) != Q:
                violations += 1
            ops_list.append(ops)

        mean_lam2 = sum(lam2_list) / len(lam2_list)
        mean_ops = sum(ops_list) / len(ops_list)
        defect = mean_ops / ideal_birthday
        stats[L] = {
            "mean_lam2": mean_lam2,
            "min_lam2": min(lam2_list),
            "max_lam2": max(lam2_list),
            "mean_ops": mean_ops,
            "defect_ratio": defect,
        }
        print(
            f"[L={L:2d}] mean|lam2|={mean_lam2:.4f} (range {min(lam2_list):.4f}..{max(lam2_list):.4f}) "
            f"mean_ops={mean_ops:.2f} defect={defect:.4f}x",
            file=sys.stderr,
        )

    supports = (stats[16]["mean_lam2"] <= 0.65) and (stats[4]["mean_lam2"] >= 0.75)

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9343_spectral.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "p": P,
        "a": A,
        "b": B,
        "r": r,
        "generator_x": G[0],
        "generator_y": G[1],
        "tables_per_L": N_TABLES,
        "solves_per_L": N_SOLVES_PER_L,
        "total_solves_verified": N_SOLVES_PER_L * len(L_VALUES),
        "ideal_birthday_sqrt_pi_r_over_2": round(ideal_birthday, 4),
        "mean_lambda2_L4": round(stats[4]["mean_lam2"], 4),
        "mean_lambda2_L8": round(stats[8]["mean_lam2"], 4),
        "mean_lambda2_L16": round(stats[16]["mean_lam2"], 4),
        "mean_lambda2_L32": round(stats[32]["mean_lam2"], 4),
        "mean_ops_L4": round(stats[4]["mean_ops"], 4),
        "mean_ops_L8": round(stats[8]["mean_ops"], 4),
        "mean_ops_L16": round(stats[16]["mean_ops"], 4),
        "mean_ops_L32": round(stats[32]["mean_ops"], 4),
        "mixing_defect_L4": round(stats[4]["defect_ratio"], 4),
        "mixing_defect_L8": round(stats[8]["defect_ratio"], 4),
        "mixing_defect_L16": round(stats[16]["defect_ratio"], 4),
        "mixing_defect_L32": round(stats[32]["defect_ratio"], 4),
        "hypothesis_supported": supports,
        "verdict": "supports" if supports else "refutes",
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
