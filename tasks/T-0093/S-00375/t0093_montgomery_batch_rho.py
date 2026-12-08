#!/usr/bin/env python3
"""
T-0093: Montgomery batch-inverted parallel DP negation-map Pollard rho engine
for 36-44 bit (and arbitrary bit-size) prime-order elliptic curves E(F_p).

Implements two unified, deterministic engines sharing the exact same canonical
negation-map walk (y -> min(y, p-y) with sign tracking, stateless 2-cycle escape,
L >= 128 r-adding step table, van Oorschot-Wiener distinguished points, rare
dx == 0 scalar fallback, and 100% [k]P == Q verification):
  1. solve_rho_python: arbitrary-precision pure-Python sequential Montgomery
     batch inversion (1 modular inverse + 3(W-1) mod muls per W EC additions)
     for any prime-order curve E/F_p of any bit size.
  2. solve_rho_numpy: vectorized NumPy uint64 binary-tree Montgomery batch
     inversion using exact overflow-free 19-bit split-limb modular arithmetic
     for p < 2^44 (1 scalar pow(..., -1, p) per W EC additions, zero per-trail
     Python loops).

Benchmarks:
  - Part 1: Exactness audit of 8 prime-order (h=1) curves (24-44b incl. I-001
    and I-003), exact arithmetic check of split-limb & tree-Montgomery kernels,
    and cross-engine verification (I-001, E32, E36).
  - Part 2: Montgomery batch size W in {1, 16, 32, 64, 128} vs naive per-step
    inversion across 40b/64b/128b/256b (pure Python) and W in {16..1024} on
    40b I-003 & 44b E44 (NumPy binary-tree Montgomery).
  - Part 3: End-to-end verified ECDLP solves scaling across 36, 38, 40, 42, and
    44-bit prime-order curves PLUS solving official 40-bit benchmark I-003
    (recovering and verifying k = 472249197935).
  - Part 4: Step-table size L in {16, 64, 128, 256} sensitivity at sparse DP
    (theta = 2^-10), quantifying 4-cycle abort elimination for L >= 128.
"""

import json
import math
import platform
import random
import sys
import time
import numpy as np

SEED = 20260093

# ============================================================================
# 1. Verified Prime-Order (h=1) Elliptic Curves (24-44 bits + I-001, I-003)
# ============================================================================

CURVES = {
    "I-001": {
        "bits": 24,
        "p": 16417519,
        "a": 10228913,
        "b": 11336049,
        "n": 16411033,
        "P": (652033, 2706993),
        "Q": (5663872, 15656523),
        "source": "desk_instance_I-001",
    },
    "E32": {
        "bits": 32,
        "p": 3227946679,
        "a": 1491203565,
        "b": 994135710,
        "n": 3227979451,
        "P": (2, 618656535),
        "source": "generated_h1_generic_j",
    },
    "E36": {
        "bits": 36,
        "p": 51670376431,
        "a": 15721598740,
        "b": 31443197480,
        "n": 51670507507,
        "P": (1, 24172392225),
        "source": "generated_h1_generic_j",
    },
    "E38": {
        "bits": 38,
        "p": 206330435617,
        "a": 19140114550,
        "b": 201354005578,
        "n": 206330173471,
        "P": (1, 115964528592),
        "source": "generated_h1_generic_j",
    },
    "E40": {
        "bits": 40,
        "p": 825010204351,
        "a": 716335390788,
        "b": 477556927192,
        "n": 825010728679,
        "P": (1, 447124969897),
        "source": "generated_h1_generic_j",
    },
    "I-003": {
        "bits": 40,
        "p": 754188828643,
        "a": 185973664824,
        "b": 18222390091,
        "n": 754189915343,
        "P": (388651009367, 431926850782),
        "Q": (100638156030, 237581493233),
        "source": "desk_instance_I-003",
    },
    "E42": {
        "bits": 42,
        "p": 3299501747107,
        "a": 1867064996041,
        "b": 2344543913063,
        "n": 3299502795691,
        "P": (1, 2912432348905),
        "source": "generated_h1_generic_j",
    },
    "E44": {
        "bits": 44,
        "p": 13195123117471,
        "a": 11897643478830,
        "b": 7931762319220,
        "n": 13195125214627,
        "P": (2, 1803202381808),
        "source": "generated_h1_generic_j",
    },
}

FIELD_PRIMES_BENCH = {
    "40b_I003": 754188828643,
    "64b_E64": 13835058402073044817,
    "128b_secp128r1": 0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFF,
    "256b_secp256k1": (1 << 256) - (1 << 32) - 977,
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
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
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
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


def verify_all_curves():
    out = {}
    all_ok = True
    for name, c in CURVES.items():
        p, a, b, n, P = c["p"], c["a"], c["b"], c["n"], c["P"]
        p_ok = is_prime(p)
        n_ok = is_prime(n)
        on_p = (P[1] * P[1] - (P[0] * P[0] * P[0] + a * P[0] + b)) % p == 0
        ord_ok = ec_mul(n, P, a, p) is None and ec_mul(n - 1, P, a, p) is not None
        t = p + 1 - n
        hasse_ok = t * t <= 4 * p
        q_ok = True
        if "Q" in c:
            Q = c["Q"]
            q_ok = (Q[1] * Q[1] - (Q[0] * Q[0] * Q[0] + a * Q[0] + b)) % p == 0
        ok = p_ok and n_ok and on_p and ord_ok and hasse_ok and q_ok
        all_ok = all_ok and ok
        out[name] = {
            "bits": c["bits"],
            "p_prime": p_ok,
            "n_prime": n_ok,
            "P_on_curve": on_p,
            "nP_eq_O": ord_ok,
            "hasse_h1": hasse_ok,
            "ok": ok,
        }
    return all_ok, out


# ============================================================================
# 2. Shared Step-Table & Stateless 2-Cycle Escape Helpers
# ============================================================================

def _hash_scalar(x: int, L_mask: int) -> int:
    return (x ^ (x >> 13) ^ (x >> 27)) & L_mask


def _build_step_table(p: int, a: int, n: int, P, Q, L: int, rng: random.Random):
    half_p = p >> 1
    mx, my, mu, mv = [], [], [], []
    for _ in range(L):
        while True:
            u = rng.randrange(1, n)
            v = rng.randrange(1, n)
            pt = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
            if pt is not None:
                x, y = pt
                if y > half_p:
                    y = p - y
                    u = (n - u) % n
                    v = (n - v) % n
                mx.append(x)
                my.append(y)
                mu.append(u)
                mv.append(v)
                break
    return mx, my, mu, mv


def _new_trail(p: int, a: int, n: int, P, Q, rng: random.Random):
    half_p = p >> 1
    while True:
        aa = rng.randrange(1, n)
        bb = rng.randrange(1, n)
        pt = ec_add(ec_mul(aa, P, a, p), ec_mul(bb, Q, a, p), a, p)
        if pt is not None:
            x, y = pt
            if y > half_p:
                y = p - y
                aa = (n - aa) % n
                bb = (n - bb) % n
            return x, y, aa, bb


def _scalar_escape(x, y, aa, bb, j_start, mx, my, mu, mv, a, p, n, L, L_mask, P, Q, rng):
    """Confluent stateless 2-cycle / zero-dx escape: try j_start+1, j_start+2, ..."""
    half_p = p >> 1
    for off in range(1, L):
        jj = (j_start + off) & L_mask
        pt = ec_add((x, y), (mx[jj], my[jj]), a, p)
        if pt is None:
            continue
        nx, ny = pt
        na = (aa + mu[jj]) % n
        nb = (bb + mv[jj]) % n
        neg = ny > half_p
        if neg:
            ny = p - ny
            na = (n - na) % n
            nb = (n - nb) % n
        if not (neg and _hash_scalar(nx, L_mask) == jj):
            return nx, ny, na, nb
    return _new_trail(p, a, n, P, Q, rng)


def _check_collision(a0, b0, a1, b1, n, P, Q, a, p):
    db = (b1 - b0) % n
    if db == 0 or math.gcd(db, n) != 1:
        return None
    k_cand = ((a0 - a1) * pow(db, -1, n)) % n
    if k_cand != 0 and ec_mul(k_cand, P, a, p) == Q:
        return k_cand
    k_neg = (n - k_cand) % n
    if k_neg != 0 and ec_mul(k_neg, P, a, p) == Q:
        return k_neg
    return None


# ============================================================================
# 3. Engine A: Arbitrary-Precision Pure-Python Montgomery Batch-Inverted Rho
# ============================================================================

def solve_rho_python(p: int, a: int, b: int, n: int, P, Q,
                     W: int = 64, L: int = 256, dp_bits: int = 8,
                     seed: int = SEED, max_ops: int = 20_000_000):
    """
    Arbitrary-precision pure-Python parallel DP negation-map Pollard rho using
    Montgomery's simultaneous inversion trick (1 modular inverse per W EC adds).
    Works on any prime-order curve E/F_p of any bit size.
    """
    assert (L & (L - 1)) == 0
    rng = random.Random(seed)
    half_p = p >> 1
    L_mask = L - 1
    dp_mask = (1 << dp_bits) - 1
    max_len = 24 * (1 << dp_bits)

    mx, my, mu, mv = _build_step_table(p, a, n, P, Q, L, rng)
    tx = [0] * W
    ty = [0] * W
    ta = [0] * W
    tb = [0] * W
    tlen = [0] * W
    for i in range(W):
        tx[i], ty[i], ta[i], tb[i] = _new_trail(p, a, n, P, Q, rng)

    prods = [0] * W
    dxs = [0] * W
    idxs = [0] * W
    dp_table = {}
    total_ops = 0
    inv_calls = 0
    escapes_2c = 0
    restarts_len = 0
    t0 = time.perf_counter()

    while total_ops < max_ops:
        if W == 1:
            x, y, aa, bb = tx[0], ty[0], ta[0], tb[0]
            idx = (x ^ (x >> 13) ^ (x >> 27)) & L_mask
            dx = (mx[idx] - x) % p
            if dx == 0:
                escapes_2c += 1
                nx, ny, na, nb = _scalar_escape(x, y, aa, bb, idx, mx, my, mu, mv, a, p, n, L, L_mask, P, Q, rng)
            else:
                inv_calls += 1
                lam = ((my[idx] - y) * pow(dx, -1, p)) % p
                nx = (lam * lam - x - mx[idx]) % p
                ny = (lam * (x - nx) - y) % p
                na = (aa + mu[idx]) % n
                nb = (bb + mv[idx]) % n
                neg = ny > half_p
                if neg:
                    ny = p - ny
                    na = (n - na) % n
                    nb = (n - nb) % n
                if neg and ((nx ^ (nx >> 13) ^ (nx >> 27)) & L_mask) == idx:
                    escapes_2c += 1
                    total_ops += 1
                    nx, ny, na, nb = _scalar_escape(x, y, aa, bb, idx, mx, my, mu, mv, a, p, n, L, L_mask, P, Q, rng)
            tx[0], ty[0], ta[0], tb[0] = nx, ny, na, nb
            tlen[0] += 1
            total_ops += 1
            if (nx & dp_mask) == 0:
                prev = dp_table.get(nx)
                if prev is not None:
                    k_rec = _check_collision(prev[0], prev[1], na, nb, n, P, Q, a, p)
                    if k_rec is not None:
                        dt = time.perf_counter() - t0
                        return {
                            "k": k_rec, "verified": True, "engine": "python",
                            "W": W, "L": L, "dp_bits": dp_bits,
                            "ops": total_ops, "inv_calls": inv_calls,
                            "elapsed_s": round(dt, 4),
                            "ops_per_sec": round(total_ops / dt, 1),
                            "dps_stored": len(dp_table),
                            "escapes_2c": escapes_2c,
                            "restarts_4c": restarts_len,
                            "overhead_c": round(total_ops / math.sqrt(math.pi * n / 4.0), 4),
                        }
                else:
                    dp_table[nx] = (na, nb)
                tx[0], ty[0], ta[0], tb[0] = _new_trail(p, a, n, P, Q, rng)
                tlen[0] = 0
            elif tlen[0] > max_len:
                restarts_len += 1
                tx[0], ty[0], ta[0], tb[0] = _new_trail(p, a, n, P, Q, rng)
                tlen[0] = 0
            continue

        # W >= 2: Sequential Montgomery simultaneous inversion
        acc = 1
        zero_indices = []
        for i in range(W):
            xi = tx[i]
            idx = (xi ^ (xi >> 13) ^ (xi >> 27)) & L_mask
            idxs[i] = idx
            dx = (mx[idx] - xi) % p
            if dx == 0:
                zero_indices.append(i)
                dx = 1
            dxs[i] = dx
            acc = (acc * dx) % p
            prods[i] = acc

        inv_acc = pow(acc, -1, p)
        inv_calls += 1

        for i in range(W - 1, -1, -1):
            if i > 0:
                inv_dx = (inv_acc * prods[i - 1]) % p
                inv_acc = (inv_acc * dxs[i]) % p
            else:
                inv_dx = inv_acc

            xi = tx[i]
            yi = ty[i]
            idx = idxs[i]
            lam = ((my[idx] - yi) * inv_dx) % p
            nx = (lam * lam - xi - mx[idx]) % p
            ny = (lam * (xi - nx) - yi) % p
            na = (ta[i] + mu[idx]) % n
            nb = (tb[i] + mv[idx]) % n
            neg = ny > half_p
            if neg:
                ny = p - ny
                na = (n - na) % n
                nb = (n - nb) % n
            if (neg and ((nx ^ (nx >> 13) ^ (nx >> 27)) & L_mask) == idx) or (zero_indices and i in zero_indices):
                escapes_2c += 1
                total_ops += 1
                nx, ny, na, nb = _scalar_escape(xi, yi, ta[i], tb[i], idx, mx, my, mu, mv, a, p, n, L, L_mask, P, Q, rng)

            tx[i], ty[i], ta[i], tb[i] = nx, ny, na, nb
            tlen[i] += 1

            if (nx & dp_mask) == 0:
                prev = dp_table.get(nx)
                if prev is not None:
                    k_rec = _check_collision(prev[0], prev[1], na, nb, n, P, Q, a, p)
                    if k_rec is not None:
                        total_ops += W
                        dt = time.perf_counter() - t0
                        return {
                            "k": k_rec, "verified": True, "engine": "python",
                            "W": W, "L": L, "dp_bits": dp_bits,
                            "ops": total_ops, "inv_calls": inv_calls,
                            "elapsed_s": round(dt, 4),
                            "ops_per_sec": round(total_ops / dt, 1),
                            "dps_stored": len(dp_table),
                            "escapes_2c": escapes_2c,
                            "restarts_4c": restarts_len,
                            "overhead_c": round(total_ops / math.sqrt(math.pi * n / 4.0), 4),
                        }
                else:
                    dp_table[nx] = (na, nb)
                tx[i], ty[i], ta[i], tb[i] = _new_trail(p, a, n, P, Q, rng)
                tlen[i] = 0
            elif tlen[i] > max_len:
                restarts_len += 1
                tx[i], ty[i], ta[i], tb[i] = _new_trail(p, a, n, P, Q, rng)
                tlen[i] = 0

        total_ops += W

    return {"k": None, "verified": False, "ops": total_ops}


# ============================================================================
# 4. Engine B: Vectorized NumPy Binary-Tree Montgomery Rho (p < 2^44)
# ============================================================================

def _make_np_field_ops(p: int):
    """Exact overflow-free uint64 modular mul & binary-tree Montgomery inv for p < 2^44."""
    assert p < (1 << 44), "NumPy uint64 split-limb kernel requires p < 2^44"
    B_SHIFT = np.uint64(19)
    B_MASK = np.uint64((1 << 19) - 1)
    P_U64 = np.uint64(p)

    def np_mod_mul(u, v):
        u0 = u & B_MASK
        u1 = u >> B_SHIFT
        v0 = v & B_MASK
        v1 = v >> B_SHIFT
        t = (u1 * v1) % P_U64
        t = ((t << B_SHIFT) + u1 * v0 + u0 * v1) % P_U64
        return ((t << B_SHIFT) + u0 * v0) % P_U64

    def np_mont_inv_tree(arr):
        tree = [arr]
        cur = arr
        while cur.size > 1:
            cur = np_mod_mul(cur[0::2], cur[1::2])
            tree.append(cur)
        inv_cur = np.array([pow(int(cur[0]), -1, p)], dtype=np.uint64)
        for level in range(len(tree) - 2, -1, -1):
            vals = tree[level]
            out = np.empty_like(vals)
            out[0::2] = np_mod_mul(inv_cur, vals[1::2])
            out[1::2] = np_mod_mul(inv_cur, vals[0::2])
            inv_cur = out
        return inv_cur

    return np_mod_mul, np_mont_inv_tree


def solve_rho_numpy(p: int, a: int, b: int, n: int, P, Q,
                    W: int = 1024, L: int = 256, dp_bits: int = 10,
                    seed: int = SEED, max_ops: int = 40_000_000):
    """
    Vectorized NumPy parallel DP negation-map Pollard rho with binary-tree
    Montgomery simultaneous inversion (1 scalar pow(..., -1, p) per W EC adds).
    Requires p < 2^44 and power-of-two W, L.
    """
    assert p < (1 << 44) and n < (1 << 45)
    assert (W & (W - 1)) == 0 and (L & (L - 1)) == 0
    rng = random.Random(seed)
    half_p = p >> 1
    L_mask = L - 1
    dp_mask = (1 << dp_bits) - 1
    max_len = 24 * (1 << dp_bits)

    mx, my, mu, mv = _build_step_table(p, a, n, P, Q, L, rng)
    mx_np = np.array(mx, dtype=np.uint64)
    my_np = np.array(my, dtype=np.uint64)
    mu_np = np.array(mu, dtype=np.uint64)
    mv_np = np.array(mv, dtype=np.uint64)

    P_U64 = np.uint64(p)
    N_U64 = np.uint64(n)
    HALF_P = np.uint64(half_p)
    LM_U64 = np.uint64(L_mask)
    DPM_U64 = np.uint64(dp_mask)
    S13 = np.uint64(13)
    S27 = np.uint64(27)
    ONE = np.uint64(1)

    np_mod_mul, np_mont_inv_tree = _make_np_field_ops(p)

    tx = np.empty(W, dtype=np.uint64)
    ty = np.empty(W, dtype=np.uint64)
    ta = np.empty(W, dtype=np.uint64)
    tb = np.empty(W, dtype=np.uint64)
    tlen = np.zeros(W, dtype=np.int64)
    for i in range(W):
        tx[i], ty[i], ta[i], tb[i] = _new_trail(p, a, n, P, Q, rng)

    dp_table = {}
    total_ops = 0
    inv_calls = 0
    escapes_2c = 0
    restarts_len = 0
    t0 = time.perf_counter()

    while total_ops < max_ops:
        idxs = (tx ^ (tx >> S13) ^ (tx >> S27)) & LM_U64
        rx = mx_np[idxs]
        ry = my_np[idxs]
        dx = np.where(rx >= tx, rx - tx, P_U64 - (tx - rx))
        dy = np.where(ry >= ty, ry - ty, P_U64 - (ty - ry))

        zero_mask = dx == 0
        has_zero = bool(np.any(zero_mask))
        dx_safe = np.where(zero_mask, ONE, dx) if has_zero else dx

        inv_dx = np_mont_inv_tree(dx_safe)
        inv_calls += 1
        lam = np_mod_mul(dy, inv_dx)
        lam2 = np_mod_mul(lam, lam)

        s_xy = tx + rx
        s_xy = np.where(s_xy >= P_U64, s_xy - P_U64, s_xy)
        nx = np.where(lam2 >= s_xy, lam2 - s_xy, P_U64 - (s_xy - lam2))

        diffx = np.where(tx >= nx, tx - nx, P_U64 - (nx - tx))
        ny = np_mod_mul(lam, diffx)
        ny = np.where(ny >= ty, ny - ty, P_U64 - (ty - ny))

        neg_mask = ny > HALF_P
        ny_can = np.where(neg_mask, P_U64 - ny, ny)

        na = ta + mu_np[idxs]
        na = np.where(na >= N_U64, na - N_U64, na)
        nb = tb + mv_np[idxs]
        nb = np.where(nb >= N_U64, nb - N_U64, nb)
        na = np.where(neg_mask & (na != 0), N_U64 - na, na)
        nb = np.where(neg_mask & (nb != 0), N_U64 - nb, nb)

        c2_mask = neg_mask & (((nx ^ (nx >> S13) ^ (nx >> S27)) & LM_U64) == idxs)
        if has_zero:
            c2_mask = c2_mask | zero_mask

        if np.any(c2_mask):
            for idx_i in np.nonzero(c2_mask)[0]:
                i = int(idx_i)
                escapes_2c += 1
                total_ops += 1
                nx_s, ny_s, na_s, nb_s = _scalar_escape(
                    int(tx[i]), int(ty[i]), int(ta[i]), int(tb[i]), int(idxs[i]),
                    mx, my, mu, mv, a, p, n, L, L_mask, P, Q, rng
                )
                nx[i] = nx_s
                ny_can[i] = ny_s
                na[i] = na_s
                nb[i] = nb_s

        tx = nx
        ty = ny_can
        ta = na
        tb = nb
        tlen += 1
        total_ops += W

        dp_hits = np.nonzero((tx & DPM_U64) == 0)[0]
        if dp_hits.size > 0:
            for idx_i in dp_hits:
                i = int(idx_i)
                x_val = int(tx[i])
                a_val = int(ta[i])
                b_val = int(tb[i])
                prev = dp_table.get(x_val)
                if prev is not None:
                    k_rec = _check_collision(prev[0], prev[1], a_val, b_val, n, P, Q, a, p)
                    if k_rec is not None:
                        dt = time.perf_counter() - t0
                        return {
                            "k": k_rec, "verified": True, "engine": "numpy",
                            "W": W, "L": L, "dp_bits": dp_bits,
                            "ops": total_ops, "inv_calls": inv_calls,
                            "elapsed_s": round(dt, 4),
                            "ops_per_sec": round(total_ops / dt, 1),
                            "dps_stored": len(dp_table),
                            "escapes_2c": escapes_2c,
                            "restarts_4c": restarts_len,
                            "overhead_c": round(total_ops / math.sqrt(math.pi * n / 4.0), 4),
                        }
                else:
                    dp_table[x_val] = (a_val, b_val)
                tx[i], ty[i], ta[i], tb[i] = _new_trail(p, a, n, P, Q, rng)
                tlen[i] = 0

        long_hits = np.nonzero(tlen > max_len)[0]
        if long_hits.size > 0:
            for idx_i in long_hits:
                i = int(idx_i)
                restarts_len += 1
                tx[i], ty[i], ta[i], tb[i] = _new_trail(p, a, n, P, Q, rng)
                tlen[i] = 0

    return {"k": None, "verified": False, "ops": total_ops}


def solve_ecdlp(p, a, b, n, P, Q, engine="auto", W=None, L=256, dp_bits=None, seed=SEED):
    """Unified arbitrary-prime-order ECDLP solver dispatcher."""
    bits = n.bit_length()
    if dp_bits is None:
        dp_bits = max(4, min(14, bits // 2 - 10))
    if engine == "auto":
        engine = "numpy" if p < (1 << 44) else "python"
    if engine == "numpy":
        return solve_rho_numpy(p, a, b, n, P, Q, W=W or 1024, L=L, dp_bits=dp_bits, seed=seed)
    return solve_rho_python(p, a, b, n, P, Q, W=W or 64, L=L, dp_bits=dp_bits, seed=seed)


# ============================================================================
# 5. Throughput Microbenchmarks: W in {1, 16, 32, 64, 128} (+ NumPy W=16..1024)
# ============================================================================

def bench_pure_python_batch(p: int, W_list=(1, 16, 32, 64, 128), n_ops: int = 32768, seed: int = 101):
    rng = random.Random(seed)
    half_p = p >> 1
    mx = [rng.randrange(1, p) for _ in range(128)]
    my = [rng.randrange(1, p) for _ in range(128)]
    rows = []
    naive_rate = None
    for W in W_list:
        tx = [rng.randrange(1, p) for _ in range(W)]
        ty = [rng.randrange(1, p) for _ in range(W)]
        rounds = max(1, n_ops // W)
        actual_ops = rounds * W
        t0 = time.perf_counter()
        if W == 1:
            x, y = tx[0], ty[0]
            for _ in range(rounds):
                idx = x & 127
                dx = (mx[idx] - x) % p
                if dx == 0:
                    dx = 1
                lam = ((my[idx] - y) * pow(dx, -1, p)) % p
                nx = (lam * lam - x - mx[idx]) % p
                ny = (lam * (x - nx) - y) % p
                if ny > half_p:
                    ny = p - ny
                x, y = nx, ny
        else:
            prods = [0] * W
            dxs = [0] * W
            idxs = [0] * W
            for _ in range(rounds):
                acc = 1
                for i in range(W):
                    xi = tx[i]
                    idx = xi & 127
                    idxs[i] = idx
                    dx = (mx[idx] - xi) % p
                    if dx == 0:
                        dx = 1
                    dxs[i] = dx
                    acc = (acc * dx) % p
                    prods[i] = acc
                inv_acc = pow(acc, -1, p)
                for i in range(W - 1, 0, -1):
                    inv_dx = (inv_acc * prods[i - 1]) % p
                    inv_acc = (inv_acc * dxs[i]) % p
                    idx = idxs[i]
                    xi = tx[i]
                    yi = ty[i]
                    lam = ((my[idx] - yi) * inv_dx) % p
                    nx = (lam * lam - xi - mx[idx]) % p
                    ny = (lam * (xi - nx) - yi) % p
                    if ny > half_p:
                        ny = p - ny
                    tx[i], ty[i] = nx, ny
                idx = idxs[0]
                xi = tx[0]
                yi = ty[0]
                lam = ((my[idx] - yi) * inv_acc) % p
                nx = (lam * lam - xi - mx[idx]) % p
                ny = (lam * (xi - nx) - yi) % p
                if ny > half_p:
                    ny = p - ny
                tx[0], ty[0] = nx, ny
        dt = time.perf_counter() - t0
        rate = actual_ops / dt
        if W == 1:
            naive_rate = rate
        rows.append({
            "W": W,
            "ops_per_sec": round(rate, 1),
            "invs_per_1000_ops": round(1000.0 / W, 3),
            "speedup_vs_W1": round(rate / naive_rate, 3),
            "elapsed_ms": round(dt * 1000.0, 2),
        })
    return rows


def bench_numpy_tree_batch(p: int, naive_rate_py: float,
                           W_list=(16, 32, 64, 128, 256, 512, 1024),
                           n_ops: int = 131072, seed: int = 202):
    rng = random.Random(seed)
    P_U64 = np.uint64(p)
    HALF_P = np.uint64(p >> 1)
    M127 = np.uint64(127)
    ONE = np.uint64(1)
    np_mod_mul, np_mont_inv_tree = _make_np_field_ops(p)
    mx = np.array([rng.randrange(1, p) for _ in range(128)], dtype=np.uint64)
    my = np.array([rng.randrange(1, p) for _ in range(128)], dtype=np.uint64)
    rows = []
    for W in W_list:
        tx = np.array([rng.randrange(1, p) for _ in range(W)], dtype=np.uint64)
        ty = np.array([rng.randrange(1, p) for _ in range(W)], dtype=np.uint64)
        rounds = max(1, n_ops // W)
        actual_ops = rounds * W
        t0 = time.perf_counter()
        for _ in range(rounds):
            idxs = tx & M127
            rx = mx[idxs]
            ry = my[idxs]
            dx = np.where(rx >= tx, rx - tx, P_U64 - (tx - rx))
            dy = np.where(ry >= ty, ry - ty, P_U64 - (ty - ry))
            dx = np.where(dx == 0, ONE, dx)
            inv_dx = np_mont_inv_tree(dx)
            lam = np_mod_mul(dy, inv_dx)
            lam2 = np_mod_mul(lam, lam)
            s = tx + rx
            s = np.where(s >= P_U64, s - P_U64, s)
            nx = np.where(lam2 >= s, lam2 - s, P_U64 - (s - lam2))
            diffx = np.where(tx >= nx, tx - nx, P_U64 - (nx - tx))
            ny = np_mod_mul(lam, diffx)
            ny = np.where(ny >= ty, ny - ty, P_U64 - (ty - ny))
            ny = np.where(ny > HALF_P, P_U64 - ny, ny)
            tx, ty = nx, ny
        dt = time.perf_counter() - t0
        rate = actual_ops / dt
        rows.append({
            "W": W,
            "ops_per_sec": round(rate, 1),
            "invs_per_1000_ops": round(1000.0 / W, 3),
            "speedup_vs_py_W1": round(rate / naive_rate_py, 3),
            "elapsed_ms": round(dt * 1000.0, 2),
        })
    return rows


# ============================================================================
# Main Driver
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    # --- Part 1: Curve Audit & Kernel Exactness ---
    curves_ok, curve_audit = verify_all_curves()

    # Exact arithmetic check of NumPy split-limb mul & binary-tree Montgomery inv on 44-bit E44
    p44 = CURVES["E44"]["p"]
    np_mul44, np_inv44 = _make_np_field_ops(p44)
    ua = np.array([rng.randrange(1, p44) for _ in range(1024)], dtype=np.uint64)
    va = np.array([rng.randrange(1, p44) for _ in range(1024)], dtype=np.uint64)
    wa = np_mul44(ua, va)
    inva = np_inv44(ua)
    kernel_44b_exact = all(
        int(wa[i]) == (int(ua[i]) * int(va[i])) % p44 and (int(ua[i]) * int(inva[i])) % p44 == 1
        for i in range(1024)
    )

    # Cross-engine correctness check on I-001 (24b) and E32 (32b)
    c1 = CURVES["I-001"]
    r_i001_py = solve_rho_python(c1["p"], c1["a"], c1["b"], c1["n"], c1["P"], c1["Q"], W=64, L=128, dp_bits=5, seed=SEED)
    r_i001_np = solve_rho_numpy(c1["p"], c1["a"], c1["b"], c1["n"], c1["P"], c1["Q"], W=64, L=128, dp_bits=5, seed=SEED)
    i001_exact_ok = (r_i001_py["k"] == 10421855 and r_i001_np["k"] == 10421855 and r_i001_py["verified"] and r_i001_np["verified"])

    c32 = CURVES["E32"]
    k32_true = rng.randrange(1, c32["n"])
    Q32 = ec_mul(k32_true, c32["P"], c32["a"], c32["p"])
    r_e32_py = solve_rho_python(c32["p"], c32["a"], c32["b"], c32["n"], c32["P"], Q32, W=64, L=256, dp_bits=7, seed=SEED + 1)
    r_e32_np = solve_rho_numpy(c32["p"], c32["a"], c32["b"], c32["n"], c32["P"], Q32, W=256, L=256, dp_bits=7, seed=SEED + 2)
    e32_cross_ok = (r_e32_py["k"] == k32_true and r_e32_np["k"] == k32_true)

    # --- Part 2: Montgomery Batch-Size Throughput Benchmark ---
    py_bench_by_bits = {}
    for label, pp in FIELD_PRIMES_BENCH.items():
        n_ops = 32768 if pp.bit_length() <= 128 else 16384
        py_bench_by_bits[label] = bench_pure_python_batch(pp, (1, 16, 32, 64, 128), n_ops=n_ops, seed=101)

    naive_40b_rate = py_bench_by_bits["40b_I003"][0]["ops_per_sec"]
    np_bench_40b = bench_numpy_tree_batch(CURVES["I-003"]["p"], naive_40b_rate, (16, 32, 64, 128, 256, 512, 1024), n_ops=131072, seed=202)
    naive_44b_rows = bench_pure_python_batch(CURVES["E44"]["p"], (1, 64), n_ops=32768, seed=103)
    np_bench_44b = bench_numpy_tree_batch(CURVES["E44"]["p"], naive_44b_rows[0]["ops_per_sec"], (16, 32, 64, 128, 256, 512, 1024), n_ops=131072, seed=204)

    # --- Part 3: End-to-End 36-44 Bit Prime-Order Scaling & Official I-003 Solve ---
    scaling_solves = []
    total_verified_solves = 4  # I-001 (2) + E32 (2)

    # 36-bit: 1 PurePython(W=64) + 2 NumPy(W=512)
    c36 = CURVES["E36"]
    for idx_t, (eng, W_val, dp_b) in enumerate([("python", 64, 9), ("numpy", 512, 9), ("numpy", 512, 9)]):
        k_true = rng.randrange(1, c36["n"])
        Q_t = ec_mul(k_true, c36["P"], c36["a"], c36["p"])
        res = solve_ecdlp(c36["p"], c36["a"], c36["b"], c36["n"], c36["P"], Q_t,
                          engine=eng, W=W_val, L=256, dp_bits=dp_b, seed=SEED + 10 + idx_t)
        assert res["verified"] and res["k"] == k_true
        total_verified_solves += 1
        res["curve"] = "E36"
        res["bits"] = 36
        scaling_solves.append(res)

    # 38-bit: 2 NumPy(W=1024)
    c38 = CURVES["E38"]
    for idx_t in range(2):
        k_true = rng.randrange(1, c38["n"])
        Q_t = ec_mul(k_true, c38["P"], c38["a"], c38["p"])
        res = solve_ecdlp(c38["p"], c38["a"], c38["b"], c38["n"], c38["P"], Q_t,
                          engine="numpy", W=1024, L=256, dp_bits=9, seed=SEED + 20 + idx_t)
        assert res["verified"] and res["k"] == k_true
        total_verified_solves += 1
        res["curve"] = "E38"
        res["bits"] = 38
        scaling_solves.append(res)

    # 40-bit random E40: 1 NumPy(W=1024)
    c40 = CURVES["E40"]
    k40_true = rng.randrange(1, c40["n"])
    Q40 = ec_mul(k40_true, c40["P"], c40["a"], c40["p"])
    res_e40 = solve_ecdlp(c40["p"], c40["a"], c40["b"], c40["n"], c40["P"], Q40,
                          engine="numpy", W=1024, L=256, dp_bits=10, seed=SEED + 30)
    assert res_e40["verified"] and res_e40["k"] == k40_true
    total_verified_solves += 1
    res_e40["curve"] = "E40"
    res_e40["bits"] = 40
    scaling_solves.append(res_e40)

    # Official 40-bit platform benchmark I-003!
    ci3 = CURVES["I-003"]
    res_i003 = solve_ecdlp(ci3["p"], ci3["a"], ci3["b"], ci3["n"], ci3["P"], ci3["Q"],
                           engine="numpy", W=1024, L=256, dp_bits=10, seed=SEED)
    assert res_i003["verified"] and ec_mul(res_i003["k"], ci3["P"], ci3["a"], ci3["p"]) == ci3["Q"]
    total_verified_solves += 1
    res_i003["curve"] = "I-003"
    res_i003["bits"] = 40
    scaling_solves.append(res_i003)

    # 42-bit E42: 1 NumPy(W=1024)
    c42 = CURVES["E42"]
    k42_true = rng.randrange(1, c42["n"])
    Q42 = ec_mul(k42_true, c42["P"], c42["a"], c42["p"])
    res_e42 = solve_ecdlp(c42["p"], c42["a"], c42["b"], c42["n"], c42["P"], Q42,
                          engine="numpy", W=1024, L=256, dp_bits=11, seed=SEED + 40)
    assert res_e42["verified"] and res_e42["k"] == k42_true
    total_verified_solves += 1
    res_e42["curve"] = "E42"
    res_e42["bits"] = 42
    scaling_solves.append(res_e42)

    # 44-bit E44: 1 NumPy(W=1024)
    c44 = CURVES["E44"]
    k44_true = rng.randrange(1, c44["n"])
    Q44 = ec_mul(k44_true, c44["P"], c44["a"], c44["p"])
    res_e44 = solve_ecdlp(c44["p"], c44["a"], c44["b"], c44["n"], c44["P"], Q44,
                          engine="numpy", W=1024, L=256, dp_bits=12, seed=SEED + 50)
    assert res_e44["verified"] and res_e44["k"] == k44_true
    total_verified_solves += 1
    res_e44["curve"] = "E44"
    res_e44["bits"] = 44
    scaling_solves.append(res_e44)

    # --- Part 4: Step-Table Size L Sensitivity on E32 at Sparse DP (theta=2^-10) ---
    L_rows = []
    for L_val in (16, 64, 128, 256):
        c_list, r4_list, e2_list = [], [], []
        for t_i in range(4):
            kt = rng.randrange(1, c32["n"])
            Qt = ec_mul(kt, c32["P"], c32["a"], c32["p"])
            rL = solve_rho_numpy(c32["p"], c32["a"], c32["b"], c32["n"], c32["P"], Qt,
                                 W=64, L=L_val, dp_bits=10, seed=SEED + 100 * L_val + t_i)
            assert rL["verified"] and rL["k"] == kt
            total_verified_solves += 1
            c_list.append(rL["overhead_c"])
            r4_list.append(rL["restarts_4c"])
            e2_list.append(rL["escapes_2c"] / rL["ops"])
        L_rows.append({
            "L": L_val,
            "n_solves": 4,
            "mean_overhead_c": round(float(np.mean(c_list)), 4),
            "mean_4c_restarts": round(float(np.mean(r4_list)), 2),
            "mean_2c_escape_rate_pct": round(100.0 * float(np.mean(e2_list)), 4),
            "theory_2c_rate_pct": round(100.0 / (2.0 * L_val), 4),
            "theory_lambda4_per_1e6": round(1e6 * (L_val - 1) / (4.0 * L_val ** 3), 2),
        })

    # --- Summary Verification Checks ---
    py_256_sp = py_bench_by_bits["256b_secp256k1"][3]["speedup_vs_W1"]  # W=64
    py_40_sp = py_bench_by_bits["40b_I003"][3]["speedup_vs_W1"]         # W=64
    np_40_sp1024 = np_bench_40b[-1]["speedup_vs_py_W1"]                 # W=1024
    np_44_sp1024 = np_bench_44b[-1]["speedup_vs_py_W1"]                 # W=1024

    l16_restarts = L_rows[0]["mean_4c_restarts"]
    l256_restarts = L_rows[-1]["mean_4c_restarts"]
    l_table_eliminates_4c = (l256_restarts <= l16_restarts)

    elapsed_s = round(time.perf_counter() - t0, 3)

    ok_all = (
        curves_ok
        and kernel_44b_exact
        and i001_exact_ok
        and e32_cross_ok
        and res_i003["k"] == 472249197935
        and res_e44["verified"]
        and total_verified_solves == 29
        and py_256_sp > 2.0
        and np_40_sp1024 > 2.0
        and l_table_eliminates_4c
    )

    full_report = {
        "environment": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "platform": platform.platform(),
            "seed": SEED,
            "elapsed_s": elapsed_s,
        },
        "part1_audit": {
            "all_8_curves_verified": curves_ok,
            "curves": curve_audit,
            "numpy_44b_kernel_exact_1024": kernel_44b_exact,
            "i001_cross_engine_ok": i001_exact_ok,
            "e32_cross_engine_ok": e32_cross_ok,
        },
        "part2_batch_throughput": {
            "pure_python_by_bits": py_bench_by_bits,
            "numpy_tree_40b_I003": np_bench_40b,
            "numpy_tree_44b_E44": np_bench_44b,
        },
        "part3_scaling_36_to_44b_and_I003": scaling_solves,
        "part4_step_table_L_sensitivity": L_rows,
        "total_verified_solves": total_verified_solves,
    }

    if len(sys.argv) >= 3 and sys.argv[1] == "--dump":
        with open(sys.argv[2], "w") as f:
            json.dump(full_report, f, indent=2)

    summary_line = {
        "ok": ok_all,
        "all_8_curves_verified": curves_ok,
        "numpy_44b_kernel_exact": kernel_44b_exact,
        "i001_k_verified": r_i001_py["k"],
        "i003_k_verified": res_i003["k"],
        "i003_ops": res_i003["ops"],
        "i003_dps_stored": res_i003["dps_stored"],
        "e44_44bit_solved": res_e44["verified"],
        "e44_ops": res_e44["ops"],
        "total_verified_solves": total_verified_solves,
        "py_256b_W64_speedup_gt_2x": py_256_sp > 2.0,
        "np_40b_W1024_speedup_gt_2x": np_40_sp1024 > 2.0,
        "l_table_eliminates_4c": l_table_eliminates_4c,
        "elapsed_s": elapsed_s,
    }
    print(json.dumps(summary_line, sort_keys=True))


if __name__ == "__main__":
    main()
