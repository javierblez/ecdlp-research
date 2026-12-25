#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9267:
  Tests whether Montgomery batch inversion (B = 32) achieves >= 3.0x wall-clock
  step speedup over scalar affine Pollard-rho (calling pow(dx, -1, p)) on
  E: y^2 = x^3 + 7 over F_{16777259} in pure Python stdlib, while verifying
  bit-identical outputs across 64,000 additions and solving 10/10 deterministic
  ECDLP instances with the B = 32 batched DP Pollard-rho solver.

Wall-clock timings and throughput ratios are reported on stderr; the final
ECDLP_RESULT_JSON line contains deterministic, machine-independent metrics and
the threshold verdict (SUPPORTED / REFUTED).
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9267
P = 16777259
B_BATCH = 32
N_BATCH_STEPS = 2000
TOTAL_ADDS = B_BATCH * N_BATCH_STEPS  # 64,000
BENCH_REPEATS = 5
N_ECDLP_TARGETS = 10
P_SECP256K1 = (1 << 256) - (1 << 32) - 977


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


def factorize(n: int):
    fac = {}
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return fac


def ec_add(Pt, Q, p: int):
    if Pt is None:
        return Q
    if Q is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, Pt, p: int):
    """Unreduced double-and-add scalar multiplication (NO k %= r)."""
    if k == 0 or Pt is None:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % p)
        k = -k
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def on_curve(Pt, p: int, b: int = 7) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def bsgs_order(G, p: int):
    hasse = math.isqrt(4 * p)
    n_max = p + 1 + hasse
    m = math.isqrt(n_max) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, G, p)
    step = cur
    giant = step
    for k in range(1, n_max // m + 3):
        if giant in table:
            cand = k * m - table[giant]
            if cand > 0 and ec_mul(cand, G, p) is None:
                n = cand
                for q in factorize(cand):
                    while n % q == 0 and ec_mul(n // q, G, p) is None:
                        n //= q
                return n
        giant = ec_add(giant, step, p)
    return None


def sample_point_p3mod4(rng: random.Random, p: int, b: int = 7):
    while True:
        x = rng.randrange(1, p)
        rhs = (pow(x, 3, p) + b) % p
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs and y != 0:
            if rng.randrange(2):
                y = p - y
            return (x, y)


def run_benchmark_64k(init_x, init_y, steps_x, steps_y, p: int):
    """
    Runs 2,000 batch steps (= 64,000 affine additions) in both B=1 scalar affine
    mode (pow(dx, -1, p)) and B=32 Montgomery batch-inversion mode, verifies
    bit-identical outputs after all 64,000 additions, and returns timing stats.
    """
    B = len(init_x)
    scalar_times = []
    batch_times = []
    fermat_times = []
    bit_identical_all = True
    scalar_inv_count = 0
    batch_inv_count = 0

    for rep in range(BENCH_REPEATS):
        # --- Mode A: B=1 scalar affine stepping with pow(dx, -1, p) ---
        xs1 = list(init_x)
        ys1 = list(init_y)
        t0 = time.perf_counter()
        for _ in range(N_BATCH_STEPS):
            for j in range(B):
                x1 = xs1[j]
                y1 = ys1[j]
                idx = x1 & 15
                x2 = steps_x[idx]
                y2 = steps_y[idx]
                dx = (x2 - x1) % p
                if dx != 0:
                    lam = ((y2 - y1) * pow(dx, -1, p)) % p
                    x3 = (lam * lam - x1 - x2) % p
                    ys1[j] = (lam * (x1 - x3) - y1) % p
                    xs1[j] = x3
                else:
                    lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
                    x3 = (lam * lam - 2 * x1) % p
                    ys1[j] = (lam * (x1 - x3) - y1) % p
                    xs1[j] = x3
        scalar_times.append(time.perf_counter() - t0)
        if rep == 0:
            scalar_inv_count = N_BATCH_STEPS * B

        # --- Mode B: B=32 Montgomery batch inversion ---
        xs2 = list(init_x)
        ys2 = list(init_y)
        pref = [0] * B
        dxs = [0] * B
        sx_arr = [0] * B
        sy_arr = [0] * B
        exc_batches = 0
        t0 = time.perf_counter()
        for _ in range(N_BATCH_STEPS):
            acc = 1
            exceptional = False
            for j in range(B):
                x1 = xs2[j]
                idx = x1 & 15
                x2 = steps_x[idx]
                sx_arr[j] = x2
                sy_arr[j] = steps_y[idx]
                dx = (x2 - x1) % p
                if dx == 0:
                    exceptional = True
                    break
                dxs[j] = dx
                acc = (acc * dx) % p
                pref[j] = acc
            if not exceptional:
                inv_acc = pow(acc, -1, p)
                for j in range(B - 1, 0, -1):
                    inv_dx = (inv_acc * pref[j - 1]) % p
                    inv_acc = (inv_acc * dxs[j]) % p
                    x1 = xs2[j]
                    y1 = ys2[j]
                    lam = ((sy_arr[j] - y1) * inv_dx) % p
                    x3 = (lam * lam - x1 - sx_arr[j]) % p
                    ys2[j] = (lam * (x1 - x3) - y1) % p
                    xs2[j] = x3
                x1 = xs2[0]
                y1 = ys2[0]
                lam = ((sy_arr[0] - y1) * inv_acc) % p
                x3 = (lam * lam - x1 - sx_arr[0]) % p
                ys2[0] = (lam * (x1 - x3) - y1) % p
                xs2[0] = x3
            else:
                exc_batches += 1
                for j in range(B):
                    x1 = xs2[j]
                    y1 = ys2[j]
                    idx = x1 & 15
                    x2 = steps_x[idx]
                    y2 = steps_y[idx]
                    dx = (x2 - x1) % p
                    if dx != 0:
                        lam = ((y2 - y1) * pow(dx, -1, p)) % p
                        x3 = (lam * lam - x1 - x2) % p
                        ys2[j] = (lam * (x1 - x3) - y1) % p
                        xs2[j] = x3
                    else:
                        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
                        x3 = (lam * lam - 2 * x1) % p
                        ys2[j] = (lam * (x1 - x3) - y1) % p
                        xs2[j] = x3
        batch_times.append(time.perf_counter() - t0)
        if rep == 0:
            batch_inv_count = (N_BATCH_STEPS - exc_batches) + exc_batches * B

        if xs1 != xs2 or ys1 != ys2:
            bit_identical_all = False

        # --- Diagnostic Mode C (rep 0 only): Fermat pow(dx, p - 2, p) ---
        if rep == 0:
            xs3 = list(init_x)
            ys3 = list(init_y)
            t0 = time.perf_counter()
            for _ in range(N_BATCH_STEPS):
                for j in range(B):
                    x1 = xs3[j]
                    y1 = ys3[j]
                    idx = x1 & 15
                    x2 = steps_x[idx]
                    y2 = steps_y[idx]
                    dx = (x2 - x1) % p
                    if dx != 0:
                        lam = ((y2 - y1) * pow(dx, p - 2, p)) % p
                        x3 = (lam * lam - x1 - x2) % p
                        ys3[j] = (lam * (x1 - x3) - y1) % p
                        xs3[j] = x3
                    else:
                        lam = (3 * x1 * x1 * pow((2 * y1) % p, p - 2, p)) % p
                        x3 = (lam * lam - 2 * x1) % p
                        ys3[j] = (lam * (x1 - x3) - y1) % p
                        xs3[j] = x3
            fermat_times.append(time.perf_counter() - t0)
            if xs3 != xs1 or ys3 != ys1:
                bit_identical_all = False

    med_scalar = statistics.median(scalar_times)
    med_batch = statistics.median(batch_times)
    return {
        "bit_identical": bit_identical_all,
        "scalar_inversions": scalar_inv_count,
        "batch_inversions": batch_inv_count,
        "med_scalar_s": med_scalar,
        "med_batch_s": med_batch,
        "fermat_s": fermat_times[0],
        "speedup_pow_neg1": med_scalar / med_batch,
        "speedup_vs_fermat": fermat_times[0] / med_batch,
    }


def benchmark_inv_only(mod: int, rng: random.Random, n_batches: int = 2000):
    vals = [rng.randrange(1, mod) for _ in range(B_BATCH)]
    t0 = time.perf_counter()
    for _ in range(n_batches):
        out1 = [pow(v, -1, mod) for v in vals]
    ts = time.perf_counter() - t0

    pref = [0] * B_BATCH
    invs = [0] * B_BATCH
    t0 = time.perf_counter()
    for _ in range(n_batches):
        acc = 1
        for i in range(B_BATCH):
            acc = (acc * vals[i]) % mod
            pref[i] = acc
        ia = pow(acc, -1, mod)
        for i in range(B_BATCH - 1, 0, -1):
            invs[i] = (ia * pref[i - 1]) % mod
            ia = (ia * vals[i]) % mod
        invs[0] = ia
    tb = time.perf_counter() - t0
    assert out1 == invs
    return ts, tb, ts / tb


def solve_ecdlp_batched_dp_rho(G, Q, r: int, p: int, rng: random.Random):
    """
    B = 32 batched distinguished-point Pollard-rho solver using Montgomery batch
    inversion with 16 Teske additive walks.
    """
    B = B_BATCH
    R_STEPS = 16
    step_a = [rng.randrange(1, r) for _ in range(R_STEPS)]
    step_b = [rng.randrange(1, r) for _ in range(R_STEPS)]
    step_x = []
    step_y = []
    for a_i, b_i in zip(step_a, step_b):
        S = ec_add(ec_mul(a_i, G, p), ec_mul(b_i, Q, p), p)
        assert S is not None
        step_x.append(S[0])
        step_y.append(S[1])

    # Initialize B independent walks W_j = [a_j]G + [b_j]Q
    wa = [rng.randrange(1, r) for _ in range(B)]
    wb = [rng.randrange(1, r) for _ in range(B)]
    wx = []
    wy = []
    for j in range(B):
        W = ec_add(ec_mul(wa[j], G, p), ec_mul(wb[j], Q, p), p)
        assert W is not None
        wx.append(W[0])
        wy.append(W[1])

    dp_mask = 3  # theta = 1/4 (~221 + 128 = 349 total steps -> ~11 batch steps for r=31069)
    dp_table = {}
    pref = [0] * B
    dxs = [0] * B
    sx_arr = [0] * B
    sy_arr = [0] * B
    idxs = [0] * B

    batch_steps = 0
    for _ in range(5000):
        batch_steps += 1
        # Check distinguished points first
        for j in range(B):
            if (wx[j] & dp_mask) == 0:
                pt = (wx[j], wy[j])
                if pt in dp_table:
                    a0, b0 = dp_table[pt]
                    db = (b0 - wb[j]) % r
                    if db != 0:
                        k_cand = ((wa[j] - a0) * pow(db, -1, r)) % r
                        if ec_mul(k_cand, G, p) == Q:
                            return k_cand, batch_steps
                    # Restart walk j on trivial collision
                    wa[j] = rng.randrange(1, r)
                    wb[j] = rng.randrange(1, r)
                    W = ec_add(ec_mul(wa[j], G, p), ec_mul(wb[j], Q, p), p)
                    wx[j], wy[j] = W
                else:
                    dp_table[pt] = (wa[j], wb[j])

        # Advance all B walks via Montgomery batch inversion
        acc = 1
        exceptional = False
        for j in range(B):
            x1 = wx[j]
            idx = x1 & 15
            idxs[j] = idx
            x2 = step_x[idx]
            sx_arr[j] = x2
            sy_arr[j] = step_y[idx]
            dx = (x2 - x1) % p
            if dx == 0:
                exceptional = True
                break
            dxs[j] = dx
            acc = (acc * dx) % p
            pref[j] = acc

        if not exceptional:
            inv_acc = pow(acc, -1, p)
            for j in range(B - 1, 0, -1):
                inv_dx = (inv_acc * pref[j - 1]) % p
                inv_acc = (inv_acc * dxs[j]) % p
                x1 = wx[j]
                y1 = wy[j]
                lam = ((sy_arr[j] - y1) * inv_dx) % p
                x3 = (lam * lam - x1 - sx_arr[j]) % p
                wy[j] = (lam * (x1 - x3) - y1) % p
                wx[j] = x3
                idx = idxs[j]
                wa[j] = (wa[j] + step_a[idx]) % r
                wb[j] = (wb[j] + step_b[idx]) % r
            x1 = wx[0]
            y1 = wy[0]
            lam = ((sy_arr[0] - y1) * inv_acc) % p
            x3 = (lam * lam - x1 - sx_arr[0]) % p
            wy[0] = (lam * (x1 - x3) - y1) % p
            wx[0] = x3
            idx = idxs[0]
            wa[0] = (wa[0] + step_a[idx]) % r
            wb[0] = (wb[0] + step_b[idx]) % r
        else:
            for j in range(B):
                idx = wx[j] & 15
                res = ec_add((wx[j], wy[j]), (step_x[idx], step_y[idx]), p)
                if res is None:
                    wa[j] = rng.randrange(1, r)
                    wb[j] = rng.randrange(1, r)
                    res = ec_add(ec_mul(wa[j], G, p), ec_mul(wb[j], Q, p), p)
                else:
                    wa[j] = (wa[j] + step_a[idx]) % r
                    wb[j] = (wb[j] + step_b[idx]) % r
                wx[j], wy[j] = res

    raise RuntimeError("Batched DP rho failed to converge")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Certify curve E: y^2 = x^3 + 7 over F_{16777259}
    assert is_prime(P) and P % 3 == 2 and P % 4 == 3
    # Independent BSGS order check
    P_sample = sample_point_p3mod4(rng, P)
    ord_sample = bsgs_order(P_sample, P)
    hasse = math.isqrt(4 * P)
    n_min, n_max = P + 1 - hasse, P + 1 + hasse
    # Accumulate point orders until unique multiple in Hasse interval
    lcm_ord = ord_sample
    while lcm_ord <= n_max - n_min:
        pt_more = sample_point_p3mod4(rng, P)
        lcm_ord = math.lcm(lcm_ord, bsgs_order(pt_more, P))
    low_m = (n_min + lcm_ord - 1) // lcm_ord
    high_m = n_max // lcm_ord
    assert low_m == high_m
    N_order = low_m * lcm_ord
    assert N_order == P + 1 == 16777260

    fac_N = factorize(N_order)
    r = max(fac_N.keys())
    cofactor = N_order // r
    assert r == 31069 and is_prime(r) and cofactor == 540

    # Find generator G of exact prime order r (unreduced [r]G = O, G != O)
    G = None
    for _ in range(100):
        cand_pt = sample_point_p3mod4(rng, P)
        G_cand = ec_mul(cofactor, cand_pt, P)
        if G_cand is not None and ec_mul(r, G_cand, P) is None and on_curve(G_cand, P):
            G = G_cand
            break
    if G is None:
        violations += 1

    # 2. Benchmark 2,000 batch steps (= 64,000 additions) on E / F_{16777259}
    steps_x = []
    steps_y = []
    for _ in range(16):
        k_s = rng.randrange(1, r)
        S = ec_mul(k_s, G, P)
        steps_x.append(S[0])
        steps_y.append(S[1])
    init_x = []
    init_y = []
    for _ in range(B_BATCH):
        k_w = rng.randrange(1, r)
        W = ec_mul(k_w, G, P)
        init_x.append(W[0])
        init_y.append(W[1])

    bench24 = run_benchmark_64k(init_x, init_y, steps_x, steps_y, P)
    if not bench24["bit_identical"]:
        violations += 1
    if bench24["scalar_inversions"] != TOTAL_ADDS:
        violations += 1

    # 3. Diagnostic inversion-only benchmarks (24-bit p=16777259 vs 256-bit secp256k1)
    ts24_inv, tb24_inv, ratio24_inv = benchmark_inv_only(P, rng, n_batches=2000)
    ts256_inv, tb256_inv, ratio256_inv = benchmark_inv_only(P_SECP256K1, rng, n_batches=1000)

    # Also benchmark 256-bit full affine additions (500 batch steps = 16,000 additions)
    # on secp256k1 y^2 = x^3 + 7 to show full-EC crossover at 256 bits
    G256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    assert on_curve(G256, P_SECP256K1)
    sx256, sy256 = [], []
    cur256 = G256
    for _ in range(16):
        cur256 = ec_add(cur256, G256, P_SECP256K1)
        sx256.append(cur256[0])
        sy256.append(cur256[1])
    ix256, iy256 = [], []
    for _ in range(B_BATCH):
        cur256 = ec_add(cur256, G256, P_SECP256K1)
        ix256.append(cur256[0])
        iy256.append(cur256[1])

    # Run 500 batch steps = 16,000 additions on secp256k1
    xs_s = list(ix256); ys_s = list(iy256)
    t0_s = time.perf_counter()
    for _ in range(500):
        for j in range(B_BATCH):
            x1 = xs_s[j]; y1 = ys_s[j]; idx = x1 & 15
            x2 = sx256[idx]; y2 = sy256[idx]
            lam = ((y2 - y1) * pow((x2 - x1) % P_SECP256K1, -1, P_SECP256K1)) % P_SECP256K1
            x3 = (lam * lam - x1 - x2) % P_SECP256K1
            ys_s[j] = (lam * (x1 - x3) - y1) % P_SECP256K1
            xs_s[j] = x3
    t256_scalar = time.perf_counter() - t0_s

    xs_b = list(ix256); ys_b = list(iy256)
    pref = [0] * B_BATCH; dxs = [0] * B_BATCH; sx_a = [0] * B_BATCH; sy_a = [0] * B_BATCH
    t0_b = time.perf_counter()
    for _ in range(500):
        acc = 1
        for j in range(B_BATCH):
            x1 = xs_b[j]; idx = x1 & 15
            x2 = sx256[idx]; sx_a[j] = x2; sy_a[j] = sy256[idx]
            dx = (x2 - x1) % P_SECP256K1; dxs[j] = dx
            acc = (acc * dx) % P_SECP256K1; pref[j] = acc
        ia = pow(acc, -1, P_SECP256K1)
        for j in range(B_BATCH - 1, 0, -1):
            inv_dx = (ia * pref[j - 1]) % P_SECP256K1
            ia = (ia * dxs[j]) % P_SECP256K1
            x1 = xs_b[j]; y1 = ys_b[j]
            lam = ((sy_a[j] - y1) * inv_dx) % P_SECP256K1
            x3 = (lam * lam - x1 - sx_a[j]) % P_SECP256K1
            ys_b[j] = (lam * (x1 - x3) - y1) % P_SECP256K1
            xs_b[j] = x3
        x1 = xs_b[0]; y1 = ys_b[0]
        lam = ((sy_a[0] - y1) * ia) % P_SECP256K1
        x3 = (lam * lam - x1 - sx_a[0]) % P_SECP256K1
        ys_b[0] = (lam * (x1 - x3) - y1) % P_SECP256K1
        xs_b[0] = x3
    t256_batch = time.perf_counter() - t0_b
    secp256k1_bit_identical = (xs_s == xs_b and ys_s == ys_b)
    if not secp256k1_bit_identical:
        violations += 1
    ratio256_ec = t256_scalar / t256_batch

    # 4. Solve 10/10 deterministic ECDLP instances on <G> (order r = 31069)
    ecdlp_solved = 0
    total_rho_batch_steps = 0
    for idx_t in range(N_ECDLP_TARGETS):
        k_true = rng.randrange(1, r)
        Q = ec_mul(k_true, G, P)
        k_rec, bsteps = solve_ecdlp_batched_dp_rho(G, Q, r, P, rng)
        total_rho_batch_steps += bsteps
        if k_rec == k_true and ec_mul(k_rec, G, P) == Q:
            ecdlp_solved += 1
        else:
            violations += 1

    speedup_ge_3x = bench24["speedup_pow_neg1"] >= 3.0
    verdict = "SUPPORTED" if speedup_ge_3x else "REFUTED"
    secp256k1_inv_ge_3x = ratio256_inv >= 3.0

    elapsed = time.perf_counter() - t0
    sys.stderr.write(
        f"verify_t9267 elapsed_s={elapsed:.4f} | "
        f"24b_ec_scalar={bench24['med_scalar_s']:.4f}s 24b_ec_batch={bench24['med_batch_s']:.4f}s "
        f"ratio_24b_pow_neg1={bench24['speedup_pow_neg1']:.3f}x ratio_24b_fermat={bench24['speedup_vs_fermat']:.3f}x | "
        f"24b_inv_only={ratio24_inv:.3f}x | "
        f"256b_inv_only={ratio256_inv:.3f}x 256b_ec_add={ratio256_ec:.3f}x\n"
    )

    result = {
        "seed": SEED,
        "p": P,
        "p_mod_3": P % 3,
        "curve_order_N": N_order,
        "largest_prime_r": r,
        "largest_prime_r_bits": r.bit_length(),
        "cofactor": cofactor,
        "batch_size_B": B_BATCH,
        "batch_steps_benchmarked": N_BATCH_STEPS,
        "total_additions_benchmarked": TOTAL_ADDS,
        "bit_identical_64000_steps": bench24["bit_identical"],
        "scalar_inversions_count": bench24["scalar_inversions"],
        "batch_inversions_count": bench24["batch_inversions"],
        "inversion_reduction_factor": round(bench24["scalar_inversions"] / bench24["batch_inversions"], 4),
        "extra_muls_per_batch_step": 3 * (B_BATCH - 1),
        "secp256k1_bit_identical_16000_steps": secp256k1_bit_identical,
        "secp256k1_inv_only_ge_3x": secp256k1_inv_ge_3x,
        "ecdlp_targets_total": N_ECDLP_TARGETS,
        "ecdlp_targets_solved": ecdlp_solved,
        "ecdlp_total_rho_batch_steps": total_rho_batch_steps,
        "ecdlp_mean_rho_steps_per_target": round((total_rho_batch_steps * B_BATCH) / N_ECDLP_TARGETS, 2),
        "speedup_ge_3x_at_24bit": speedup_ge_3x,
        "hypothesis_verdict": verdict,
        "violations": violations,
        "all_checks_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
