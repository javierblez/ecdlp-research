#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9096:
Optimal BSGS (M = floor(sqrt(r/2)), ~1.414*sqrt(r) ops) vs. memoryless
Brent Pollard rho (16-partition R-adding walk, ~1.98*sqrt(r) ops) across
three certified 16-, 18-, and 20-bit prime-order curves E/F_p: y^2 = x^3 + b,
40 identical seeded targets per curve (120 targets, 240 solves total).

Emits flat timing-free scalar ECDLP_RESULT_JSON on stdout; wall-clock timings
are printed on stderr only.
"""

import json
import math
import random
import sys
import time

SEED = 9096
N_TRIALS = 40
R_PART = 16

CURVE_SPECS = (
    (16, 65521, 17, 65353, 40000, 80000),
    (18, 261739, 2, 261337, 150000, 300000),
    (20, 1048573, 2, 1049791, 600000, 1200000),
)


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
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


def cornacchia_4p_3(p: int):
    assert p % 3 == 1
    r0 = sqrt_mod(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a = 2 * p
    b = r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert b * b + 3 * y * y == 4 * p
    return b, y


def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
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


def ec_mul(k: int, P, p: int):
    """Strictly unreduced binary scalar multiplication (NEVER reduces k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def certify_curve(p: int, b: int, r_expected: int, r_lo: int, r_hi: int):
    assert is_prime(p) and p % 3 == 1
    assert is_prime(r_expected) and r_lo <= r_expected <= r_hi
    # Certify exact Hasse-unique prime order via Cornacchia 4p = t^2 + 3y^2
    t0, y0 = cornacchia_4p_3(p)
    traces = (t0, -t0, (t0 + 3 * y0) // 2, -(t0 + 3 * y0) // 2,
              (t0 - 3 * y0) // 2, -(t0 - 3 * y0) // 2)
    # Find generator P with minimal x >= 1
    P = None
    for x in range(1, p):
        y = sqrt_mod((pow(x, 3, p) + b) % p, p)
        if y is not None and y != 0:
            P = (x, min(y, p - y))
            break
    assert P is not None and ec_on_curve(P, b, p)
    matching = [p + 1 - t for t in traces if is_prime(p + 1 - t) and ec_mul(p + 1 - t, P, p) is None]
    assert matching == [r_expected]
    # Unreduced [r]P = O and [r - 1]P = -P
    assert ec_mul(r_expected, P, p) is None
    assert ec_mul(r_expected - 1, P, p) == ec_neg(P, p)
    # Also cross-check exact O(p) Legendre count for the 16-bit curve
    if p <= 70000:
        exact_cnt = p + 1 + sum(legendre(x * x * x + b, p) for x in range(p))
        assert exact_cnt == r_expected
    return P


def solve_bsgs(P, Q, p: int, r: int):
    """Optimal deterministic BSGS with M = floor(sqrt(r / 2)).
    Counts every EC group operation in baby-step table construction and giant steps."""
    M = math.isqrt(r // 2)
    table = {None: 0, P: 1}
    cur = P
    ops = 0
    for j in range(2, M + 1):
        cur = ec_add(cur, P, p)
        ops += 1
        table[cur] = j
    # Giant step = -(M + 1)*P (1 addition from M*P)
    step = ec_neg(ec_add(cur, P, p), p)
    ops += 1
    stride = M + 1
    gamma = Q
    for t in range(r // stride + 3):
        if gamma in table:
            k = (t * stride + table[gamma]) % r
            return k, ops
        gamma = ec_add(gamma, step, p)
        ops += 1
    raise RuntimeError("BSGS failed")


def solve_brent_rho(P, Q, p: int, r: int, rng: random.Random):
    """Memoryless Brent Pollard rho using a 16-partition R-adding walk.
    Counts every EC addition in the walk (plus restarts if a trivial collision occurs)."""
    total_ops = 0
    restarts = 0
    while True:
        # Build R_PART = 16 step points M_j = [u_j]P + [v_j]Q
        steps = []
        for _ in range(R_PART):
            while True:
                uj = rng.randrange(1, r)
                vj = rng.randrange(1, r)
                Mj = ec_add(ec_mul(uj, P, p), ec_mul(vj, Q, p), p)
                if Mj is not None:
                    steps.append((Mj, uj, vj))
                    break

        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        X = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
        a, b = a0, b0

        # Brent's cycle detection (memoryless: only tortoise T and hare X stored)
        power = 1
        lam = 0
        T, ta, tb = X, a, b

        while True:
            if lam == power:
                T, ta, tb = X, a, b
                power <<= 1
                lam = 0
            idx = 0 if X is None else (X[0] & (R_PART - 1))
            Mj, uj, vj = steps[idx]
            X = ec_add(X, Mj, p)
            a = (a + uj) % r
            b = (b + vj) % r
            total_ops += 1
            lam += 1
            if X == T:
                db = (b - tb) % r
                if db != 0:
                    k = ((ta - a) * pow(db, -1, r)) % r
                    return k, total_ops, restarts
                # Trivial collision: restart with a fresh walk
                restarts += 1
                break


def main() -> None:
    t_start = time.perf_counter()
    violations = 0

    out = {
        "task_id": "T-9096",
        "seed": SEED,
        "trials_per_curve": N_TRIALS,
        "validation_trials_per_curve": 200,
        "teske_partitions": R_PART,
        "theory_bsgs_over_sr": round(math.sqrt(2.0), 6),
        "theory_brent_over_sr": 1.9828,
        "theory_ratio": round(1.9828 / math.sqrt(2.0), 6),
    }

    total_targets = 0
    bsgs_verified = 0
    brent_verified = 0
    val_verified = 0
    all_reduction_ok = True
    all_ratio_ok = True
    all_val_ratio_ok = True

    sys.stderr.write(
        "| bits | p | r | BSGS ops/sqrt(r) | Brent ops/sqrt(r) | op reduction | ratio | "
        "BSGS ms | Brent ms | verified |\n"
    )
    sys.stderr.write("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n")

    for bits, p, b, r, r_lo, r_hi in CURVE_SPECS:
        P = certify_curve(p, b, r, r_lo, r_hi)
        sr = math.sqrt(r)
        rng_t = random.Random(SEED * 100 + bits)
        rng_r = random.Random(SEED * 100 + bits + 50)

        targets = [rng_t.randrange(1, r) for _ in range(N_TRIALS)]
        Q_list = [ec_mul(k, P, p) for k in targets]
        total_targets += N_TRIALS

        # Run BSGS on all 40 primary targets
        t0 = time.perf_counter()
        bsgs_ops_list = []
        c_bsgs_ok = 0
        for k_true, Q in zip(targets, Q_list):
            k_rec, ops = solve_bsgs(P, Q, p, r)
            if k_rec == k_true and ec_mul(k_rec, P, p) == Q:
                c_bsgs_ok += 1
                bsgs_verified += 1
            else:
                violations += 1
            bsgs_ops_list.append(ops)
        bsgs_ms = (time.perf_counter() - t0) * 1000.0

        # Run Brent Pollard rho on the exact same 40 primary targets
        t1 = time.perf_counter()
        brent_ops_list = []
        c_brent_ok = 0
        c_restarts = 0
        for k_true, Q in zip(targets, Q_list):
            k_rec, ops, rst = solve_brent_rho(P, Q, p, r, rng_r)
            c_restarts += rst
            if k_rec == k_true and ec_mul(k_rec, P, p) == Q:
                c_brent_ok += 1
                brent_verified += 1
            else:
                violations += 1
            brent_ops_list.append(ops)
        brent_ms = (time.perf_counter() - t1) * 1000.0

        # Extended N=200 validation arm (continuing same per-curve PRNG streams, +160 targets)
        val_bsgs = list(bsgs_ops_list)
        val_brent = list(brent_ops_list)
        val_verified += c_bsgs_ok + c_brent_ok
        for _ in range(200 - N_TRIALS):
            k_true = rng_t.randrange(1, r)
            Q = ec_mul(k_true, P, p)
            k1, o1 = solve_bsgs(P, Q, p, r)
            k2, o2, _ = solve_brent_rho(P, Q, p, r, rng_r)
            if k1 == k_true and ec_mul(k1, P, p) == Q:
                val_verified += 1
            else:
                violations += 1
            if k2 == k_true and ec_mul(k2, P, p) == Q:
                val_verified += 1
            else:
                violations += 1
            val_bsgs.append(o1)
            val_brent.append(o2)

        mean_bsgs = sum(bsgs_ops_list) / N_TRIALS
        mean_brent = sum(brent_ops_list) / N_TRIALS
        bsgs_sr = mean_bsgs / sr
        brent_sr = mean_brent / sr
        ratio = mean_brent / mean_bsgs
        red_pct = (1.0 - mean_bsgs / mean_brent) * 100.0

        val_bsgs_sr = (sum(val_bsgs) / 200.0) / sr
        val_brent_sr = (sum(val_brent) / 200.0) / sr
        val_ratio = val_brent_sr / val_bsgs_sr
        val_red_pct = (1.0 - val_bsgs_sr / val_brent_sr) * 100.0

        if red_pct < 22.0:
            all_reduction_ok = False
        if ratio < 1.28:
            all_ratio_ok = False
        if val_ratio < 1.28:
            all_val_ratio_ok = False

        sys.stderr.write(
            f"| {bits} | {p} | {r} | {bsgs_sr:.6f} | {brent_sr:.6f} | "
            f"{red_pct:.2f}% | {ratio:.4f}x | {bsgs_ms:.2f} | {brent_ms:.2f} | "
            f"{c_bsgs_ok}/{N_TRIALS}, {c_brent_ok}/{N_TRIALS} |\n"
        )

        tag = f"b{bits}"
        out[f"{tag}_p"] = p
        out[f"{tag}_b"] = b
        out[f"{tag}_r"] = r
        out[f"{tag}_M"] = math.isqrt(r // 2)
        out[f"{tag}_bsgs_mean_ops"] = round(mean_bsgs, 4)
        out[f"{tag}_brent_mean_ops"] = round(mean_brent, 4)
        out[f"{tag}_bsgs_ops_over_sr"] = round(bsgs_sr, 6)
        out[f"{tag}_brent_ops_over_sr"] = round(brent_sr, 6)
        out[f"{tag}_op_reduction_pct"] = round(red_pct, 4)
        out[f"{tag}_op_ratio"] = round(ratio, 6)
        out[f"{tag}_brent_restarts"] = c_restarts
        out[f"{tag}_bsgs_verified"] = c_bsgs_ok
        out[f"{tag}_brent_verified"] = c_brent_ok
        out[f"{tag}_val200_bsgs_over_sr"] = round(val_bsgs_sr, 6)
        out[f"{tag}_val200_brent_over_sr"] = round(val_brent_sr, 6)
        out[f"{tag}_val200_op_ratio"] = round(val_ratio, 6)
        out[f"{tag}_val200_op_reduction_pct"] = round(val_red_pct, 4)

    out["total_targets"] = total_targets
    out["bsgs_verified_total"] = bsgs_verified
    out["brent_verified_total"] = brent_verified
    out["val200_total_solves_verified"] = val_verified
    out["all_reduction_ge_22pct_ok"] = all_reduction_ok
    out["all_ratio_ge_1p28_ok"] = all_ratio_ok
    out["all_val200_ratio_ge_1p28_ok"] = all_val_ratio_ok
    out["violations"] = violations
    out["hypothesis_verdict"] = (
        "verified"
        if (
            violations == 0
            and bsgs_verified == total_targets == 120
            and brent_verified == total_targets == 120
            and val_verified == 1200
            and all_reduction_ok
            and all_ratio_ok
            and all_val_ratio_ok
        )
        else "falsified"
    )
    out["ok"] = (out["hypothesis_verdict"] == "verified")

    elapsed = time.perf_counter() - t_start
    sys.stderr.write(f"verify_t9096 elapsed: {elapsed:.3f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
