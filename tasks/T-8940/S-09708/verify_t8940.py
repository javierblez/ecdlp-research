#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8940:
Pippenger bucket MSM speedup over naive sum_{i=1}^N k_i P_i on secp256k1.

Implements Jacobian dbl-2009-l, general add-2007-bl, and mixed
madd-2007-bl on secp256k1 (p = 2^256 - 2^32 - 977, y^2 = x^3 + 7), then
benchmarks naive MSM (N independent binary double-and-add scalar
multiplications plus N-1 general additions) against unsigned Pippenger
bucket MSM with window width c = max(2, floor(log2 N) - 1) for
N in {16, 32, 64, 128}.  For each N, three seeded trials are run; every
trial verifies exact affine-coordinate equality between the two MSM
results, counts exact doublings and additions, and measures wall-clock
time.  Wall-clock times are reported on stderr only; stdout emits a flat,
deterministic, timing-free ECDLP_RESULT_JSON (except for the wall-speedup
threshold boolean for the N=128 hypothesis check, which is printed only
as a threshold verdict, not as a timing value).
"""
import json
import random
import sys
import time

P = (1 << 256) - (1 << 32) - 977
N_ORD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
SEED = 8940
N_VALUES = (16, 32, 64, 128)
TRIALS_PER_N = 3
WALL_THRESHOLD = 3.5
OP_THRESHOLD = 5.0


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul_unreduced(k, Pt):
    if Pt is None or k == 0:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % P)
        k = -k
    res = None
    cur = Pt
    n = k
    while n > 0:
        if n & 1:
            res = aff_add(res, cur)
        cur = aff_add(cur, cur)
        n >>= 1
    return res


def sqrt_mod_p(a):
    a %= P
    if a == 0:
        return 0
    y = pow(a, (P + 1) // 4, P)
    if y * y % P != a:
        return None
    return y


def make_point(rng):
    while True:
        x = rng.randrange(P)
        rhs = (pow(x, 3, P) + 7) % P
        y = sqrt_mod_p(rhs)
        if y is not None and y != 0:
            return (x, y)


class JacEngine:
    def __init__(self):
        self.dbls = 0
        self.adds = 0

    def reset_counts(self):
        self.dbls = 0
        self.adds = 0

    def dbl(self, J):
        if J is None:
            return None
        X, Y, Z = J
        self.dbls += 1
        if Z % P == 0:
            return None
        A = X * X % P
        B = Y * Y % P
        C = B * B % P
        D = 2 * ((X + B) * (X + B) - A - C) % P
        E = 3 * A % P
        F = E * E % P
        X3 = (F - 2 * D) % P
        Y3 = (E * (D - X3) - 8 * C) % P
        Z3 = 2 * Y * Z % P
        if Z3 % P == 0:
            return None
        return (X3, Y3, Z3)

    def add(self, A, B):
        if A is None:
            return B
        if B is None:
            return A
        X1, Y1, Z1 = A
        X2, Y2, Z2 = B
        if Z1 % P == 0:
            return B
        if Z2 % P == 0:
            return A
        Z1Z1 = Z1 * Z1 % P
        Z2Z2 = Z2 * Z2 % P
        U1 = X1 * Z2Z2 % P
        U2 = X2 * Z1Z1 % P
        S1 = Y1 * Z2 % P * Z2Z2 % P
        S2 = Y2 * Z1 % P * Z1Z1 % P
        H = (U2 - U1) % P
        R = (S2 - S1) % P
        if H == 0:
            if R == 0:
                return self.dbl(A)
            return None
        self.adds += 1
        HH = H * H % P
        HHH = H * HH % P
        V = U1 * HH % P
        X3 = (R * R - HHH - 2 * V) % P
        Y3 = (R * (V - X3) - S1 * HHH) % P
        Z3 = H * Z1 % P * Z2 % P
        if Z3 % P == 0:
            return None
        return (X3, Y3, Z3)

    def madd(self, A, Q_aff):
        if A is None:
            return (Q_aff[0], Q_aff[1], 1)
        if Q_aff is None:
            return A
        X1, Y1, Z1 = A
        x2, y2 = Q_aff
        if Z1 % P == 0:
            return (x2, y2, 1)
        Z1Z1 = Z1 * Z1 % P
        U2 = x2 * Z1Z1 % P
        S2 = y2 * Z1 % P * Z1Z1 % P
        H = (U2 - X1) % P
        HH = H * H % P
        if H == 0:
            if S2 == Y1:
                return self.dbl(A)
            return None
        self.adds += 1
        I = 4 * HH % P
        J = H * I % P
        r = 2 * (S2 - Y1) % P
        V = X1 * I % P
        X3 = (r * r - J - 2 * V) % P
        Y3 = (r * (V - X3) - 2 * Y1 * J) % P
        Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % P
        if Z3 % P == 0:
            return None
        return (X3, Y3, Z3)


def jac_to_aff(J):
    if J is None:
        return None
    X, Y, Z = J
    if Z % P == 0:
        return None
    zi = pow(Z, -1, P)
    z2 = zi * zi % P
    z3 = z2 * zi % P
    return (X * z2 % P, Y * z3 % P)


def naive_scalar_mul(engine, k, Pt):
    """Binary double-and-add; first assignment of P is free."""
    bx, by = Pt
    R = None
    for i in range(k.bit_length() - 1, -1, -1):
        bit = (k >> i) & 1
        if R is None:
            if bit:
                R = (bx, by, 1)
        else:
            R = engine.dbl(R)
            if bit:
                R = engine.madd(R, Pt)
    return R


def naive_msm(engine, scalars, points):
    result = None
    for k, Pt in zip(scalars, points):
        T = naive_scalar_mul(engine, k, Pt)
        if result is None:
            result = T
        else:
            result = engine.add(result, T)
    return result


def pippenger_msm(engine, scalars, points, c):
    B = 1 << c
    W = (256 + c - 1) // c
    acc = None
    for w in range(W - 1, -1, -1):
        if acc is not None:
            for _ in range(c):
                acc = engine.dbl(acc)
        buckets = [None] * B
        shift = w * c
        mask = B - 1
        for k, Pt in zip(scalars, points):
            digit = (k >> shift) & mask
            if digit:
                b = buckets[digit]
                if b is None:
                    buckets[digit] = (Pt[0], Pt[1], 1)
                else:
                    buckets[digit] = engine.madd(b, Pt)
        running = None
        total = None
        for d in range(B - 1, 0, -1):
            b = buckets[d]
            if b is not None:
                if running is None:
                    running = b
                else:
                    running = engine.add(running, b)
            if running is not None:
                if total is None:
                    total = running
                else:
                    total = engine.add(total, running)
        if total is not None:
            if acc is None:
                acc = total
            else:
                acc = engine.add(acc, total)
    return acc


def make_instance(n, trial, rng):
    scalars = []
    points = []
    for _ in range(n):
        scalars.append(rng.randrange(1 << 255, N_ORD))
        points.append(make_point(rng))
    return scalars, points


def main():
    t0 = time.perf_counter()
    violations = 0
    engine = JacEngine()

    p_ok = (P == (1 << 256) - (1 << 32) - 977)
    g_ok = (GY * GY - (GX * GX % P * GX + 7)) % P == 0
    nG = aff_mul_unreduced(N_ORD, G)
    nm1G = aff_mul_unreduced(N_ORD - 1, G)
    order_ok = (nG is None and nm1G == (GX, (-GY) % P))
    if not (p_ok and g_ok and order_ok):
        violations += 1

    # Deterministic warm-up outside timed measurements.
    warm_rng = random.Random(SEED)
    w_scalars = [warm_rng.randrange(1 << 255, N_ORD) for _ in range(4)]
    w_points = [make_point(warm_rng) for _ in range(4)]
    naive_msm(engine, w_scalars, w_points)
    pippenger_msm(engine, w_scalars, w_points, 2)

    out = {
        "task": "T-8940",
        "seed": SEED,
        "trials_per_n": TRIALS_PER_N,
        "p_hex": hex(P),
        "n_hex": hex(N_ORD),
        "p_formula_ok": p_ok,
        "g_on_curve_ok": g_ok,
        "unreduced_nG_O_ok": nG is None,
        "unreduced_nm1G_neq_ok": nm1G == (GX, (-GY) % P),
        "no_ecdlp_security_claim": True,
    }
    print(
        "| N | c | trials | naive dbl | naive add | naive ops | "
        "Pip dbl | Pip add | Pip ops | op speedup | naive s | Pip s | "
        "wall speedup | exact |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
        "---:|---|",
        file=sys.stderr,
    )

    all_exact_ok = True
    affine_spot_ok = False
    n128_op_ok = False
    n128_wall_ok = False
    n128_wall_speedup = 0.0
    n128_op_speedup = 0.0

    for n in N_VALUES:
        c = max(2, n.bit_length() - 2)
        B = 1 << c
        W = (256 + c - 1) // c
        rng = random.Random(SEED * 100000 + n)
        exact_matches = 0
        naive_dbl_total = naive_add_total = 0
        pip_dbl_total = pip_add_total = 0
        naive_wall_total = 0.0
        pip_wall_total = 0.0
        trial_times = []
        for trial in range(TRIALS_PER_N):
            scalars, points = make_instance(n, trial, rng)
            engine.reset_counts()
            t_naive0 = time.perf_counter()
            J_naive = naive_msm(engine, scalars, points)
            t_naive1 = time.perf_counter()
            nd = engine.dbls
            na = engine.adds
            naive_dbl_total += nd
            naive_add_total += na
            engine.reset_counts()
            t_pip0 = time.perf_counter()
            J_pip = pippenger_msm(engine, scalars, points, c)
            t_pip1 = time.perf_counter()
            pd = engine.dbls
            pa = engine.adds
            pip_dbl_total += pd
            pip_add_total += pa
            dt_naive = t_naive1 - t_naive0
            dt_pip = t_pip1 - t_pip0
            naive_wall_total += dt_naive
            pip_wall_total += dt_pip
            trial_times.append((dt_naive, dt_pip))
            A_naive = jac_to_aff(J_naive)
            A_pip = jac_to_aff(J_pip)
            if A_naive == A_pip and A_naive is not None:
                exact_matches += 1
            else:
                violations += 1
            if n == 16 and trial == 0:
                A_ref = None
                for k, Pt in zip(scalars, points):
                    A_ref = aff_add(A_ref, aff_mul_unreduced(k, Pt))
                if A_ref == A_pip and A_ref is not None:
                    affine_spot_ok = True
                else:
                    violations += 1
        naive_ops = naive_dbl_total + naive_add_total
        pip_ops = pip_dbl_total + pip_add_total
        op_speedup = naive_ops / pip_ops if pip_ops else 0.0
        wall_speedup = (naive_wall_total / pip_wall_total
                        if pip_wall_total else 0.0)
        exact_ok = (exact_matches == TRIALS_PER_N)
        if not exact_ok:
            all_exact_ok = False
        if n == 128:
            n128_op_speedup = op_speedup
            n128_wall_speedup = wall_speedup
            n128_op_ok = (op_speedup > OP_THRESHOLD)
            n128_wall_ok = (wall_speedup >= WALL_THRESHOLD)
        out.update({
            f"n{n}_window_width": c,
            f"n{n}_windows": W,
            f"n{n}_trials": TRIALS_PER_N,
            f"n{n}_exact_matches": exact_matches,
            f"n{n}_exact_100pct_ok": exact_ok,
            f"n{n}_naive_doublings": naive_dbl_total,
            f"n{n}_naive_additions": naive_add_total,
            f"n{n}_naive_total_ops": naive_ops,
            f"n{n}_pippenger_doublings": pip_dbl_total,
            f"n{n}_pippenger_additions": pip_add_total,
            f"n{n}_pippenger_total_ops": pip_ops,
            f"n{n}_op_speedup_ratio": round(op_speedup, 4),
            f"n{n}_op_speedup_gt_5p0_ok": op_speedup > OP_THRESHOLD,
        })
        print(
            f"| {n} | {c} | {TRIALS_PER_N} | {naive_dbl_total} | "
            f"{naive_add_total} | {naive_ops} | {pip_dbl_total} | "
            f"{pip_add_total} | {pip_ops} | {op_speedup:.4f}x | "
            f"{naive_wall_total:.4f} | {pip_wall_total:.4f} | "
            f"{wall_speedup:.4f}x | {exact_matches}/{TRIALS_PER_N} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and p_ok and g_ok and order_ok
        and all_exact_ok
        and affine_spot_ok
        and n128_op_ok
        and n128_wall_ok
    )
    out.update({
        "all_exact_100pct_ok": all_exact_ok,
        "n16_independent_affine_spot_ok": affine_spot_ok,
        "n128_op_speedup_gt_5p0_ok": n128_op_ok,
        "n128_wall_speedup_ge_3p5_ok": n128_wall_ok,
        "n128_op_speedup_ratio": round(n128_op_speedup, 4),
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8940 verification in {elapsed:.3f}s; "
        f"exact_all={all_exact_ok}, n128_op_speedup={n128_op_speedup:.4f}x, "
        f"n128_wall_speedup={n128_wall_speedup:.4f}x, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
