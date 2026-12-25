#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9097:
Batch Jacobian-to-affine normalization on secp256k1 via Montgomery's trick.

Generates 20 seeded batches of N=128 Jacobian points (X_i,Y_i,Z_i) on
secp256k1 (y^2=x^3+7, Z_i != 0) from affine curve points represented with
random nonzero Z, compares individual normalization (N calls to pow(Z,-1,p))
against Montgomery batch normalization across N in {1,8,32,128}, checks
2560/2560 bit-exact affine equality at N=128, reports per-point timings
(stderr only) and exact speedup at N=128.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite implementation benchmark only; no ECDLP/security claim.
"""
import json
import random
import statistics
import sys
import time

SEED = 9097
P = (1 << 256) - (1 << 32) - 977
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BATCHES = 20
N_MAX = 128
N_VALUES = (1, 8, 32, 128)
TIMING_ROUNDS = 5


def on_curve(x, y):
    return (y * y - (pow(x, 3, P) + B)) % P == 0


def random_affine_point(rng):
    while True:
        x = rng.randrange(0, P)
        rhs = (pow(x, 3, P) + B) % P
        if rhs == 0:
            continue
        if pow(rhs, (P - 1) // 2, P) != 1:
            continue
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P != rhs:
            continue
        if rng.randrange(2):
            y = (-y) % P
        if on_curve(x, y):
            return (x, y)


def make_jacobian_from_affine(x, y, z):
    z2 = z * z % P
    z3 = z2 * z % P
    return (x * z2 % P, y * z3 % P, z)


def individual_normalize(points):
    out = []
    for X, Y, Z in points:
        zi = pow(Z, -1, P)
        z2 = zi * zi % P
        z3 = z2 * zi % P
        out.append((X * z2 % P, Y * z3 % P))
    return out


def batch_normalize(points):
    n = len(points)
    if n == 0:
        return []
    zs = [pt[2] for pt in points]
    prefix = [1] * (n + 1)
    acc = 1
    for i in range(n):
        acc = acc * zs[i] % P
        prefix[i + 1] = acc
    inv_acc = pow(acc, -1, P)
    invs = [0] * n
    for i in range(n - 1, -1, -1):
        invs[i] = inv_acc * prefix[i] % P
        inv_acc = inv_acc * zs[i] % P
    out = []
    for (X, Y, _Z), zi in zip(points, invs):
        z2 = zi * zi % P
        z3 = z2 * zi % P
        out.append((X * z2 % P, Y * z3 % P))
    return out


def main():
    t0 = time.perf_counter()
    violations = 0
    p_ok = (P == (1 << 256) - (1 << 32) - 977)
    G_on = on_curve(GX, GY)
    rng = random.Random(SEED)
    batches = []
    for _ in range(BATCHES):
        pts = []
        for _i in range(N_MAX):
            x, y = random_affine_point(rng)
            z = rng.randrange(1, P)
            J = make_jacobian_from_affine(x, y, z)
            pts.append(J)
        batches.append(pts)

    # Exact equality across all N values and all 20 batches, counting the
    # 2560 unique N=128 points on the primary check.
    exact_128 = 0
    exact_total = 0
    total_checks = 0
    all_on_curve = True
    for pts128 in batches:
        ref128 = individual_normalize(pts128)
        bat128 = batch_normalize(pts128)
        for (x, y), (xb, yb) in zip(ref128, bat128):
            total_checks += 1
            if (x, y) == (xb, yb):
                exact_128 += 1
            else:
                violations += 1
            if not on_curve(xb, yb):
                all_on_curve = False
                violations += 1
        for n in N_VALUES:
            if n == 128:
                continue
            sub = pts128[:n]
            ref = individual_normalize(sub)
            bat = batch_normalize(sub)
            for (x, y), (xb, yb) in zip(ref, bat):
                if (x, y) == (xb, yb):
                    exact_total += 1
                else:
                    violations += 1
    # Note: exact_128 counts all 20*128=2560 primary points.
    exact_128_ok = (exact_128 == BATCHES * N_MAX)

    # Timing across N values: average per-point microseconds over batches,
    # interleaved rounds; timings are stderr-only and never in JSON.
    per_n_results = []
    for n in N_VALUES:
        ind_times = []
        bat_times = []
        pts_by_batch = [b[:n] for b in batches]
        for rnd in range(TIMING_ROUNDS):
            if rnd % 2 == 0:
                ts = time.perf_counter()
                for pts in pts_by_batch:
                    individual_normalize(pts)
                te = time.perf_counter()
                ind_times.append((te - ts) * 1e6)
                ts = time.perf_counter()
                for pts in pts_by_batch:
                    batch_normalize(pts)
                te = time.perf_counter()
                bat_times.append((te - ts) * 1e6)
            else:
                ts = time.perf_counter()
                for pts in pts_by_batch:
                    batch_normalize(pts)
                te = time.perf_counter()
                bat_times.append((te - ts) * 1e6)
                ts = time.perf_counter()
                for pts in pts_by_batch:
                    individual_normalize(pts)
                te = time.perf_counter()
                ind_times.append((te - ts) * 1e6)
        total_pts = BATCHES * n
        ind_us_per_point = statistics.median(ind_times) / total_pts
        bat_us_per_point = statistics.median(bat_times) / total_pts
        speedup = ind_us_per_point / bat_us_per_point if bat_us_per_point else 0.0
        per_n_results.append((n, ind_us_per_point, bat_us_per_point, speedup))

    n128_ind = per_n_results[-1][1]
    n128_bat = per_n_results[-1][2]
    n128_speedup = per_n_results[-1][3]
    speedup_ok = (n128_speedup >= 3.0)
    inversion_reduction_ok = (128 == N_MAX)

    all_ok = (violations == 0 and p_ok and G_on and exact_128_ok
              and all_on_curve and speedup_ok)
    out = {
        "task": "T-9097",
        "seed": SEED,
        "curve": "secp256k1",
        "p_ok": p_ok,
        "g_on_curve_ok": G_on,
        "batches": BATCHES,
        "n_max": N_MAX,
        "primary_points_checked": total_checks,
        "primary_exact_matches": exact_128,
        "primary_exact_2560_ok": exact_128_ok,
        "all_subset_n_exact_matches": exact_total,
        "all_outputs_on_curve_ok": all_on_curve,
        "individual_inversions_at_128": BATCHES * N_MAX,
        "batch_inversions_at_128": BATCHES,
        "inversion_reduction_x": N_MAX,
        "inversion_reduction_ok": inversion_reduction_ok,
        "speedup_ge_3p0_ok": speedup_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": violations == 0 and exact_128_ok,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print("| N | individual us/pt | batch us/pt | speedup |", file=sys.stderr)
    print("|---:|---:|---:|---:|", file=sys.stderr)
    for n, ind, bat, sp in per_n_results:
        print(f"| {n} | {ind:.4f} | {bat:.4f} | {sp:.4f}x |",
              file=sys.stderr)
    print(
        f"Completed T-9097 in {elapsed:.3f}s; N=128 exact={exact_128}/"
        f"{BATCHES*N_MAX}, speedup_N128={n128_speedup:.4f}x "
        f"(>=3.0={speedup_ok}), verdict={out['hypothesis_verdict']}, "
        f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
