#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8852:
Montgomery batch-inversion speedup on N-parallel secp256k1 affine EC
additions for N in {1, 4, 16, 64, 256}.

secp256k1: p = 2^256 - 2^32 - 977, E: y^2 = x^3 + 7.
Implements:
  - standard affine addition (one modular inversion per addition);
  - standard Jacobian projective addition (add-2007-bl form) with affine
    conversion via one inversion per point;
  - N-parallel Montgomery batch-inversion affine addition (one inversion
    plus 3*(N-1) multiplications for the batch, plus per-addition formula
    arithmetic).

Generates 2560 deterministic on-curve point pairs from SHA-256-derived
x-coordinates (with full-size 256-bit denominators, no small-x bias),
verifies 100% exact bit-for-bit agreement of batch-affine with standard
affine and Jacobian-projective addition on all 2560 pairs for every N
(12,800 exact comparisons), and times repeated rounds at each N.

Per-addition latencies (microseconds), speedup vs N=1, and the N=64 vs
N=256 throughput ratio are printed in the stderr timing table; the
ECDLP_RESULT_JSON is flat, deterministic, and timing-free (contains only
booleans/counts/verdict).  Finite benchmark only; no ECDLP complexity or
cryptographic security claim.
"""
import hashlib
import json
import random
import sys
import time

P = (1 << 256) - (1 << 32) - 977
B_COEF = 7
SEED = 8852
NUM_PAIRS = 2560
NS = (1, 4, 16, 64, 256)
REPS = 5
OPS_PER_REP = 15000


def on_curve(pt):
    x, y = pt
    return (y * y - (x * x % P * x + B_COEF)) % P == 0


def make_pairs(n=NUM_PAIRS):
    rng = random.Random(SEED)
    pts = []
    ctr = 0
    target_pool = 2 * n + 100
    while len(pts) < target_pool:
        h = hashlib.sha256(f"T-8852:{ctr}".encode("ascii")).digest()
        ctr += 1
        x = int.from_bytes(h, "big") % P
        rhs = (x * x % P * x + B_COEF) % P
        y = pow(rhs, (P + 1) // 4, P)
        if y * y % P == rhs:
            pts.append((x, y))
    pairs = []
    used = set()
    while len(pairs) < n:
        i = rng.randrange(len(pts))
        j = rng.randrange(len(pts))
        if i == j:
            continue
        a = pts[i]
        b = pts[j]
        if a[0] == b[0]:
            continue
        if (a[1] + b[1]) % P == 0:
            continue
        key = (i, j) if i < j else (j, i)
        if key in used:
            continue
        used.add(key)
        pairs.append((a, b))
    return pairs


def aff_add(p1, p2):
    x1, y1 = p1
    x2, y2 = p2
    lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_add(p1, p2):
    X1, Y1, Z1 = p1
    X2, Y2, Z2 = p2
    Z1Z1 = Z1 * Z1 % P
    Z2Z2 = Z2 * Z2 % P
    U1 = X1 * Z2Z2 % P
    U2 = X2 * Z1Z1 % P
    S1 = Y1 * Z2 % P * Z2Z2 % P
    S2 = Y2 * Z1 % P * Z1Z1 % P
    H = (U2 - U1) % P
    I = (2 * H) % P
    I = I * I % P
    J = H * I % P
    r = (2 * (S2 - S1)) % P
    V = U1 * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = (((Z1 + Z2) % P) ** 2 - Z1Z1 - Z2Z2) % P * H % P
    return (X3, Y3, Z3)


def jac_to_aff(jac):
    X, Y, Z = jac
    invZ = pow(Z, -1, P)
    invZ2 = invZ * invZ % P
    invZ3 = invZ2 * invZ % P
    return (X * invZ2 % P, Y * invZ3 % P)


def batch_aff_add(pairs):
    """N-parallel affine addition with Montgomery batch inversion."""
    n = len(pairs)
    dx = [0] * n
    dy = [0] * n
    for i in range(n):
        x1, y1 = pairs[i][0]
        x2, y2 = pairs[i][1]
        dx[i] = (x2 - x1) % P
        dy[i] = (y2 - y1) % P
    if n == 1:
        inv_total = pow(dx[0], -1, P)
        lam = dy[0] * inv_total % P
        x1, y1 = pairs[0][0]
        x2, _ = pairs[0][1]
        x3 = (lam * lam - x1 - x2) % P
        y3 = (lam * (x1 - x3) - y1) % P
        return [(x3, y3)]
    # Prefix products of dx[0..n-2] (n-2 multiplications), total product
    # with dx[n-1] (1 multiplication): n-1 multiplications.
    pref = [0] * (n - 1)
    pref[0] = dx[0]
    for i in range(1, n - 1):
        pref[i] = pref[i - 1] * dx[i] % P
    total = pref[n - 2] * dx[n - 1] % P
    # One Montgomery inversion for the whole batch.
    inv_total = pow(total, -1, P)
    invs = [0] * n
    for i in range(n - 1, 0, -1):
        invs[i] = inv_total * pref[i - 1] % P
        inv_total = inv_total * dx[i] % P
    invs[0] = inv_total
    out = []
    for i in range(n):
        x1, y1 = pairs[i][0]
        x2, _ = pairs[i][1]
        lam = dy[i] * invs[i] % P
        x3 = (lam * lam - x1 - x2) % P
        y3 = (lam * (x1 - x3) - y1) % P
        out.append((x3, y3))
    return out


def median(vals):
    s = sorted(vals)
    return s[len(s) // 2]


def main():
    t0 = time.perf_counter()
    violations = 0

    p_formula_ok = (P == (1 << 256) - (1 << 32) - 977)
    p_mod4_3_ok = (P % 4 == 3)
    gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    g_on_curve = on_curve((gx, gy))
    if not (p_formula_ok and p_mod4_3_ok and g_on_curve):
        violations += 1

    pairs = make_pairs(NUM_PAIRS)
    pairs_count_ok = len(pairs) == NUM_PAIRS
    endpoint_count = 0
    endpoint_on_curve = 0
    distinct_x_ok = True
    for a, b in pairs:
        endpoint_count += 2
        if on_curve(a):
            endpoint_on_curve += 1
        if on_curve(b):
            endpoint_on_curve += 1
        if a[0] == b[0] or (a[1] + b[1]) % P == 0:
            distinct_x_ok = False
    if not (pairs_count_ok and endpoint_on_curve == endpoint_count
            and distinct_x_ok):
        violations += 1

    # Verify all 2560 pairs for every N: batch-affine == standard affine ==
    # Jacobian-projective converted to affine (exact integer coordinates).
    agreement_counts = {}
    total_compared = 0
    total_agree_aff = 0
    total_agree_jac = 0
    total_output_on_curve = 0
    for N in NS:
        agree_aff = 0
        agree_jac = 0
        out_on_curve = 0
        compared = 0
        for start in range(0, NUM_PAIRS, N):
            chunk = pairs[start:start + N]
            bres = batch_aff_add(chunk)
            for (a, b), r in zip(chunk, bres):
                compared += 1
                sa = aff_add(a, b)
                sj = jac_to_aff(jac_add((a[0], a[1], 1), (b[0], b[1], 1)))
                if r == sa:
                    agree_aff += 1
                if r == sj:
                    agree_jac += 1
                if on_curve(r):
                    out_on_curve += 1
        agreement_counts[N] = (compared, agree_aff, agree_jac, out_on_curve)
        total_compared += compared
        total_agree_aff += agree_aff
        total_agree_jac += agree_jac
        total_output_on_curve += out_on_curve
        if not (compared == NUM_PAIRS and agree_aff == NUM_PAIRS
                and agree_jac == NUM_PAIRS and out_on_curve == NUM_PAIRS):
            violations += 1

    # Timing benchmark: median per-addition latency over REPS repetitions.
    lat_us = {}
    for N in NS:
        chunk = pairs[:N]
        batch_aff_add(chunk)  # warmup
        rounds = max(1, OPS_PER_REP // N)
        samples = []
        for _ in range(REPS):
            t_start = time.perf_counter()
            for _ in range(rounds):
                batch_aff_add(chunk)
            dt = time.perf_counter() - t_start
            samples.append(dt / rounds / N * 1e6)
        lat_us[N] = median(samples)

    speedup_vs_1 = {N: lat_us[1] / lat_us[N] for N in NS}
    throughput_rel_256 = {N: lat_us[256] / lat_us[N] for N in NS}
    throughput_ratio_64_256 = throughput_rel_256[64]
    speedup_64_ok = speedup_vs_1[64] >= 3.0
    saturation_ok = throughput_ratio_64_256 >= 0.90
    hypothesis_ok = speedup_64_ok and saturation_ok
    if not hypothesis_ok:
        violations += 1

    print("| N | us/addition | speedup vs N=1 | throughput rel. N=256 |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|", file=sys.stderr)
    for N in NS:
        print(
            f"| {N} | {lat_us[N]:.4f} | {speedup_vs_1[N]:.4f} | "
            f"{throughput_rel_256[N]:.4f} |",
            file=sys.stderr,
        )
    print(
        f"N=64 speedup vs N=1 = {speedup_vs_1[64]:.4f} (need >= 3.0); "
        f"N=64/N=256 throughput = {throughput_ratio_64_256:.4f} "
        f"(need >= 0.90)",
        file=sys.stderr,
    )

    out = {
        "task": "T-8852",
        "seed": SEED,
        "p_hex": hex(P),
        "b": B_COEF,
        "p_formula_ok": p_formula_ok,
        "p_mod4_3_ok": p_mod4_3_ok,
        "basepoint_on_curve_ok": g_on_curve,
        "pairs_total": NUM_PAIRS,
        "pairs_count_ok": pairs_count_ok,
        "input_endpoints_checked": endpoint_count,
        "input_endpoints_on_curve": endpoint_on_curve,
        "input_pairs_distinct_x_nonneg_ok": distinct_x_ok,
        "agreement_comparisons_total": total_compared,
        "agreement_matches_vs_affine_total": total_agree_aff,
        "agreement_matches_vs_jacobian_total": total_agree_jac,
        "batch_outputs_on_curve_total": total_output_on_curve,
        "all_agreement_100pct_ok": (
            total_compared == len(NS) * NUM_PAIRS
            and total_agree_aff == total_compared
            and total_agree_jac == total_compared
            and total_output_on_curve == total_compared
        ),
        "reps_per_N": REPS,
        "ops_per_rep_target": OPS_PER_REP,
        "n1_batch_inversions": 1,
        "n1_batch_multiplications": 0,
        "n4_batch_inversions": 1,
        "n4_batch_multiplications": 9,
        "n16_batch_inversions": 1,
        "n16_batch_multiplications": 45,
        "n64_batch_inversions": 1,
        "n64_batch_multiplications": 189,
        "n256_batch_inversions": 1,
        "n256_batch_multiplications": 765,
        "speedup_n64_vs_n1_ge_3p0_ok": speedup_64_ok,
        "throughput_n64_vs_n256_ge_0p90_ok": saturation_ok,
        "no_ecdlp_security_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "violations": violations,
        "ok": hypothesis_ok and violations == 0,
    }
    for N in NS:
        compared, agree_aff, agree_jac, out_on_curve = agreement_counts[N]
        out[f"n{N}_pairs_compared"] = compared
        out[f"n{N}_matches_affine"] = agree_aff
        out[f"n{N}_matches_jacobian"] = agree_jac
        out[f"n{N}_outputs_on_curve"] = out_on_curve
        out[f"n{N}_exact_agreement_ok"] = (
            agree_aff == NUM_PAIRS and agree_jac == NUM_PAIRS
        )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8852 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
