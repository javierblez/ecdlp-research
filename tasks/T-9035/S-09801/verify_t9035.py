#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9035:
Batch Schnorr signature verification via Pippenger bucket MSM on secp256k1.

Implements secp256k1 Jacobian dbl-2009-l, general add-2007-bl, and mixed
madd-2007-bl.  Generates distinct public keys and valid Schnorr signatures
(R_i, s_i) with s_i = r_i + e_i*x_i (mod n) and e_i = H(R_i || P_i || m_i).
Compares individual verification s_i G = R_i + e_i P_i against randomized
batch verification of N in {16, 32, 64} using 128-bit weights a_i:
  (sum a_i s_i) G = sum a_i R_i + sum (a_i e_i) P_i
evaluated as one Pippenger bucket MSM of 2N+1 affine points.  Tests 10
valid N=64 batches and 20 single-signature-tampered N=64 batches.

Emits flat timing-free scalar ECDLP_RESULT_JSON; wall timings are printed
only on stderr.
Finite implementation benchmark only; no general ECDLP/security claim.
"""
import hashlib
import json
import random
import sys
import time

SEED = 9035
P = (1 << 256) - (1 << 32) - 977
N_ORD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
BENCH_NS = (16, 32, 64)
TRIALS_PER_N = 3
SOUND_N = 64
VALID_BATCHES = 10
TAMPERED_BATCHES = 20
OP_THRESHOLD = 4.0
WALL_THRESHOLD = 3.0
WEIGHT_BITS = 128


def aff_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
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
    R = None
    Q = Pt
    m = k
    while m > 0:
        if m & 1:
            R = aff_add(R, Q)
        Q = aff_add(Q, Q)
        m >>= 1
    return R


def on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, P) + 7)) % P == 0


class JacEngine:
    def __init__(self):
        self.dbls = 0
        self.adds = 0

    def reset(self):
        self.dbls = 0
        self.adds = 0

    def dbl(self, A):
        if A is None:
            return None
        X, Y, Z = A
        if Z % P == 0:
            return None
        self.dbls += 1
        p = P
        X2 = X * X % p
        Y2 = Y * Y % p
        C = Y2 * Y2 % p
        D = (((X + Y2) * (X + Y2) - X2 - C) << 1) % p
        E = 3 * X2 % p
        F = E * E % p
        X3 = (F - (D << 1)) % p
        Y3 = (E * (D - X3) - (C << 3)) % p
        Z3 = (Y * Z << 1) % p
        if Z3 % p == 0:
            return None
        return (X3, Y3, Z3)

    def add(self, A, B):
        if A is None:
            return B
        if B is None:
            return A
        X1, Y1, Z1 = A
        X2, Y2, Z2 = B
        p = P
        if Z1 % p == 0:
            return B
        if Z2 % p == 0:
            return A
        Z1Z1 = Z1 * Z1 % p
        Z2Z2 = Z2 * Z2 % p
        U1 = X1 * Z2Z2 % p
        U2 = X2 * Z1Z1 % p
        S1 = Y1 * Z2 % p * Z2Z2 % p
        S2 = Y2 * Z1 % p * Z1Z1 % p
        H = (U2 - U1) % p
        R = (S2 - S1) % p
        if H == 0:
            if R == 0:
                return self.dbl(A)
            return None
        self.adds += 1
        HH = H * H % p
        HHH = H * HH % p
        V = U1 * HH % p
        X3 = (R * R - HHH - (V << 1)) % p
        Y3 = (R * (V - X3) - S1 * HHH) % p
        Z3 = H * Z1 % p * Z2 % p
        if Z3 % p == 0:
            return None
        return (X3, Y3, Z3)

    def madd(self, A, Q_aff):
        if A is None:
            if Q_aff is None:
                return None
            return (Q_aff[0], Q_aff[1], 1)
        if Q_aff is None:
            return A
        X1, Y1, Z1 = A
        x2, y2 = Q_aff
        p = P
        if Z1 % p == 0:
            return (x2, y2, 1)
        Z1Z1 = Z1 * Z1 % p
        U2 = x2 * Z1Z1 % p
        S2 = y2 * Z1 % p * Z1Z1 % p
        H = (U2 - X1) % p
        HH = H * H % p
        if H == 0:
            if S2 == Y1:
                return self.dbl(A)
            return None
        self.adds += 1
        I = HH << 2
        J = H * I % p
        r = (S2 - Y1) << 1
        V = X1 * I % p
        X3 = (r * r - J - (V << 1)) % p
        Y3 = (r * (V - X3) - ((Y1 * J) << 1)) % p
        Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % p
        if Z3 % p == 0:
            return None
        return (X3, Y3, Z3)


def jac_to_aff(A):
    if A is None:
        return None
    X, Y, Z = A
    if Z % P == 0:
        return None
    zi = pow(Z, -1, P)
    z2 = zi * zi % P
    z3 = z2 * zi % P
    return (X * z2 % P, Y * z3 % P)


def jac_eq(A, B):
    if A is None and B is None:
        return True
    if A is None or B is None:
        return False
    X1, Y1, Z1 = A
    X2, Y2, Z2 = B
    if Z1 % P == 0 and Z2 % P == 0:
        return True
    if Z1 % P == 0 or Z2 % P == 0:
        return False
    Z1Z1 = Z1 * Z1 % P
    Z2Z2 = Z2 * Z2 % P
    return ((X1 * Z2Z2 - X2 * Z1Z1) % P == 0 and
            (Y1 * Z2 % P * Z2Z2 - Y2 * Z1 % P * Z1Z1) % P == 0)


def jac_is_inf(A):
    return A is None or A[2] % P == 0


def scalar_mul_aff(engine, k, Pt):
    """MSB-first binary double-and-add with affine base; top init free."""
    if k <= 0 or Pt is None:
        return None
    bits = bin(k)[2:]
    R = (Pt[0], Pt[1], 1)
    for bit in bits[1:]:
        R = engine.dbl(R)
        if bit == "1":
            R = engine.madd(R, Pt)
    return R


def challenge(R, Ppt, msg_id):
    data = (R[0].to_bytes(32, "big") + R[1].to_bytes(32, "big") +
            Ppt[0].to_bytes(32, "big") + Ppt[1].to_bytes(32, "big") +
            msg_id.to_bytes(8, "big"))
    e = int.from_bytes(hashlib.sha256(data).digest(), "big") % N_ORD
    if e == 0:
        e = 1
    return e


def batch_weights(rng, n):
    return [rng.randrange(1, 1 << WEIGHT_BITS) for _ in range(n)]


def individual_verify(engine, sig):
    R, Ppt, e, s = sig
    lhs = scalar_mul_aff(engine, s, G)
    ep = scalar_mul_aff(engine, e, Ppt)
    rhs = engine.madd(ep, R)
    return jac_eq(lhs, rhs)


def pippenger_msm(engine, scalars, points, c):
    B = 1 << c
    W = (256 + c - 1) // c
    mask = B - 1
    acc = None
    for w in range(W - 1, -1, -1):
        if acc is not None:
            for _ in range(c):
                acc = engine.dbl(acc)
        buckets = [None] * B
        shift = w * c
        for k, Pt in zip(scalars, points):
            if k == 0 or Pt is None:
                continue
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


def comb_window(n):
    # Near-optimal for 2N+1 points at 256-bit scalars: 3,4,5 for N=16,32,64.
    return max(2, (2 * n).bit_length() - 3)


def batch_verify(engine, sigs, weights, c):
    total_s = 0
    for (R, Ppt, e, s), a in zip(sigs, weights):
        total_s = (total_s + a * s) % N_ORD
    points = []
    scalars = []
    for (R, Ppt, e, s), a in zip(sigs, weights):
        points.append(R)
        scalars.append(a % N_ORD)
        points.append(Ppt)
        scalars.append((a * e) % N_ORD)
    points.append(G)
    scalars.append((-total_s) % N_ORD)
    return jac_is_inf(pippenger_msm(engine, scalars, points, c))


def main():
    t0 = time.perf_counter()
    violations = 0
    gen_engine = JacEngine()
    bench_engine = JacEngine()

    p_ok = (P == (1 << 256) - (1 << 32) - 977)
    g_ok = on_curve(G)
    nG = aff_mul_unreduced(N_ORD, G)
    nm1G = aff_mul_unreduced(N_ORD - 1, G)
    order_ok = (nG is None and nm1G == (GX, (-GY) % P))
    if not (p_ok and g_ok and order_ok):
        violations += 1

    rng_keys = random.Random(SEED * 100000 + 1)
    private_keys = []
    pub_keys = []
    seen_pub = set()
    while len(private_keys) < SOUND_N:
        x = rng_keys.randrange(1, N_ORD)
        if x in private_keys:
            continue
        Ppt = jac_to_aff(scalar_mul_aff(gen_engine, x, G))
        if Ppt is None or not on_curve(Ppt) or Ppt in seen_pub:
            continue
        private_keys.append(x)
        pub_keys.append(Ppt)
        seen_pub.add(Ppt)
    keys_distinct_ok = (len(seen_pub) == SOUND_N and
                        all(on_curve(Pt) for Pt in pub_keys))
    if not keys_distinct_ok:
        violations += 1

    def make_batch(rng, n, batch_id, tamper_pos=None):
        sigs = []
        tamper_delta = 0
        for i in range(n):
            x = private_keys[i]
            Ppt = pub_keys[i]
            while True:
                r = rng.randrange(1, N_ORD)
                R = jac_to_aff(scalar_mul_aff(gen_engine, r, G))
                if R is None or not on_curve(R):
                    continue
                msg_id = batch_id * 1000 + i + 1
                e = challenge(R, Ppt, msg_id)
                s = (r + e * x) % N_ORD
                if s != 0:
                    break
            if tamper_pos is not None and i == tamper_pos:
                s_orig = s
                s = (s + 1) % N_ORD
                if s == 0:
                    s = (s + 2) % N_ORD
                tamper_delta = (s - s_orig) % N_ORD
            sigs.append((R, Ppt, e, s))
        return sigs, tamper_delta

    rng_sound = random.Random(SEED * 100000 + 2)
    valid_accept = 0
    valid_individual_spot = 0
    for b in range(VALID_BATCHES):
        sigs, _ = make_batch(rng_sound, SOUND_N, 100 + b)
        weights = batch_weights(rng_sound, SOUND_N)
        c = comb_window(SOUND_N)
        if batch_verify(bench_engine, sigs, weights, c):
            valid_accept += 1
        else:
            violations += 1
        bench_engine.reset()
        if individual_verify(bench_engine, sigs[0]):
            valid_individual_spot += 1
        else:
            violations += 1

    tampered_reject = 0
    tampered_individual_reject = 0
    tamper_delta_nonzero = 0
    for b in range(TAMPERED_BATCHES):
        tpos = (b * 7 + 3) % SOUND_N
        sigs, delta = make_batch(rng_sound, SOUND_N, 200 + b, tamper_pos=tpos)
        weights = batch_weights(rng_sound, SOUND_N)
        c = comb_window(SOUND_N)
        if not batch_verify(bench_engine, sigs, weights, c):
            tampered_reject += 1
        else:
            violations += 1
        if delta % N_ORD != 0:
            tamper_delta_nonzero += 1
        bench_engine.reset()
        if not individual_verify(bench_engine, sigs[tpos]):
            tampered_individual_reject += 1
        else:
            violations += 1

    key_batch, _ = make_batch(rng_sound, SOUND_N, 999)
    # Warm up timing paths outside measurements.
    warm_weights = batch_weights(rng_sound, 4)
    batch_verify(bench_engine, key_batch[:4], warm_weights, comb_window(4))
    bench_engine.reset()
    individual_verify(bench_engine, key_batch[0])

    out = {
        "task": "T-9035",
        "seed": SEED,
        "curve": "secp256k1",
        "p_hex": hex(P),
        "n_hex": hex(N_ORD),
        "p_formula_ok": p_ok,
        "g_on_curve_ok": g_ok,
        "unreduced_nG_O_ok": nG is None,
        "unreduced_nm1G_neg_ok": nm1G == (GX, (-GY) % P),
        "distinct_public_keys_ok": keys_distinct_ok,
        "soundness_valid_batches": VALID_BATCHES,
        "soundness_valid_accept": valid_accept,
        "soundness_valid_individual_spot_ok": valid_individual_spot,
        "soundness_tampered_batches": TAMPERED_BATCHES,
        "soundness_tampered_reject": tampered_reject,
        "soundness_tampered_individual_reject": tampered_individual_reject,
        "soundness_tampered_delta_nonzero": tamper_delta_nonzero,
        "soundness_10_of_10_valid_ok": valid_accept == VALID_BATCHES,
        "soundness_20_of_20_reject_ok": tampered_reject == TAMPERED_BATCHES,
        "trials_per_n": TRIALS_PER_N,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| N | trial | c | indiv dbl | indiv add | indiv ops | "
        "batch dbl | batch add | batch ops | op speedup | indiv ms | "
        "batch ms | wall speedup |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        file=sys.stderr,
    )
    all_bench_exact = True
    n64_op_ok = False
    n64_wall_ok = False
    n64_op_speedup = 0.0
    n64_wall_speedup = 0.0
    n64_ind_ops = 0
    n64_batch_ops = 0
    n64_ind_ms = 0.0
    n64_batch_ms = 0.0
    for n in BENCH_NS:
        sigs = key_batch[:n]
        c = comb_window(n)
        rng_bench = random.Random(SEED * 100000 + 50 + n)
        ind_ops_list = []
        batch_ops_list = []
        ind_dbl_list = []
        ind_add_list = []
        batch_dbl_list = []
        batch_add_list = []
        ind_wall = 0.0
        batch_wall = 0.0
        exact_ok = True
        for trial in range(TRIALS_PER_N):
            weights = batch_weights(rng_bench, n)
            if trial % 2 == 0:
                bench_engine.reset()
                ts = time.perf_counter()
                ind_results = [individual_verify(bench_engine, sig)
                               for sig in sigs]
                te = time.perf_counter()
                idbl, iadd = bench_engine.dbls, bench_engine.adds
                bench_engine.reset()
                tsb = time.perf_counter()
                b_ok = batch_verify(bench_engine, sigs, weights, c)
                teb = time.perf_counter()
                bdbl, badd = bench_engine.dbls, bench_engine.adds
            else:
                bench_engine.reset()
                tsb = time.perf_counter()
                b_ok = batch_verify(bench_engine, sigs, weights, c)
                teb = time.perf_counter()
                bdbl, badd = bench_engine.dbls, bench_engine.adds
                bench_engine.reset()
                ts = time.perf_counter()
                ind_results = [individual_verify(bench_engine, sig)
                               for sig in sigs]
                te = time.perf_counter()
                idbl, iadd = bench_engine.dbls, bench_engine.adds
            iops = idbl + iadd
            bops = bdbl + badd
            ind_ops_list.append(iops)
            batch_ops_list.append(bops)
            ind_dbl_list.append(idbl)
            ind_add_list.append(iadd)
            batch_dbl_list.append(bdbl)
            batch_add_list.append(badd)
            ind_wall += te - ts
            batch_wall += teb - tsb
            if not all(ind_results) or not b_ok:
                exact_ok = False
                violations += 1
            op_speed = iops / bops if bops else 0.0
            wall_speed = ((te - ts) / (teb - tsb)
                          if (teb - tsb) > 0 else 0.0)
            print(
                f"| {n} | {trial} | {c} | {idbl} | {iadd} | {iops} | "
                f"{bdbl} | {badd} | {bops} | {op_speed:.4f}x | "
                f"{(te-ts)*1000:.4f} | {(teb-tsb)*1000:.4f} | "
                f"{wall_speed:.4f}x |",
                file=sys.stderr,
            )
        mean_ind_ops = sum(ind_ops_list) / TRIALS_PER_N
        mean_batch_ops = sum(batch_ops_list) / TRIALS_PER_N
        op_speedup = mean_ind_ops / mean_batch_ops if mean_batch_ops else 0.0
        wall_speedup = ind_wall / batch_wall if batch_wall else 0.0
        if not exact_ok:
            all_bench_exact = False
        mean_ind_dbl = sum(ind_dbl_list) / TRIALS_PER_N
        mean_ind_add = sum(ind_add_list) / TRIALS_PER_N
        mean_batch_dbl = sum(batch_dbl_list) / TRIALS_PER_N
        mean_batch_add = sum(batch_add_list) / TRIALS_PER_N
        out.update({
            f"n{n}_window_width": c,
            f"n{n}_trials": TRIALS_PER_N,
            f"n{n}_ind_mean_doublings": round(mean_ind_dbl, 4),
            f"n{n}_ind_mean_additions": round(mean_ind_add, 4),
            f"n{n}_ind_mean_ops": round(mean_ind_ops, 4),
            f"n{n}_batch_mean_doublings": round(mean_batch_dbl, 4),
            f"n{n}_batch_mean_additions": round(mean_batch_add, 4),
            f"n{n}_batch_mean_ops": round(mean_batch_ops, 4),
            f"n{n}_op_speedup_ratio": round(op_speedup, 4),
            f"n{n}_op_speedup_gt_4p0_ok": op_speedup > OP_THRESHOLD,
            f"n{n}_wall_speedup_ge_3p0_ok": wall_speedup >= WALL_THRESHOLD,
            f"n{n}_exact_all_ok": exact_ok,
        })
        if n == 64:
            n64_op_ok = op_speedup > OP_THRESHOLD
            n64_wall_ok = wall_speedup >= WALL_THRESHOLD
            n64_op_speedup = op_speedup
            n64_wall_speedup = wall_speedup
            n64_ind_ops = mean_ind_ops
            n64_batch_ops = mean_batch_ops
            n64_ind_ms = ind_wall * 1000.0 / TRIALS_PER_N
            n64_batch_ms = batch_wall * 1000.0 / TRIALS_PER_N
        print(
            f"| N={n} mean | {TRIALS_PER_N} | {c} | "
            f"{mean_ind_dbl:.2f} | {mean_ind_add:.2f} | "
            f"{mean_ind_ops:.2f} | {mean_batch_dbl:.2f} | "
            f"{mean_batch_add:.2f} | {mean_batch_ops:.2f} | "
            f"{op_speedup:.4f}x | {ind_wall*1000/TRIALS_PER_N:.4f} | "
            f"{batch_wall*1000/TRIALS_PER_N:.4f} | {wall_speedup:.4f}x |",
            file=sys.stderr,
        )

    sound_ok = (
        valid_accept == VALID_BATCHES
        and valid_individual_spot == VALID_BATCHES
        and tampered_reject == TAMPERED_BATCHES
        and tampered_individual_reject == TAMPERED_BATCHES
        and tamper_delta_nonzero == TAMPERED_BATCHES
    )
    hypothesis_ok = (
        sound_ok and n64_op_ok and n64_wall_ok and all_bench_exact
    )
    computation_ok = (
        violations == 0 and p_ok and g_ok and order_ok
        and keys_distinct_ok and all_bench_exact and sound_ok
    )
    out.update({
        "n64_op_speedup_ratio": round(n64_op_speedup, 4),
        "n64_op_speedup_gt_4p0_ok": n64_op_ok,
        "n64_wall_speedup_ge_3p0_ok": n64_wall_ok,
        "all_bench_exact_ok": all_bench_exact,
        "all_soundness_ok": sound_ok,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
        "violations": violations,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Soundness: valid accept {valid_accept}/{VALID_BATCHES}, "
        f"valid individual spot {valid_individual_spot}/{VALID_BATCHES}, "
        f"tampered reject {tampered_reject}/{TAMPERED_BATCHES}, "
        f"tampered individual reject "
        f"{tampered_individual_reject}/{TAMPERED_BATCHES}",
        file=sys.stderr,
    )
    print(
        f"N=64: op speedup {n64_op_speedup:.4f}x "
        f"(ind {n64_ind_ops:.2f} vs batch {n64_batch_ops:.2f} ops), "
        f"wall speedup {n64_wall_speedup:.4f}x "
        f"(ind {n64_ind_ms:.4f} ms vs batch {n64_batch_ms:.4f} ms)",
        file=sys.stderr,
    )
    print(
        f"Completed T-9035 in {elapsed:.3f}s; "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
