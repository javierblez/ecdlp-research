#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9009:
Lim-Lee 4-bit comb fixed-base scalar multiplication on secp256k1 vs 4-NAF.

Implements Jacobian dbl-2009-l and madd-2007-bl on secp256k1.  Benchmarks
200 seeded random 256-bit scalars using:
  (a) width-4 NAF scalar multiplication with precomputed G,3G,5G,7G;
  (b) 4-bit Lim-Lee comb (d=64) with 15 precomputed affine table points
      T[b] = sum_{j=0}^3 b_j * 2^{64*j} G, b in {1..15}.
Verifies 200/200 exact affine equality, reports exact online doublings,
additions, total ops, reduction percentage, wall-clock speedup, and verdict.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite implementation benchmark only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 9009
P = (1 << 256) - (1 << 32) - 977
N_ORD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
TRIALS = 200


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


class JacEngine:
    def __init__(self):
        self.dbls = 0
        self.adds = 0

    def reset(self):
        self.dbls = 0
        self.adds = 0

    def dbl(self, J):
        if J is None:
            return None
        X, Y, Z = J
        p = P
        self.dbls += 1
        if Z % p == 0:
            return None
        A = X * X % p
        B = Y * Y % p
        C = B * B % p
        D = (((X + B) * (X + B) - A - C) << 1) % p
        E = 3 * A % p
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
        p = P
        if Z1 % p == 0:
            return (x2, y2, 1)
        Z1Z1 = Z1 * Z1 % p
        U2 = x2 * Z1Z1 % p
        S2 = y2 * Z1 * Z1Z1 % p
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

    def to_aff(self, J):
        if J is None:
            return None
        X, Y, Z = J
        if Z % P == 0:
            return None
        zi = pow(Z, -1, P)
        z2 = zi * zi % P
        z3 = z2 * zi % P
        return (X * z2 % P, Y * z3 % P)

    def mul_unreduced(self, k, Pt_aff):
        if Pt_aff is None or k == 0:
            return None
        res = None
        cur = (Pt_aff[0], Pt_aff[1], 1)
        n = k
        while n > 0:
            if n & 1:
                res = self.add(res, cur)
            cur = self.dbl(cur)
            n >>= 1
        return res


def wnaf(k, w=4):
    """Return width-w NAF digits LSB first."""
    digits = []
    n = k
    while n > 0:
        if n & 1:
            d = n & ((1 << w) - 1)
            if d >= (1 << (w - 1)):
                d -= (1 << w)
            n -= d
            digits.append(d)
        else:
            digits.append(0)
        n >>= 1
    return digits


def build_naf_precomp():
    """Precompute affine 1G,3G,5G,7G using Jacobian arithmetic."""
    eng = JacEngine()
    Gj = (GX, GY, 1)
    G2 = eng.dbl(Gj)
    pts = {}
    cur = Gj
    for odd in (1, 3, 5, 7):
        pts[odd] = eng.to_aff(cur)
        if odd != 7:
            cur = eng.add(cur, G2)
    # Verify precomputed points are on curve and pair multiples.
    for odd, pt in pts.items():
        if (pt[1] * pt[1] - (pow(pt[0], 3, P) + 7)) % P != 0:
            raise RuntimeError("bad NAF precomp")
    signed = {}
    for odd, pt in pts.items():
        signed[odd] = pt
        signed[-odd] = (pt[0], (-pt[1]) % P)
    return signed


def naf_mul(eng, k, precomp):
    digits = wnaf(k, 4)
    R = None
    for d in reversed(digits):
        if R is not None:
            R = eng.dbl(R)
        if d != 0:
            Q = precomp[d]
            R = eng.madd(R, Q)
    return R, len(digits)


def build_comb_table():
    """Precompute affine T[b] = sum_{j=0}^3 b_j * 2^{64*j} G, b=1..15."""
    eng = JacEngine()
    base_pts = []
    cur = (GX, GY, 1)
    for j in range(4):
        base_pts.append(eng.to_aff(cur))
        for _ in range(64):
            cur = eng.dbl(cur)
    # Check base points: 2^{64*j} G; build table.
    table = {}
    for b in range(1, 16):
        acc = None
        for j in range(4):
            if (b >> j) & 1:
                acc = eng.add(acc, (base_pts[j][0], base_pts[j][1], 1))
        pt = eng.to_aff(acc)
        if pt is None or (pt[1] * pt[1] - (pow(pt[0], 3, P) + 7)) % P != 0:
            raise RuntimeError("bad comb table")
        table[b] = pt
    return table


def comb_mul(eng, k, table):
    mask64 = (1 << 64) - 1
    words = [(k >> (64 * j)) & mask64 for j in range(4)]
    R = None
    for i in range(63, -1, -1):
        if i != 63:
            R = eng.dbl(R)
        idx = ((words[0] >> i) & 1) | (((words[1] >> i) & 1) << 1) | \
              (((words[2] >> i) & 1) << 2) | (((words[3] >> i) & 1) << 3)
        if idx != 0:
            R = eng.madd(R, table[idx])
    return R


def main():
    t0 = time.perf_counter()
    violations = 0
    engine = JacEngine()

    p_ok = (P == (1 << 256) - (1 << 32) - 977)
    g_ok = (GY * GY - (pow(GX, 3, P) + 7)) % P == 0
    nG = aff_mul_unreduced(N_ORD, G)
    nm1G = aff_mul_unreduced(N_ORD - 1, G)
    order_ok = (nG is None and nm1G == (GX, (-GY) % P))
    if not (p_ok and g_ok and order_ok):
        violations += 1

    naf_precomp = build_naf_precomp()
    comb_table = build_comb_table()

    rng = random.Random(SEED)
    scalars = []
    seen = set()
    while len(scalars) < TRIALS:
        k = rng.randrange(1 << 255, N_ORD)
        if k in seen:
            continue
        seen.add(k)
        scalars.append(k)

    # Warm up both paths outside timing/counting.
    naf_mul(engine, scalars[0], naf_precomp)
    comb_mul(engine, scalars[0], comb_table)

    exact_matches = 0
    naf_dbls_total = 0
    naf_adds_total = 0
    comb_dbls_total = 0
    comb_adds_total = 0
    naf_wall_total = 0.0
    comb_wall_total = 0.0
    naf_digits_total = 0

    for trial, k in enumerate(scalars):
        if trial % 2 == 0:
            engine.reset()
            t0n = time.perf_counter()
            J_naf, n_digits = naf_mul(engine, k, naf_precomp)
            t1n = time.perf_counter()
            nd, na = engine.dbls, engine.adds
            engine.reset()
            t0c = time.perf_counter()
            J_comb = comb_mul(engine, k, comb_table)
            t1c = time.perf_counter()
            cd, ca = engine.dbls, engine.adds
        else:
            engine.reset()
            t0c = time.perf_counter()
            J_comb = comb_mul(engine, k, comb_table)
            t1c = time.perf_counter()
            cd, ca = engine.dbls, engine.adds
            engine.reset()
            t0n = time.perf_counter()
            J_naf, n_digits = naf_mul(engine, k, naf_precomp)
            t1n = time.perf_counter()
            nd, na = engine.dbls, engine.adds
        naf_dbls_total += nd
        naf_adds_total += na
        comb_dbls_total += cd
        comb_adds_total += ca
        naf_digits_total += n_digits
        naf_wall_total += (t1n - t0n)
        comb_wall_total += (t1c - t0c)
        A_naf = engine.to_aff(J_naf)
        A_comb = engine.to_aff(J_comb)
        if A_naf == A_comb and A_naf is not None:
            all_exact = True
        else:
            all_exact = False
            violations += 1
        if not all_exact:
            # keep counting; final mismatch count reflects exact matches
            pass
        else:
            exact_matches += 1
        if trial < 5:
            # Independent affine spot check on first five scalars.
            if A_naf != aff_mul_unreduced(k, G):
                violations += 1

    naf_ops_total = naf_dbls_total + naf_adds_total
    comb_ops_total = comb_dbls_total + comb_adds_total
    op_reduction_pct = 100.0 * (naf_ops_total - comb_ops_total) / naf_ops_total
    wall_speedup = (naf_wall_total / comb_wall_total
                    if comb_wall_total > 0 else 0.0)

    mean_naf_dbl = naf_dbls_total / TRIALS
    mean_naf_add = naf_adds_total / TRIALS
    mean_comb_dbl = comb_dbls_total / TRIALS
    mean_comb_add = comb_adds_total / TRIALS
    mean_naf_digits = naf_digits_total / TRIALS
    naf_wall_per = naf_wall_total / TRIALS
    comb_wall_per = comb_wall_total / TRIALS

    exact_ok = (exact_matches == TRIALS)
    comb_dbl_ok = (comb_dbls_total == 63 * TRIALS)
    comb_add_ok = (comb_adds_total <= 64 * TRIALS)
    reduction_ok = (op_reduction_pct > 55.0)
    speedup_ok = (wall_speedup >= 2.2)
    hypothesis_ok = (
        p_ok and g_ok and order_ok
        and exact_ok and comb_dbl_ok and comb_add_ok
        and reduction_ok and speedup_ok
    )
    computation_ok = (
        violations == 0
        and p_ok and g_ok and order_ok
        and exact_ok and comb_dbl_ok and comb_add_ok
    )

    out = {
        "task": "T-9009",
        "seed": SEED,
        "curve": "secp256k1",
        "trials": TRIALS,
        "p_hex": hex(P),
        "n_hex": hex(N_ORD),
        "p_formula_ok": p_ok,
        "g_on_curve_ok": g_ok,
        "unreduced_nG_O_ok": nG is None,
        "unreduced_nm1G_neq_ok": nm1G == (GX, (-GY) % P),
        "exact_affine_matches": exact_matches,
        "exact_affine_all_ok": exact_ok,
        "naf_mean_doublings": round(mean_naf_dbl, 4),
        "naf_mean_additions": round(mean_naf_add, 4),
        "naf_mean_digits": round(mean_naf_digits, 4),
        "naf_total_doublings": naf_dbls_total,
        "naf_total_additions": naf_adds_total,
        "naf_total_ops": naf_ops_total,
        "naf_mean_ops": round(naf_ops_total / TRIALS, 4),
        "comb_d_mean_doublings": round(mean_comb_dbl, 4),
        "comb_mean_additions": round(mean_comb_add, 4),
        "comb_total_doublings": comb_dbls_total,
        "comb_total_additions": comb_adds_total,
        "comb_total_ops": comb_ops_total,
        "comb_mean_ops": round(comb_ops_total / TRIALS, 4),
        "comb_exact_63_doublings_ok": comb_dbl_ok,
        "comb_additions_le_64_each_ok": comb_add_ok,
        "op_reduction_percent": round(op_reduction_pct, 4),
        "op_reduction_gt_55pct_ok": reduction_ok,
        "wall_speedup_ge_2p2_ok": speedup_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| method | mean dbl | mean add | mean ops | op reduction | wall speedup | exact |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---|", file=sys.stderr)
    print(
        f"| 4-NAF | {mean_naf_dbl:.3f} | {mean_naf_add:.3f} | "
        f"{naf_ops_total/TRIALS:.3f} | - | - | {exact_matches}/{TRIALS} |",
        file=sys.stderr,
    )
    print(
        f"| 4-bit comb | {mean_comb_dbl:.3f} | {mean_comb_add:.3f} | "
        f"{comb_ops_total/TRIALS:.3f} | {op_reduction_pct:.2f}% | "
        f"{wall_speedup:.3f}x | {exact_matches}/{TRIALS} |",
        file=sys.stderr,
    )
    print(
        f"NAF wall total {naf_wall_total:.6f}s ({naf_wall_per*1e3:.4f} ms/scalar), "
        f"comb wall total {comb_wall_total:.6f}s ({comb_wall_per*1e3:.4f} ms/scalar)",
        file=sys.stderr,
    )
    print(
        f"Completed T-9009 verification in {elapsed:.3f}s; "
        f"exact={exact_matches}/{TRIALS}, reduction={op_reduction_pct:.2f}%, "
        f"speedup={wall_speedup:.3f}x, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}", file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
