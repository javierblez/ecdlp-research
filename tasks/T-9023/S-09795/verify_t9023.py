#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9023:
Exact algebraic ECDSA key recovery from affine-related nonces on
secp256k1, plus LLL differential-HNP recovery for unknown small drift.

Part (a): Simulate ECDSA signing on secp256k1 (p = 2^256 - 2^32 - 977,
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141)
with known affine nonce relations k2 = a*k1 + b (mod n) for
  (a,b) = (1,0), (1,1), and
  (6364136223846793005, 1442695040888963407),
100 seeded trials each.  Recover d by the closed-form rational formula
    d = (a*s2*z1 - s1*z2 + b*s1*s2) * (s1*r2 - a*s2*r1)^{-1} mod n
and check exact equality with the true 256-bit private key.

Part (b): 30 seeded trials with 3 consecutive signatures and unknown
small offsets k_{i+1} = k_i + b_i (mod n), |b_i| < 2^120.  Build the
2-equation differential HNP Kannan lattice and solve by exact integer
LLL (delta = 99/100) with exact Fraction LLL certification, then
validate the recovered candidate against the signatures and drift bound.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite ECDSA simulation/lattice benchmark only; no ECDLP complexity or
deployed-curve security claim.
"""
from fractions import Fraction
import json
import random
import sys
import time

SEED = 9023
P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
KNOWN_REGIMES = (
    ("nonce_reuse_1_0", 1, 0),
    ("counter_1_1", 1, 1),
    ("lcg", 6364136223846793005, 1442695040888963407),
)
KNOWN_TRIALS = 100
LLL_TRIALS = 30
LLL_BOUND_BITS = 120
LLL_B = 1 << LLL_BOUND_BITS
LLL_MIN_RECOVERED = 27  # >= 90% of 30
DELTA_NUM = 99
DELTA_DEN = 100


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def nearest_int_div(num, den):
    return (2 * num + den) // (2 * den)


def integer_lll(basis):
    """Exact integer LLL (Cohen Algorithm 2.6.7), delta = 99/100."""
    d = len(basis)
    B = [row[:] for row in basis]
    D_arr = [1] * (d + 1)
    lam = [[0] * d for _ in range(d)]

    def incremental_gs(k):
        for j in range(k + 1):
            u = dot(B[k], B[j])
            for i in range(j):
                u = (D_arr[i + 1] * u - lam[k][i] * lam[j][i]) // D_arr[i]
            if j < k:
                lam[k][j] = u
            else:
                D_arr[k + 1] = u

    def red(k, l):
        if 2 * abs(lam[k][l]) <= D_arr[l + 1]:
            return
        q_int = nearest_int_div(lam[k][l], D_arr[l + 1])
        bk = B[k]
        bl = B[l]
        for idx in range(d):
            bk[idx] -= q_int * bl[idx]
        lam[k][l] -= q_int * D_arr[l + 1]
        for i in range(l):
            lam[k][i] -= q_int * lam[l][i]

    def swap_rows(k):
        B[k], B[k - 1] = B[k - 1], B[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        lam_kk1 = lam[k][k - 1]
        b_new = (D_arr[k - 1] * D_arr[k + 1] +
                 lam_kk1 * lam_kk1) // D_arr[k]
        for i in range(k + 1, k_max + 1):
            t = lam[i][k]
            lam[i][k] = (D_arr[k + 1] * lam[i][k - 1] -
                         lam_kk1 * t) // D_arr[k]
            lam[i][k - 1] = (b_new * t + lam_kk1 * lam[i][k]) // D_arr[k + 1]
        D_arr[k] = b_new

    incremental_gs(0)
    k = 1
    k_max = 0
    while k < d:
        if k > k_max:
            k_max = k
            incremental_gs(k)
        red(k, k - 1)
        lhs = DELTA_DEN * (D_arr[k - 1] * D_arr[k + 1] +
                           lam[k][k - 1] ** 2)
        rhs = DELTA_NUM * D_arr[k] ** 2
        if lhs < rhs:
            swap_rows(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return B


def exact_lll_certify(B):
    """Exact Fraction Gram-Schmidt certification of size/Lovasz conditions."""
    d = len(B)
    bstar = []
    norm2 = []
    mu = [[Fraction(0)] * d for _ in range(d)]
    size_ok = True
    lovasz_ok = True
    delta = Fraction(DELTA_NUM, DELTA_DEN)
    for i in range(d):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][c]) * bstar[j][c] for c in range(d))
            m = num / norm2[j]
            mu[i][j] = m
            if abs(m) > Fraction(1, 2):
                size_ok = False
            for c in range(d):
                v[c] -= m * bstar[j][c]
        n2 = sum(x * x for x in v)
        if n2 <= 0:
            return False, False
        bstar.append(v)
        norm2.append(n2)
        if i >= 1 and norm2[i] < (delta - mu[i][i - 1] ** 2) * norm2[i - 1]:
            lovasz_ok = False
    return size_ok, lovasz_ok


# --- secp256k1 Jacobian arithmetic (a = 0) ---
def jac_double(A):
    if A is None:
        return None
    X, Y, Z = A
    if Y == 0 or Z == 0:
        return None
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


def jac_add(A, B):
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
            return jac_double(A)
        return None
    HH = H * H % p
    HHH = H * HH % p
    V = U1 * HH % p
    X3 = (R * R - HHH - (V << 1)) % p
    Y3 = (R * (V - X3) - S1 * HHH) % p
    Z3 = H * Z1 % p * Z2 % p
    if Z3 % p == 0:
        return None
    return (X3, Y3, Z3)


def point_mul_x(k):
    """Affine x-coordinate of [k]G on secp256k1 (strictly unreduced loop)."""
    if k <= 0:
        raise ValueError("k must be positive")
    R = None
    Q = (GX, GY, 1)
    m = k
    while m > 0:
        if m & 1:
            R = jac_add(R, Q)
        Q = jac_double(Q)
        m >>= 1
    if R is None:
        return None
    X, Y, Z = R
    if Z % P == 0:
        return None
    zi = pow(Z, -1, P)
    return X * zi % P * zi % P


def sign_with_nonce(d, z, k):
    """ECDSA signing given private key d, hash z, and nonce k."""
    rx = point_mul_x(k)
    if rx is None:
        return None
    r = rx % N
    if r == 0:
        return None
    s = (pow(k, -1, N) * ((z + d * r) % N)) % N
    if s == 0:
        return None
    return (r, s)


def gen_pair(d, a, b, rng):
    while True:
        k1 = rng.randrange(1, N)
        k2 = (a * k1 + b) % N
        if k2 == 0:
            continue
        z1 = rng.randrange(1, N)
        z2 = rng.randrange(1, N)
        sig1 = sign_with_nonce(d, z1, k1)
        sig2 = sign_with_nonce(d, z2, k2)
        if sig1 is None or sig2 is None:
            continue
        r1, s1 = sig1
        r2, s2 = sig2
        den = (s1 * r2 - a * s2 * r1) % N
        if den == 0:
            continue
        return (r1, s1, z1, k1, r2, s2, z2, k2, den)


def build_differential_lattice(a_diff, c_diff):
    m = 2
    dim = m + 2
    M = [[0] * dim for _ in range(dim)]
    for i in range(m):
        M[i][i] = N * N
    for j in range(m):
        M[m][j] = N * a_diff[j]
    M[m][m] = LLL_B
    for j in range(m):
        M[m + 1][j] = N * c_diff[j]
    M[m + 1][m + 1] = N * LLL_B
    return M


def validate_drift_candidate(d_cand, sigs, bound):
    if not (0 <= d_cand < N):
        return False
    ks = []
    for r, s, z in sigs:
        k = ((z + d_cand * r) % N) * pow(s, -1, N) % N
        if k == 0:
            return False
        ks.append(k)
    for idx in range(len(ks) - 1):
        diff = (ks[idx + 1] - ks[idx]) % N
        if diff > N // 2:
            diff -= N
        if abs(diff) >= bound:
            return False
    for k, (r, s, z) in zip(ks, sigs):
        if (s * k - z - d_cand * r) % N != 0:
            return False
    return True


def extract_drift_candidate(red, sigs, bound):
    m = 2
    candidates = []
    for row in red:
        if abs(row[m + 1]) == N * LLL_B:
            sign = 1 if row[m + 1] > 0 else -1
            raw = row[m] * sign
            if raw % LLL_B != 0:
                continue
            cand = (raw // LLL_B) % N
            if validate_drift_candidate(cand, sigs, bound):
                candidates.append(cand)
    if len(set(candidates)) == 1:
        return candidates[0]
    if len(set(candidates)) > 1:
        return sorted(set(candidates))[0]
    return None


def main():
    t0 = time.perf_counter()
    violations = 0

    p_ok = (P == (1 << 256) - (1 << 32) - 977)
    n_formula_ok = (N == 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141)
    g_on = ((GY * GY - (pow(GX, 3, P) + 7)) % P == 0)
    if not (p_ok and n_formula_ok and g_on):
        violations += 1

    out = {
        "task": "T-9023",
        "seed": SEED,
        "curve": "secp256k1",
        "p_hex": hex(P),
        "n_hex": hex(N),
        "p_formula_ok": p_ok,
        "n_formula_ok": n_formula_ok,
        "g_on_curve_ok": g_on,
        "known_regimes": len(KNOWN_REGIMES),
        "known_trials_per_regime": KNOWN_TRIALS,
        "known_total_trials": len(KNOWN_REGIMES) * KNOWN_TRIALS,
        "known_total_recovered": 0,
        "known_all_300_ok": False,
        "lll_trials": LLL_TRIALS,
        "lll_bound_bits": LLL_BOUND_BITS,
        "lll_recovered": 0,
        "lll_rate": 0.0,
        "lll_min_required": LLL_MIN_RECOVERED,
        "lll_all_certified_ok": True,
        "lll_all_hnp_reductions_ok": True,
        "lll_ge_90pct_ok": False,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| regime | trials | recovered | rate | mean recovery ms | status |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---|", file=sys.stderr)
    known_total_recovered = 0
    known_ok_flags = []
    known_time_ms_total = 0.0

    for reg_idx, (name, a, b) in enumerate(KNOWN_REGIMES):
        rng = random.Random(SEED * 1000 + reg_idx * 100 + 17)
        recovered = 0
        sim_verified = 0
        time_ms = 0.0
        for trial in range(KNOWN_TRIALS):
            d = rng.randrange(1, N)
            r1, s1, z1, k1, r2, s2, z2, k2, den = gen_pair(d, a, b, rng)
            ts = time.perf_counter()
            num = (a * s2 * z1 - s1 * z2 + b * s1 * s2) % N
            d_rec = num * pow(den, -1, N) % N
            time_ms += (time.perf_counter() - ts) * 1000.0
            # Check true relation and recovered key against both signatures.
            eq1 = ((s1 * k1 - z1 - d_rec * r1) % N == 0)
            eq2 = ((s2 * k2 - z2 - d_rec * r2) % N == 0)
            if eq1 and eq2:
                sim_verified += 1
            else:
                violations += 1
            if d_rec == d:
                recovered += 1
            else:
                violations += 1
        rate = recovered / KNOWN_TRIALS
        reg_ok = (recovered == KNOWN_TRIALS and sim_verified == KNOWN_TRIALS)
        if not reg_ok:
            known_ok_flags.append(False)
        known_total_recovered += recovered
        known_time_ms_total += time_ms
        out.update({
            f"reg{reg_idx}_name": name,
            f"reg{reg_idx}_a": (hex(a) if a > (1 << 53) - 1 else a),
            f"reg{reg_idx}_b": (hex(b) if b > (1 << 53) - 1 else b),
            f"reg{reg_idx}_trials": KNOWN_TRIALS,
            f"reg{reg_idx}_recovered": recovered,
            f"reg{reg_idx}_rate": round(rate, 6),
            f"reg{reg_idx}_ok": reg_ok,
        })
        print(
            f"| {name} (a={a}, b={b}) | {KNOWN_TRIALS} | {recovered} | "
            f"{rate:.2f} | {time_ms / KNOWN_TRIALS:.6f} | {reg_ok} |",
            file=sys.stderr,
        )

    known_all_300_ok = (
        known_total_recovered == len(KNOWN_REGIMES) * KNOWN_TRIALS
        and len(known_ok_flags) == 0
    )
    # Part (b): unknown bounded drift with 3 signatures.
    rng_lll = random.Random(SEED * 100000 + 4000)
    lll_recovered = 0
    lll_certified = 0
    lll_hnp_ok = 0
    lll_stats = []
    lll_time_ms_total = 0.0
    for trial in range(LLL_TRIALS):
        while True:
            d = rng_lll.randrange(1, N)
            k1 = rng_lll.randrange(1, N)
            b1 = rng_lll.randrange(-(LLL_B - 1), LLL_B)
            b2 = rng_lll.randrange(-(LLL_B - 1), LLL_B)
            k2 = (k1 + b1) % N
            k3 = (k2 + b2) % N
            if k2 == 0 or k3 == 0:
                continue
            sigs_tmp = []
            good = True
            for k_i in (k1, k2, k3):
                z_i = rng_lll.randrange(1, N)
                sig_i = sign_with_nonce(d, z_i, k_i)
                if sig_i is None:
                    good = False
                    break
                r_i, s_i = sig_i
                sigs_tmp.append((r_i, s_i, z_i))
            if good:
                break
        sigs = sigs_tmp
        # Exact ECDSA signature equations under true d.
        sigs_ok = True
        for k_i, (r_i, s_i, z_i) in zip((k1, k2, k3), sigs):
            if (s_i * k_i - z_i - d * r_i) % N != 0:
                sigs_ok = False
        if not sigs_ok:
            violations += 1
        # Derive differential HNP equations k_{i+1} - k_i = A_i*d + C_i mod N.
        A_i = [(r_i * pow(s_i, -1, N)) % N for r_i, s_i, z_i in sigs]
        C_i = [(z_i * pow(s_i, -1, N)) % N for r_i, s_i, z_i in sigs]
        a_diff = [(A_i[1] - A_i[0]) % N, (A_i[2] - A_i[1]) % N]
        c_diff = [(C_i[1] - C_i[0]) % N, (C_i[2] - C_i[1]) % N]
        # Verify the true d gives exactly the small drift residues.
        hnp_ok = True
        for j in range(2):
            res = (a_diff[j] * d + c_diff[j]) % N
            if res > N // 2:
                res -= N
            if res != (b1 if j == 0 else b2):
                hnp_ok = False
        if hnp_ok:
            lll_hnp_ok += 1
        else:
            violations += 1

        ts = time.perf_counter()
        basis = build_differential_lattice(a_diff, c_diff)
        red = integer_lll(basis)
        cert_size, cert_lovasz = exact_lll_certify(red)
        d_cand = extract_drift_candidate(red, sigs, LLL_B)
        dt_ms = (time.perf_counter() - ts) * 1000.0
        lll_time_ms_total += dt_ms
        if cert_size and cert_lovasz:
            lll_certified += 1
        else:
            violations += 1
        rec = (d_cand == d)
        if rec:
            lll_recovered += 1
        if d_cand is not None and not validate_drift_candidate(d_cand, sigs, LLL_B):
            violations += 1
        lll_stats.append((trial, d == d_cand, d_cand is not None,
                          cert_size and cert_lovasz, hnp_ok))
        if trial < 5 or not rec:
            print(
                f"| LLL trial {trial} | recovered={rec} | "
                f"certified={cert_size and cert_lovasz} | "
                f"hnp_ok={hnp_ok} | time_ms={dt_ms:.4f} |",
                file=sys.stderr,
            )

    lll_rate = lll_recovered / LLL_TRIALS
    lll_all_certified_ok = (lll_certified == LLL_TRIALS)
    lll_all_hnp_ok = (lll_hnp_ok == LLL_TRIALS)
    lll_ge_90_ok = (lll_recovered >= LLL_MIN_RECOVERED)
    if not lll_all_certified_ok:
        violations += 1
    print(
        f"| unknown drift LLL (|b|<2^{LLL_BOUND_BITS}, 3 sigs) | "
        f"{LLL_TRIALS} | {lll_recovered} | {lll_rate:.2f} | "
        f"{lll_time_ms_total / LLL_TRIALS:.6f} | {lll_ge_90_ok} |",
        file=sys.stderr,
    )

    hypothesis_ok = known_all_300_ok and lll_ge_90_ok
    computation_ok = (
        violations == 0
        and p_ok and n_formula_ok and g_on
        and lll_all_certified_ok and lll_all_hnp_ok
        and len(lll_stats) == LLL_TRIALS
    )
    out.update({
        "known_total_recovered": known_total_recovered,
        "known_all_300_ok": known_all_300_ok,
        "lll_recovered": lll_recovered,
        "lll_rate": round(lll_rate, 6),
        "lll_all_certified_ok": lll_all_certified_ok,
        "lll_all_hnp_reductions_ok": lll_all_hnp_ok,
        "lll_ge_90pct_ok": lll_ge_90_ok,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
        "violations": violations,
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9023 verification in {elapsed:.3f}s; "
        f"known={known_total_recovered}/300, lll={lll_recovered}/{LLL_TRIALS}, "
        f"known_ms_per_recovery="
        f"{known_time_ms_total / (len(KNOWN_REGIMES) * KNOWN_TRIALS):.6f}, "
        f"lll_ms_per_recovery={lll_time_ms_total / LLL_TRIALS:.6f}, "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
