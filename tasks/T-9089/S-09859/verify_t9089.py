#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9089:
Scott (2021) fast G_2 subgroup check psi(Q) = [u]Q on BLS12-381,
testing 50 seeded G_2 points (via cofactor clearing) and 50 seeded
non-G_2 points in E'(F_{p^2}) \\ G_2 under both psi(Q)=[u]Q and
[r]Q = O, and benchmarking wall-clock speedup.

Curve: BLS12-381 G_2 sextic M-twist E'(F_{p^2}): y^2 = x^3 + 4(1+i),
F_{p^2}=F_p[i]/(i^2+1), u=-0xd201000000010000, r=u^4-u^2+1,
p=((u-1)^2/3)*r+u, untwist-Frobenius-twist
psi(x,y)=(xi^{-(p-1)/3} x^p, xi^{-(p-1)/2} y^p), xi=1+i,
satisfying psi(Q)=[u]Q on G_2.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line;
wall-clock timings are printed on stderr only.
Finite implementation benchmark only; no ECDLP/security claim.
"""
import json
import math
import random
import statistics
import sys
import time

SEED = 9089
N_G2 = 50
N_NON_G2 = 50
TIMING_ROUNDS = 5

U = -0xd201000000010000
U_ABS = -U
R = U ** 4 - U ** 2 + 1
P = (((U - 1) ** 2) // 3) * R + U
T_TRACE = U + 1

EXPECTED_P = (
    0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
)
EXPECTED_R = (
    0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
)

FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)
XI = (1, 1)
B_TWIST = (4, 4)


def is_probable_prime(n):
    if n < 2:
        return False
    small = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def derive_g2_cofactor():
    y2 = (4 * P - T_TRACE * T_TRACE) // 3
    y = math.isqrt(y2)
    if T_TRACE * T_TRACE + 3 * y * y != 4 * P:
        raise RuntimeError("4p representation failed")
    t2 = T_TRACE * T_TRACE - 2 * P
    y2_frob = T_TRACE * y
    candidates = (
        (t2 + 3 * y2_frob) // 2,
        -(t2 + 3 * y2_frob) // 2,
        (t2 - 3 * y2_frob) // 2,
        -(t2 - 3 * y2_frob) // 2,
    )
    for tr in candidates:
        order = P * P + 1 - tr
        if order % R == 0:
            return order // R, order
    raise RuntimeError("failed to derive G2 cofactor")


def fp2_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def fp2_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def fp2_neg(x):
    return ((-x[0]) % P, (-x[1]) % P)


def fp2_conj(x):
    return (x[0], (-x[1]) % P)


def fp2_mul(x, y):
    a0, a1 = x
    b0, b1 = y
    v0 = a0 * b0
    v1 = a1 * b1
    return ((v0 - v1) % P, ((a0 + a1) * (b0 + b1) - v0 - v1) % P)


def fp2_sqr(x):
    a0, a1 = x
    return (((a0 + a1) * (a0 - a1)) % P, (2 * a0 * a1) % P)


def fp2_inv(x):
    a0, a1 = x
    den = (a0 * a0 + a1 * a1) % P
    inv_d = pow(den, -1, P)
    return ((a0 * inv_d) % P, (-a1 * inv_d) % P)


def fp2_pow(x, e):
    res = FP2_ONE
    base = x
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_sqr(base)
        e >>= 1
    return res


def fp2_sqrt(alpha):
    a, b = alpha
    if a == 0 and b == 0:
        return FP2_ZERO
    if b == 0:
        if pow(a, (P - 1) // 2, P) == 1:
            return (pow(a, (P + 1) // 4, P), 0)
        return (0, pow((-a) % P, (P + 1) // 4, P))
    norm = (a * a + b * b) % P
    if pow(norm, (P - 1) // 2, P) != 1:
        return None
    delta = pow(norm, (P + 1) // 4, P)
    inv2 = (P + 1) // 2
    x0_sq = ((a + delta) * inv2) % P
    if pow(x0_sq, (P - 1) // 2, P) != 1:
        x0_sq = ((a - delta) * inv2) % P
    x0 = pow(x0_sq, (P + 1) // 4, P)
    if x0 == 0:
        return None
    y0 = (b * pow((2 * x0) % P, -1, P)) % P
    root = (x0, y0)
    return root if fp2_sqr(root) == alpha else None


XI_INV = fp2_inv(XI)
PSI_X_COEFF = fp2_pow(XI_INV, (P - 1) // 3)
PSI_Y_COEFF = fp2_pow(XI_INV, (P - 1) // 2)


def e2_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return fp2_sqr(y) == fp2_add(fp2_mul(fp2_sqr(x), x), B_TWIST)


def e2_neg_aff(pt):
    if pt is None:
        return None
    return (pt[0], fp2_neg(pt[1]))


def e2_psi_aff(pt):
    """Untwist-Frobenius-twist psi on affine E'(F_{p^2})."""
    if pt is None:
        return None
    x, y = pt
    return (fp2_mul(PSI_X_COEFF, fp2_conj(x)),
            fp2_mul(PSI_Y_COEFF, fp2_conj(y)))


class E2JacEngine:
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
        if Z == FP2_ZERO or Y == FP2_ZERO:
            return None
        self.dbls += 1
        A = fp2_sqr(X)
        B = fp2_sqr(Y)
        C = fp2_sqr(B)
        xb = ((X[0] + B[0]) % P, (X[1] + B[1]) % P)
        xb2 = fp2_sqr(xb)
        D = (((xb2[0] - A[0] - C[0]) << 1) % P,
             ((xb2[1] - A[1] - C[1]) << 1) % P)
        E = ((3 * A[0]) % P, (3 * A[1]) % P)
        F = fp2_sqr(E)
        X3 = ((F[0] - (D[0] << 1)) % P, (F[1] - (D[1] << 1)) % P)
        dm = ((D[0] - X3[0]) % P, (D[1] - X3[1]) % P)
        edm = fp2_mul(E, dm)
        Y3 = ((edm[0] - (C[0] << 3)) % P,
              (edm[1] - (C[1] << 3)) % P)
        yz = fp2_mul(Y, Z)
        Z3 = ((yz[0] << 1) % P, (yz[1] << 1) % P)
        if Z3 == FP2_ZERO:
            return None
        return (X3, Y3, Z3)

    def madd(self, J, Q_aff):
        if J is None:
            return None if Q_aff is None else (Q_aff[0], Q_aff[1], FP2_ONE)
        if Q_aff is None:
            return J
        X1, Y1, Z1 = J
        x2, y2 = Q_aff
        Z1Z1 = fp2_sqr(Z1)
        U2 = fp2_mul(x2, Z1Z1)
        S2 = fp2_mul(y2, fp2_mul(Z1, Z1Z1))
        H = ((U2[0] - X1[0]) % P, (U2[1] - X1[1]) % P)
        if H == FP2_ZERO:
            if S2 == Y1:
                return self.dbl(J)
            return None
        self.adds += 1
        HH = fp2_sqr(H)
        I = ((HH[0] << 2) % P, (HH[1] << 2) % P)
        Jval = fp2_mul(H, I)
        r = (((S2[0] - Y1[0]) << 1) % P, ((S2[1] - Y1[1]) << 1) % P)
        V = fp2_mul(X1, I)
        r2 = fp2_sqr(r)
        X3 = ((r2[0] - Jval[0] - (V[0] << 1)) % P,
              (r2[1] - Jval[1] - (V[1] << 1)) % P)
        vm = ((V[0] - X3[0]) % P, (V[1] - X3[1]) % P)
        rvm = fp2_mul(r, vm)
        y1j = fp2_mul(Y1, Jval)
        Y3 = ((rvm[0] - (y1j[0] << 1)) % P,
              (rvm[1] - (y1j[1] << 1)) % P)
        zh = ((Z1[0] + H[0]) % P, (Z1[1] + H[1]) % P)
        zh2 = fp2_sqr(zh)
        Z3 = ((zh2[0] - Z1Z1[0] - HH[0]) % P,
              (zh2[1] - Z1Z1[1] - HH[1]) % P)
        if Z3 == FP2_ZERO:
            return None
        return (X3, Y3, Z3)

    def to_aff(self, J):
        if J is None:
            return None
        X, Y, Z = J
        if Z == FP2_ZERO:
            return None
        zi = fp2_inv(Z)
        z2 = fp2_sqr(zi)
        z3 = fp2_mul(z2, zi)
        return (fp2_mul(X, z2), fp2_mul(Y, z3))


def e2_mul_binary(eng, k, Q_aff):
    """Strictly unreduced MSB-first binary scalar mul on E'(F_{p^2})."""
    if k == 0 or Q_aff is None:
        return None
    if k < 0:
        k = -k
        Q_aff = e2_neg_aff(Q_aff)
    res = None
    for i in range(k.bit_length() - 1, -1, -1):
        if res is not None:
            res = eng.dbl(res)
        if (k >> i) & 1:
            res = eng.madd(res, Q_aff)
    return res


def jac_eq(J1, J2):
    if J1 is None and J2 is None:
        return True
    if J1 is None or J2 is None:
        return False
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == FP2_ZERO and Z2 == FP2_ZERO:
        return True
    if Z1 == FP2_ZERO or Z2 == FP2_ZERO:
        return False
    z1z1 = fp2_sqr(Z1)
    z2z2 = fp2_sqr(Z2)
    lhs_x = fp2_mul(X1, z2z2)
    rhs_x = fp2_mul(X2, z1z1)
    if lhs_x != rhs_x:
        return False
    lhs_y = fp2_mul(Y1, fp2_mul(Z2, z2z2))
    rhs_y = fp2_mul(Y2, fp2_mul(Z1, z1z1))
    return lhs_y == rhs_y


def is_inf(J):
    return J is None or J[2] == FP2_ZERO


def scott_check(eng, Q_aff, count_ops=False):
    eng.reset()
    psi_aff = e2_psi_aff(Q_aff)
    psi_J = None if psi_aff is None else (psi_aff[0], psi_aff[1], FP2_ONE)
    uQ = e2_mul_binary(eng, U, Q_aff)
    if count_ops:
        return jac_eq(psi_J, uQ), eng.dbls, eng.adds
    return jac_eq(psi_J, uQ)


def full_r_check(eng, Q_aff, count_ops=False):
    eng.reset()
    rQ = e2_mul_binary(eng, R, Q_aff)
    if count_ops:
        return is_inf(rQ), eng.dbls, eng.adds
    return is_inf(rQ)


def main():
    t0 = time.perf_counter()
    violations = 0
    eng = E2JacEngine()

    p_ok = (P == EXPECTED_P and is_probable_prime(P) and P % 4 == 3)
    r_ok = (R == EXPECTED_R and is_probable_prime(R) and R.bit_length() == 255)
    p_eq_u_mod_r = ((P - U) % R == 0)
    h2, e2_order = derive_g2_cofactor()
    h2_ok = (e2_order == R * h2 and math.gcd(h2, R) == 1)
    if not (p_ok and r_ok and p_eq_u_mod_r and h2_ok):
        violations += 1

    # Seeded point generation: 50 G2 points via cofactor clearing, 50 non-G2.
    rng = random.Random(SEED)

    def sample_raw_point():
        while True:
            x = (rng.randrange(P), rng.randrange(P))
            rhs = fp2_add(fp2_mul(fp2_sqr(x), x), B_TWIST)
            y = fp2_sqrt(rhs)
            if y is None:
                continue
            if rng.randrange(2) == 1:
                y = fp2_neg(y)
            if y == FP2_ZERO:
                continue
            P0 = (x, y)
            if not e2_on_curve(P0):
                continue
            return P0

    g2_points = []
    seen_g2 = set()
    tries = 0
    while len(g2_points) < N_G2 and tries < 2000:
        tries += 1
        P0 = sample_raw_point()
        Q = eng.to_aff(e2_mul_binary(eng, h2, P0))
        if Q is None or Q in seen_g2:
            continue
        if not e2_on_curve(Q):
            violations += 1
            continue
        if not is_inf(e2_mul_binary(eng, R, Q)):
            violations += 1
            continue
        seen_g2.add(Q)
        g2_points.append(Q)
    if len(g2_points) != N_G2:
        violations += 1

    non_g2_points = []
    tries = 0
    while len(non_g2_points) < N_NON_G2 and tries < 5000:
        tries += 1
        Q = sample_raw_point()
        if not e2_on_curve(Q):
            violations += 1
            continue
        if is_inf(e2_mul_binary(eng, R, Q)):
            continue  # in r-torsion, i.e. G2
        non_g2_points.append(Q)
    if len(non_g2_points) != N_NON_G2:
        violations += 1

    # Correctness of both tests on all 100 points.
    g2_scott_ok = 0
    g2_full_ok = 0
    non_scott_reject = 0
    non_full_reject = 0
    scott_dbls = []
    scott_adds = []
    full_dbls = []
    full_adds = []
    for Q in g2_points:
        s_ok, sd, sa = scott_check(eng, Q, True)
        f_ok, fd, fa = full_r_check(eng, Q, True)
        if s_ok:
            g2_scott_ok += 1
        else:
            violations += 1
        if f_ok:
            g2_full_ok += 1
        else:
            violations += 1
        scott_dbls.append(sd)
        scott_adds.append(sa)
        full_dbls.append(fd)
        full_adds.append(fa)
    for Q in non_g2_points:
        s_ok, sd, sa = scott_check(eng, Q, True)
        f_ok, fd, fa = full_r_check(eng, Q, True)
        if not s_ok:
            non_scott_reject += 1
        else:
            violations += 1
        if not f_ok:
            non_full_reject += 1
        else:
            violations += 1
        scott_dbls.append(sd)
        scott_adds.append(sa)
        full_dbls.append(fd)
        full_adds.append(fa)

    # Verify a known generator passes both; unreduced [r]G=O.
    gen = None
    for a in range(1, 50):
        x = (a, 1)
        y = fp2_sqrt(fp2_add(fp2_mul(fp2_sqr(x), x), B_TWIST))
        if y is None:
            continue
        Cand = eng.to_aff(e2_mul_binary(eng, h2, (x, y)))
        if Cand is not None:
            gen = Cand
            break
    gen_ok = (gen is not None and e2_on_curve(gen)
              and is_inf(e2_mul_binary(eng, R, gen))
              and scott_check(eng, gen))
    if not gen_ok:
        violations += 1

    all_points = g2_points + non_g2_points
    # Determine correctness thresholds.
    scott_tp = g2_scott_ok
    scott_fn = N_G2 - g2_scott_ok
    scott_tn = non_scott_reject
    scott_fp = N_NON_G2 - non_scott_reject
    full_tp = g2_full_ok
    full_fn = N_G2 - g2_full_ok
    full_tn = non_full_reject
    full_fp = N_NON_G2 - non_full_reject
    zero_fn_fp = (scott_fn == 0 and scott_fp == 0
                  and full_fn == 0 and full_fp == 0)

    # Benchmark wall-clock, timing on stderr only, interleaved rounds.
    scott_times = []
    full_times = []
    # warmup
    scott_check(eng, all_points[0])
    full_r_check(eng, all_points[0])
    for rnd in range(TIMING_ROUNDS):
        if rnd % 2 == 0:
            t0s = time.perf_counter()
            acc1 = 0
            for Q in all_points:
                acc1 ^= 1 if scott_check(eng, Q) else 0
            t1s = time.perf_counter()
            acc2 = 0
            for Q in all_points:
                acc2 ^= 1 if full_r_check(eng, Q) else 0
            t2s = time.perf_counter()
            scott_times.append(t1s - t0s)
            full_times.append(t2s - t1s)
        else:
            t0s = time.perf_counter()
            acc2 = 0
            for Q in all_points:
                acc2 ^= 1 if full_r_check(eng, Q) else 0
            t1s = time.perf_counter()
            acc1 = 0
            for Q in all_points:
                acc1 ^= 1 if scott_check(eng, Q) else 0
            t2s = time.perf_counter()
            full_times.append(t1s - t0s)
            scott_times.append(t2s - t1s)
        if acc1 == -1 or acc2 == -1:
            violations += 1

    med_scott = statistics.median(scott_times)
    med_full = statistics.median(full_times)
    speedup = med_full / med_scott if med_scott > 0 else 0.0
    speedup_ok = (speedup >= 3.0)

    scott_mean_dbl = sum(scott_dbls) / len(scott_dbls)
    scott_mean_add = sum(scott_adds) / len(scott_adds)
    full_mean_dbl = sum(full_dbls) / len(full_dbls)
    full_mean_add = sum(full_adds) / len(full_adds)

    all_ok = (violations == 0 and p_ok and r_ok and p_eq_u_mod_r
              and h2_ok and gen_ok and zero_fn_fp and speedup_ok
              and g2_scott_ok == N_G2 and g2_full_ok == N_G2
              and non_scott_reject == N_NON_G2
              and non_full_reject == N_NON_G2)

    print(
        "| method | inputs | true pos | false neg | true neg | false pos | "
        "mean dbl | mean add | median ms (local) | speedup |",
        file=sys.stderr)
    print(
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        file=sys.stderr)
    print(
        f"| Scott psi(Q)=[u]Q | {N_G2+N_NON_G2} | {scott_tp} | "
        f"{scott_fn} | {scott_tn} | {scott_fp} | {scott_mean_dbl:.2f} | "
        f"{scott_mean_add:.2f} | {med_scott*1000:.2f} | {speedup:.4f}x |",
        file=sys.stderr)
    print(
        f"| full [r]Q=O | {N_G2+N_NON_G2} | {full_tp} | {full_fn} | "
        f"{full_tn} | {full_fp} | {full_mean_dbl:.2f} | "
        f"{full_mean_add:.2f} | {med_full*1000:.2f} | 1.0000x |",
        file=sys.stderr)

    out = {
        "task": "T-9089",
        "seed": SEED,
        "curve": "BLS12-381 G2 M-twist",
        "p_ok": p_ok,
        "r_ok": r_ok,
        "p_eq_u_mod_r_ok": p_eq_u_mod_r,
        "h2_ok": h2_ok,
        "generator_ok": gen_ok,
        "g2_points": len(g2_points),
        "non_g2_points": len(non_g2_points),
        "scott_true_positive": scott_tp,
        "scott_false_negative": scott_fn,
        "scott_true_negative": scott_tn,
        "scott_false_positive": scott_fp,
        "full_true_positive": full_tp,
        "full_false_negative": full_fn,
        "full_true_negative": full_tn,
        "full_false_positive": full_fp,
        "zero_false_positive_and_negative_ok": zero_fn_fp,
        "scott_mean_doublings": round(scott_mean_dbl, 4),
        "scott_mean_additions": round(scott_mean_add, 4),
        "full_mean_doublings": round(full_mean_dbl, 4),
        "full_mean_additions": round(full_mean_add, 4),
        "speedup_ge_3p0_ok": speedup_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": violations == 0 and zero_fn_fp,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9089 in {elapsed:.3f}s; G2_TP={scott_tp}/{N_G2}, "
        f"G2_FN={scott_fn}, nonG2_TN={scott_tn}/{N_NON_G2}, "
        f"nonG2_FP={scott_fp}, speedup={speedup:.4f}x "
        f"(>=3.0={speedup_ok}), verdict={out['hypothesis_verdict']}, "
        f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
