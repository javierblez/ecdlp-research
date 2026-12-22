#!/usr/bin/env python3
"""
Pure-stdlib verification of ECDLP.R321.H3 and main (T-7296):
Contrasts Smart's O(log p) p-adic lift attack across 12 certified anomalous
curves (16 to 42 bits, CM D = -11, 4p = 1 + 11v^2) against genuine O(sqrt(r))
Baby-Step Giant-Step (BSGS) across 10 matched non-anomalous prime-order curves
(16 to 30 bits, j = 0 curves via Cornacchia).

Verifies:
  1. 12 certified anomalous curves (bit sizes 16, 17, 18, 19, 20, 22, 24, 26,
     28, 30, 36, 42): 120/120 exact Smart p-adic lift recoveries ([k]P == Q),
     with projective ops scaling linearly in log2(p) (~3.0 * log2(p)).
  2. 10 matched non-anomalous prime-order curves (bit sizes 16..30):
     - Confirms H2/H3 non-anomalous barrier: t != 1, p does not divide r,
       [p]P != O in E(F_p) (so [p]P_tilde does not enter E_1(Z/p^2Z)).
     - Genuine BSGS solves 50/50 instances (5 per curve) with 100% exact
       [k]P == Q recovery and empirical log-log slope vs r near 0.50
       (confirming Theta(sqrt(r)) scaling vs Smart's O(log p)).
"""
import json
import math
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n: int, p: int) -> int | None:
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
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


# Complete projective addition (Renes-Costello-Batina 2016 Alg. 1) over Z/modZ
def rcb_add(P: tuple[int, int, int], Q: tuple[int, int, int], a: int, b: int, mod: int) -> tuple[int, int, int]:
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % mod
    Z3 = (a * t4) % mod
    X3 = (b3 * t2) % mod
    Z3 = (X3 + Z3) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (t0 - t2) % mod
    t2 = (a * t2) % mod
    t4 = (t4 + t2) % mod
    t0 = (t1 * t4) % mod
    Y3 = (Y3 + t0) % mod
    t0 = (t5 * t4) % mod
    X3 = (t3 * X3 - t0) % mod
    t0 = (t3 * t1) % mod
    Z3 = (t5 * Z3 + t0) % mod
    return (X3, Y3, Z3)


def rcb_mul(k: int, P: tuple[int, int, int], a: int, b: int, mod: int) -> tuple[tuple[int, int, int], int]:
    R = (0, 1, 0)
    A = P
    ops = 0
    while k > 0:
        if k & 1:
            R = rcb_add(R, A, a, b, mod)
            ops += 1
        A = rcb_add(A, A, a, b, mod)
        ops += 1
        k >>= 1
    return R, ops


def to_affine(P: tuple[int, int, int], p: int) -> tuple[int, int] | None:
    X, Y, Z = P
    if Z % p == 0:
        return None
    iz = pow(Z % p, -1, p)
    return ((X * iz) % p, (Y * iz) % p)


# Fast affine arithmetic over F_p for BSGS on prime-order curves
def ec_add_aff(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_aff(k: int, P, a: int, p: int):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add_aff(R, A, a, p)
        A = ec_add_aff(A, A, a, p)
        k >>= 1
    return R


def find_point(a: int, b: int, p: int) -> tuple[int, int]:
    for x in range(1, p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError(f"No point found for p={p}")


def generate_anomalous_d11(bits: int) -> tuple[int, int, int, tuple[int, int]]:
    """Generate a certified anomalous curve (|E(F_p)| = p) of given bit length via CM D = -11."""
    D = 11
    j_int = -32**3
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    v = math.isqrt((4 * lo - 1) // D)
    if v % 2 == 0:
        v += 1
    while True:
        p = (D * v * v + 1) // 4
        assert p <= hi, f"No D=11 anomalous prime at {bits} bits"
        if p >= lo and (D * v * v + 1) % 4 == 0 and is_prime(p):
            if j_int % p != 0 and (1728 - j_int) % p != 0:
                j = j_int % p
                c = (j * pow(1728 - j, -1, p)) % p
                a0 = (3 * c) % p
                b0 = (2 * c) % p
                d = 2
                while legendre(d, p) != -1:
                    d += 1
                for a, b in [(a0, b0), ((a0 * d * d) % p, (b0 * d * d * d) % p)]:
                    P = find_point(a, b, p)
                    pP, _ = rcb_mul(p, (P[0], P[1], 1), a, b, p)
                    if pP[2] % p == 0:
                        return p, a, b, P
        v += 2


def hensel_lift_point(P: tuple[int, int], at: int, bt: int, p: int) -> tuple[int, int, int]:
    x0, y0 = P
    p2 = p * p
    rhs = (pow(x0, 3, p2) + at * x0 + bt) % p2
    diff = (rhs - y0 * y0) % p2
    assert diff % p == 0
    t = ((diff // p) * pow(2 * y0, -1, p)) % p
    yt = (y0 + t * p) % p2
    assert (yt * yt - rhs) % p2 == 0
    return (x0, yt, 1)


def formal_log_psi(R: tuple[int, int, int], p: int) -> int:
    X, Y, Z = R
    p2 = p * p
    assert X % p == 0 and Y % p != 0 and Z % p2 == 0
    return (-(X // p) * pow(Y % p, -1, p)) % p


def smart_solve(a: int, b: int, p: int, P: tuple[int, int], Q: tuple[int, int]) -> tuple[int, int]:
    """Smart p-adic lift returning (k_rec, projective_ops)."""
    p2 = p * p
    at = a
    bt = (b + p) % p2
    while True:
        Pt = hensel_lift_point(P, at, bt, p)
        pPt, ops_p = rcb_mul(p, Pt, at, bt, p2)
        psiP = formal_log_psi(pPt, p)
        if psiP != 0:
            break
        bt = (bt + p) % p2
    Qt = hensel_lift_point(Q, at, bt, p)
    pQt, ops_q = rcb_mul(p, Qt, at, bt, p2)
    psiQ = formal_log_psi(pQt, p)
    k_rec = (psiQ * pow(psiP, -1, p)) % p
    return k_rec, ops_p + ops_q


def cornacchia_4p(p: int) -> tuple[int, int]:
    r0 = tonelli_shanks(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    B = math.isqrt(rem // 3)
    assert b * b + 3 * B * B == 4 * p
    return b, B


def generate_non_anomalous_j0(bits: int) -> tuple[int, int, int, tuple[int, int]]:
    """Generate a certified non-anomalous prime-order j = 0 curve y^2 = x^3 + b (order r != p)."""
    p = (1 << (bits - 1)) + 1
    while True:
        if p % 3 == 1 and is_prime(p):
            A, B = cornacchia_4p(p)
            traces = [A, -A, (A + 3 * B) // 2, -(A + 3 * B) // 2, (A - 3 * B) // 2, -(A - 3 * B) // 2]
            prime_orders = sorted({p + 1 - t for t in traces if t != 1 and is_prime(p + 1 - t)})
            if prime_orders:
                for b in range(1, 50):
                    P = find_point(0, b, p)
                    for r in prime_orders:
                        if ec_mul_aff(r, P, 0, p) is None:
                            # Confirm non-anomalous: r != p and [p]P != O
                            assert r != p and (r % p != 0)
                            assert ec_mul_aff(p, P, 0, p) is not None
                            return p, b, r, P
        p += 2


def bsgs_solve(a: int, p: int, r: int, P: tuple[int, int], Q: tuple[int, int]) -> tuple[int, int]:
    """Standard Baby-Step Giant-Step returning (k_rec, group_ops)."""
    m = math.isqrt(r) + 1
    table: dict[tuple[int, int] | None, int] = {None: 0}
    cur = P
    ops = 0
    for j in range(1, m):
        table[cur] = j
        cur = ec_add_aff(cur, P, a, p)
        ops += 1
    # cur is now [m]P; step = -[m]P
    assert cur is not None
    neg_mP = (cur[0], (-cur[1]) % p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return i * m + table[gamma], ops
        gamma = ec_add_aff(gamma, neg_mP, a, p)
        ops += 1
    raise RuntimeError("BSGS failed to find discrete log")


def ols_slope(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main() -> None:
    rng = random.Random(32103)
    anomalous_bits = [16, 17, 18, 19, 20, 22, 24, 26, 28, 30, 36, 42]
    bsgs_bits = [16, 17, 18, 19, 20, 22, 24, 26, 28, 30]

    smart_total = 0
    smart_exact = 0
    smart_log_p = []
    smart_log_ops = []
    smart_ops_at_30 = 0.0
    smart_ops_at_42 = 0.0
    smart_max_ops_over_log2p = 0.0

    for bits in anomalous_bits:
        p, a, b, P = generate_anomalous_d11(bits)
        ops_list = []
        for _ in range(10):
            k_true = rng.randrange(1, p)
            Q_proj, _ = rcb_mul(k_true, (P[0], P[1], 1), a, b, p)
            Q = to_affine(Q_proj, p)
            assert Q is not None
            k_rec, ops = smart_solve(a, b, p, P, Q)
            smart_total += 1
            check_proj, _ = rcb_mul(k_rec, (P[0], P[1], 1), a, b, p)
            if k_rec == k_true and to_affine(check_proj, p) == Q:
                smart_exact += 1
            ops_list.append(ops)
        mean_ops = sum(ops_list) / len(ops_list)
        smart_log_p.append(math.log2(p))
        smart_log_ops.append(math.log2(mean_ops))
        ratio = mean_ops / math.log2(p)
        if ratio > smart_max_ops_over_log2p:
            smart_max_ops_over_log2p = ratio
        if bits == 30:
            smart_ops_at_30 = mean_ops
        if bits == 42:
            smart_ops_at_42 = mean_ops

    bsgs_total = 0
    bsgs_exact = 0
    bsgs_barrier_confirmed = 0
    bsgs_log_r = []
    bsgs_log_ops = []
    bsgs_ops_at_30 = 0.0

    for bits in bsgs_bits:
        p, b, r, P = generate_non_anomalous_j0(bits)
        t = p + 1 - r
        assert t != 1 and (r % p != 0) and t * t <= 4 * p
        bsgs_barrier_confirmed += 1
        ops_list = []
        n_trials = 5
        for _ in range(n_trials):
            k_true = rng.randrange(1, r)
            Q = ec_mul_aff(k_true, P, 0, p)
            assert Q is not None
            k_rec, ops = bsgs_solve(0, p, r, P, Q)
            bsgs_total += 1
            if k_rec == k_true and ec_mul_aff(k_rec, P, 0, p) == Q:
                bsgs_exact += 1
            ops_list.append(ops)
        mean_ops = sum(ops_list) / len(ops_list)
        bsgs_log_r.append(math.log2(r))
        bsgs_log_ops.append(math.log2(mean_ops))
        if bits == 30:
            bsgs_ops_at_30 = mean_ops

    smart_slope = ols_slope(smart_log_p, smart_log_ops)
    bsgs_slope = ols_slope(bsgs_log_r, bsgs_log_ops)
    speedup_30bit = bsgs_ops_at_30 / smart_ops_at_30

    ok = (
        smart_total == 120
        and smart_exact == 120
        and bsgs_total == 50
        and bsgs_exact == 50
        and bsgs_barrier_confirmed == 10
        and smart_max_ops_over_log2p < 4.5
        and smart_slope < 0.12
        and 0.45 <= bsgs_slope <= 0.55
        and speedup_30bit > 300.0
    )

    out = {
        "ok": ok,
        "anomalous_curves": len(anomalous_bits),
        "anomalous_bits_min": anomalous_bits[0],
        "anomalous_bits_max": anomalous_bits[-1],
        "smart_instances_total": smart_total,
        "smart_instances_exact": smart_exact,
        "smart_ops_at_30bit": round(smart_ops_at_30, 1),
        "smart_ops_at_42bit": round(smart_ops_at_42, 1),
        "smart_log_log_slope_lt_0_12": smart_slope < 0.12,
        "non_anomalous_curves": len(bsgs_bits),
        "non_anomalous_barrier_confirmed": bsgs_barrier_confirmed,
        "bsgs_instances_total": bsgs_total,
        "bsgs_instances_exact": bsgs_exact,
        "bsgs_ops_at_30bit": round(bsgs_ops_at_30, 1),
        "bsgs_log_log_slope_in_0_45_0_55": 0.45 <= bsgs_slope <= 0.55,
        "speedup_30bit_gt_300x": speedup_30bit > 300.0,
        "no_general_sub_sqrt_claim": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
