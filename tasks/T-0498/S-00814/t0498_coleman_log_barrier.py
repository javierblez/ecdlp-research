#!/usr/bin/env python3
"""
Exact verification for Task T-0498 (Direction D-08):
Unconditional Coleman / abelian p-adic logarithm kernel barrier on
non-anomalous E(Z/p^k) (r != p) to precision p^6 across 16 non-anomalous
prime-order curves (including I-001, I-003, 7 general curves, and 7 j=0
scale models), contrasted with 5 anomalous curves (r = p).

Pure Python stdlib only, deterministic, no external dependencies.
Prints a human-readable summary followed by a compact single-line JSON object
on the final stdout line.
"""

import json
import math
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def modinv(a: int, m: int) -> int:
    return pow(a % m, -1, m)


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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


def rcb_add(P, Q, a: int, b3: int, M: int):
    """Complete projective addition on Y^2*Z = X^3 + a*X*Z^2 + b*Z^3 mod M (RCB Alg 1)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = (X1 + Y1) % M
    t4 = (X2 + Y2) % M
    t3 = (t3 * t4) % M
    t4 = (t0 + t1) % M
    t3 = (t3 - t4) % M
    t4 = (X1 + Z1) % M
    t5 = (X2 + Z2) % M
    t4 = (t4 * t5) % M
    t5 = (t0 + t2) % M
    t4 = (t4 - t5) % M
    t5 = (Y1 + Z1) % M
    X3 = (Y2 + Z2) % M
    t5 = (t5 * X3) % M
    X3 = (t1 + t2) % M
    t5 = (t5 - X3) % M
    Z3 = (a * t4) % M
    X3 = (b3 * t2) % M
    Z3 = (X3 + Z3) % M
    X3 = (t1 - Z3) % M
    Z3 = (t1 + Z3) % M
    Y3 = (X3 * Z3) % M
    t1 = (t0 + t0) % M
    t1 = (t1 + t0) % M
    t2 = (a * t2) % M
    t4 = (b3 * t4) % M
    t1 = (t1 + t2) % M
    t2 = (t0 - t2) % M
    t2 = (a * t2) % M
    t4 = (t4 + t2) % M
    t0 = (t1 * t4) % M
    Y3 = (Y3 + t0) % M
    t0 = (t5 * t4) % M
    X3 = (t3 * X3) % M
    X3 = (X3 - t0) % M
    t0 = (t3 * t1) % M
    Z3 = (t5 * Z3) % M
    Z3 = (Z3 + t0) % M
    return (X3, Y3, Z3)


def rcb_mul(k: int, P, a: int, b: int, M: int):
    b3 = (3 * b) % M
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = rcb_add(R, Q, a, b3, M)
        Q = rcb_add(Q, Q, a, b3, M)
        k >>= 1
    return R


def hensel_lift(P_fp, a: int, b: int, p: int, k: int):
    x, y = P_fp
    cur_mod = p
    for _ in range(1, k):
        next_mod = cur_mod * p
        f = (y * y - (pow(x, 3, next_mod) + a * x + b)) % next_mod
        assert f % cur_mod == 0
        inv2y = modinv((2 * y) % p, p)
        dy = (-(f // cur_mod) * inv2y) % p
        y = (y + dy * cur_mod) % next_mod
        cur_mod = next_mod
    M = p ** k
    assert (y * y - (pow(x, 3, M) + a * x + b)) % M == 0
    return (x % M, y % M, 1)


def formal_log_p6(z: int, a: int, p: int) -> int:
    """Exact formal-group logarithm mod p^6 for y^2 = x^3 + a*x + b (p > 5, z in p*Z/p^6Z):
       log_{E_hat}(z) = z + (2*a/5)*z^5 (mod p^6) since z^6 = 0 (mod p^6)."""
    M = p ** 6
    inv5 = modinv(5, M)
    return (z + (2 * a * inv5) % M * pow(z, 5, M)) % M


def coleman_log_p6(R_lift, a: int, b: int, p: int, r: int) -> int:
    """Exact full abelian / Coleman p-adic logarithm mod p^6: log_E(R~) = r^{-1} * log_{E_hat}(z([r]R~)) mod p^6."""
    M = p ** 6
    rR = rcb_mul(r, R_lift, a, b, M)
    z = (-rR[0] * modinv(rR[1], M)) % M
    assert z % p == 0
    return (modinv(r, M) * formal_log_p6(z, a, p)) % M


def formal_point_from_z_general(z: int, a: int, b: int, M: int):
    """Solve w = z^3 + a*z*w^2 + b*w^3 mod M by fixed-point iteration; return (z : -1 : w)."""
    z3 = pow(z, 3, M)
    w = z3
    for _ in range(6):
        w = (z3 + a * z * w * w + b * pow(w, 3, M)) % M
    assert (w - (z3 + a * z * w * w + b * pow(w, 3, M))) % M == 0
    return (z % M, (-1) % M, w % M)


def cornacchia_3(p: int):
    r0 = tonelli_shanks((-3) % p, p)
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    B = math.isqrt(rem // 3)
    return b, B


def main():
    t0 = time.time()

    # 1. Build 16 non-anomalous prime-order curves:
    #    - Desk instances I-001 (24b) and I-003 (40b)
    #    - 7 general prime-order curves (a != 0)
    #    - 7 j = 0 pseudo-Mersenne scale models (a = 0, k = 10..18)
    curves = [
        ("I-001", 16417519, 10228913, 11336049, 16411033, (652033, 2706993)),
        ("I-003", 754188828643, 185973664824, 18222390091, 754189915343, (388651009367, 431926850782)),
    ]

    # 7 general prime-order curves (p in 67..250)
    for p in range(67, 250):
        if len(curves) >= 9:
            break
        if not is_prime(p):
            continue
        found = False
        for a in range(1, 15):
            for b in range(1, 15):
                if (4 * a**3 + 27 * b**2) % p == 0:
                    continue
                cnt = 1
                P0 = None
                for x in range(p):
                    rhs = (x**3 + a * x + b) % p
                    if rhs == 0:
                        cnt += 1
                    else:
                        y = tonelli_shanks(rhs, p)
                        if y is not None:
                            cnt += 2
                            if P0 is None:
                                P0 = (x, min(y, p - y))
                if is_prime(cnt) and cnt != p and P0 is not None:
                    curves.append((f"gen_p{p}", p, a, b, cnt, P0))
                    found = True
                    break
            if found:
                break

    # 7 j = 0 pseudo-Mersenne scale models (k = 10..18)
    for k in (10, 12, 13, 14, 15, 16, 18):
        base = 1 << k
        found = False
        for c in range(1, 500):
            p = base - c
            if p % 3 != 1 or not is_prime(p):
                continue
            A, B = cornacchia_3(p)
            traces = [A, -A, (A + 3 * B) // 2, -(A + 3 * B) // 2, (A - 3 * B) // 2, -(A - 3 * B) // 2]
            orders = [p + 1 - t for t in traces if is_prime(p + 1 - t) and (p + 1 - t) > 7 and (p + 1 - t) != p]
            if not orders:
                continue
            for b in range(1, 100):
                if pow(b, (p - 1) // 2, p) == 1 or pow(b, (p - 1) // 3, p) == 1:
                    continue
                P0 = None
                for x in range(1, 200):
                    y = tonelli_shanks((pow(x, 3, p) + b) % p, p)
                    if y is not None and y != 0:
                        P0 = (x, min(y, p - y))
                        break
                if P0 is None:
                    continue
                for r in orders:
                    if rcb_mul(r, (P0[0], P0[1], 1), 0, b, p)[2] % p == 0:
                        curves.append((f"j0_k{k}", p, 0, b, r, P0))
                        found = True
                        break
                if found:
                    break
            if found:
                break

    assert len(curves) == 16

    # 2. Verify tau_E(R) in ker(log_E) mod p^6 and fiber-shift invariance across all 16 curves
    kernel_checks = 0
    fiber_invariance_checks = 0
    for (name, p, a, b, r, P_fp) in curves:
        M = p ** 6
        b3 = (3 * b) % M
        # Compute unique r-torsion lift tau_E(P) = [(p^5)^{-1} mod r] * [p^5] P_lift
        # Note: for large p (I-003), compute p^5 mod (r * p^5)? No, [p^5] kills E_1 directly via 5 successive [p]-multiplications!
        P_lift = hensel_lift(P_fp, a, b, p, 6)
        cur = P_lift
        for _ in range(5):
            cur = rcb_mul(p, cur, a, b, M)
        inv_p5 = modinv(pow(p, 5, r), r)
        tau_P = rcb_mul(inv_p5, cur, a, b, M)

        # Verify tau_P reduces to P_fp mod p
        invZ = modinv(tau_P[2] % p, p)
        assert ((tau_P[0] * invZ) % p, (tau_P[1] * invZ) % p) == P_fp

        # Verify log_E(tau_E(P)) == 0 mod p^6 AND log_E(tau_E([n]P)) == 0 mod p^6
        assert coleman_log_p6(tau_P, a, b, p, r) == 0
        kernel_checks += 1
        for n in (3, 7):
            tau_nP = rcb_mul(n, tau_P, a, b, M)
            assert coleman_log_p6(tau_nP, a, b, p, r) == 0
            kernel_checks += 1

            # Verify fiber-shift invariance: adding E_err in E_1 gives log_E(tau_E(Q) + E_err) == log_E(E_err) mod p^6
            z_err = (n * p) % M
            E_err = formal_point_from_z_general(z_err, a, b, M)
            Q_shifted = rcb_add(tau_nP, E_err, a, b3, M)
            assert coleman_log_p6(Q_shifted, a, b, p, r) == formal_log_p6(z_err, a, p)
            fiber_invariance_checks += 1

    # 3. Contrast with 5 anomalous curves (r = p) where Smart's log_E recovers log_P(Q) in O(log p) ops
    anomalous_solves = 0
    anomalous_curves = 0
    for w in range(1, 200, 2):
        if anomalous_curves >= 5:
            break
        if (3 * w * w + 1) % 4 != 0:
            continue
        p = (3 * w * w + 1) // 4
        if p < 19 or p % 3 != 1 or not is_prime(p):
            continue
        # Find anomalous j=0 curve y^2 = x^3 + b with #E(F_p) = p
        for b in range(1, 100):
            if pow(b, (p - 1) // 2, p) == 1 or pow(b, (p - 1) // 3, p) == 1:
                continue
            P_fp = None
            for x in range(1, p):
                y = tonelli_shanks((pow(x, 3, p) + b) % p, p)
                if y is not None and y != 0 and rcb_mul(p, (x, y, 1), 0, b, p)[2] % p == 0:
                    P_fp = (x, y)
                    break
            if P_fp is not None:
                M2 = p * p
                a_lift = p  # Non-canonical lift
                P_lift = hensel_lift(P_fp, a_lift, b, p, 2)
                pP = rcb_mul(p, P_lift, a_lift, b, M2)
                zP = (-pP[0] * modinv(pP[1], M2)) % M2
                assert zP % p == 0 and zP != 0
                for n_true in (4, p - 5):
                    Q_proj = rcb_mul(n_true, (P_fp[0], P_fp[1], 1), 0, b, p)
                    invZ = modinv(Q_proj[2], p)
                    Q_fp = ((Q_proj[0] * invZ) % p, (Q_proj[1] * invZ) % p)
                    Q_lift = hensel_lift(Q_fp, a_lift, b, p, 2)
                    pQ = rcb_mul(p, Q_lift, a_lift, b, M2)
                    zQ = (-pQ[0] * modinv(pQ[1], M2)) % M2
                    n_rec = ((zQ // p) * modinv(zP // p, p)) % p
                    assert n_rec == n_true
                    anomalous_solves += 1
                anomalous_curves += 1
                break

    elapsed = round(time.time() - t0, 3)
    print(f"T-0498 Coleman / Abelian p-adic Logarithm Kernel Barrier ({elapsed}s)")
    print(f"  Non-anomalous curves verified mod p^6 (incl. I-001, I-003): {len(curves)}")
    print(f"  Exact log_E(tau_E(R)) == 0 mod p^6 checks: {kernel_checks} (0 errors)")
    print(f"  Exact fiber-shift invariance checks: {fiber_invariance_checks} (0 errors)")
    print(f"  Anomalous contrast (r = p): {anomalous_solves} exact Smart solves across {anomalous_curves} curves")

    out = {
        "ok": True,
        "non_anomalous_curves": len(curves),
        "kernel_zero_checks": kernel_checks,
        "fiber_invariance_checks": fiber_invariance_checks,
        "anomalous_curves": anomalous_curves,
        "anomalous_solves": anomalous_solves,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
