#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9233:
Smart's O(log p) p-adic Hensel-lift ECDLP attack on the 48-bit anomalous curve
  E / F_p : y^2 = x^3 + a*x + b
  p = 275003905013863, a = 275003905013599, b = 1694, P = (3, 95309361538556), |E(F_p)| = p.

Verifies:
  1. Exact primality of p (12-base deterministic MR), smoothness, P on E, and unreduced
     affine [p]P = O and [p - 1]P = -P over F_p (certifying |E(F_p)| = p by Hasse uniqueness).
  2. Complete projective Renes-Costello-Batina (RCB) elliptic arithmetic over Z / p^2 Z
     (zero divisions, zero exceptional cases) and exact Hensel lift (x, y) -> (x, y_tilde, 1)
     satisfying y_tilde^2 == x^3 + a*x + b (mod p^2).
  3. On 25 deterministic 48-bit scalars k_j in [1, p - 1] (SEED = 9233):
       - [p]P_tilde and [p]Q_tilde lie in the kernel of reduction E_1(Z/p^2 Z)
         (p | X, p nmid Y, p^2 | Z) with nonzero p-adic log psi_p(P) = (-X/p) * Y^{-1} mod p;
       - Exact recovery k_rec = psi_p(Q_j) * psi_p(P)^{-1} mod p == k_j on 25/25 instances;
       - Exact unreduced affine verification [k_rec]P == Q_j on 25/25 instances (in << 1s).
  4. Quadratic twist control E_tw : y^2 = x^3 + a*d^2*x + b*d^3 (order p + 2):
       - Certifies d nonsquare mod p, unreduced [p + 2]P_tw = O and [p]P_tw != O;
       - Confirms Smart's p-adic lift fails on 25/25 twist instances (0% recovery).
"""

import json
import random
import sys
import time


SEED = 9233
P = 275003905013863
A = 275003905013599
B = 1694
P_BASE = (3, 95309361538556)
N_TARGETS = 25


def is_prime_64(n: int) -> bool:
    """Deterministic Miller-Rabin for all 64-bit integers (first 12 prime bases)."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in bases:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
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


def sqrt_mod_p(val: int, p: int):
    """Tonelli-Shanks square root mod prime p."""
    val %= p
    if val == 0:
        return 0
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(val, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(val, q, p)
    r = pow(val, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# --- Exact affine F_p elliptic curve arithmetic (unreduced) ---

def ec_on_curve(Pt, a: int, b: int, p: int) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def ec_neg(Pt, p: int):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def ec_add_affine(P1, P2, a: int, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, Pt, a: int, p: int):
    """Exact unreduced double-and-add scalar multiplication over F_p (never reduces k)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(Pt, p), a, p)
    R = None
    Q = Pt
    n = k
    while n > 0:
        if n & 1:
            R = ec_add_affine(R, Q, a, p)
        Q = ec_add_affine(Q, Q, a, p)
        n >>= 1
    return R


# --- Complete projective Renes-Costello-Batina (RCB) arithmetic over Z / p^2 Z ---

def rcb_add(P1, P2, a: int, b: int, mod: int):
    """Complete projective addition on Y^2*Z = X^3 + a*X*Z^2 + b*Z^3 over any Z / mod Z."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    b3 = (3 * b) % mod

    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod

    Z3 = (a * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod

    t1 = (3 * t0 + a * t2) % mod
    t2 = (a * (t0 - a * t2) + b3 * t4) % mod
    Y3 = (Y3 + t1 * t2) % mod
    X3 = (t3 * X3 - t5 * t2) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_mul(k: int, Pt, a: int, b: int, mod: int):
    """Unreduced complete projective scalar multiplication over Z / mod Z."""
    R = (0, 1, 0)
    Q = Pt
    n = k
    while n > 0:
        if n & 1:
            R = rcb_add(R, Q, a, b, mod)
        Q = rcb_add(Q, Q, a, b, mod)
        n >>= 1
    return R


def hensel_lift_point(Pt, a: int, b: int, p: int):
    """Exact Hensel lift (x, y) on E(F_p) -> (x, y_tilde, 1) on E(Z / p^2 Z)."""
    p2 = p * p
    x, y = Pt
    diff = (x * x * x + a * x + b - y * y) % p2
    assert diff % p == 0
    t = ((diff // p) * pow((2 * y) % p, -1, p)) % p
    y_tilde = (y + t * p) % p2
    assert (y_tilde * y_tilde - (x * x * x + a * x + b)) % p2 == 0
    return (x % p2, y_tilde, 1)


def anomalous_padic_log(Pt, a: int, b: int, p: int):
    """
    Compute Smart's anomalous p-adic logarithm psi_p(Pt) in F_p from [p]Pt_tilde in E(Z / p^2 Z).
    Returns (in_E1, psi_val) where in_E1 is True iff [p]Pt_tilde lies in the kernel of reduction
    (p | X, p nmid Y, p^2 | Z).
    """
    p2 = p * p
    Pt_tilde = hensel_lift_point(Pt, a, b, p)
    X, Y, Z = rcb_mul(p, Pt_tilde, a, b, p2)
    in_E1 = (X % p == 0) and (Y % p != 0) and (Z == 0)
    if not in_E1:
        return False, None
    psi = (-(X // p) * pow(Y % p, -1, p)) % p
    return True, psi


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify anomalous curve E / F_p : y^2 = x^3 + A*x + B
    p_prime_ok = is_prime_64(P)
    disc_nonzero = (4 * pow(A, 3, P) + 27 * pow(B, 2, P)) % P != 0
    p_on_curve = ec_on_curve(P_BASE, A, B, P)
    anomalous_order_ok = (
        ec_mul_unreduced(P, P_BASE, A, P) is None
        and ec_mul_unreduced(P - 1, P_BASE, A, P) == ec_neg(P_BASE, P)
    )
    if not (p_prime_ok and disc_nonzero and p_on_curve and anomalous_order_ok):
        violations += 1

    # 2. Smart's p-adic lift on 25 deterministic 48-bit scalars k_j in [1, p - 1]
    t_solve_start = time.perf_counter()
    p_in_E1, psi_P = anomalous_padic_log(P_BASE, A, B, P)
    psi_P_nonzero = p_in_E1 and (psi_P != 0)
    if not psi_P_nonzero:
        violations += 1
    inv_psi_P = pow(psi_P, -1, P)

    rng = random.Random(SEED)
    scalars = []
    seen = set()
    while len(scalars) < N_TARGETS:
        k = rng.randrange(1, P)
        if k not in seen:
            seen.add(k)
            scalars.append(k)

    targets_Q = [ec_mul_unreduced(k, P_BASE, A, P) for k in scalars]

    t_attack_start = time.perf_counter()
    in_E1_ok = 0
    exact_k_ok = 0
    curve_eq_ok = 0
    for k_true, Q in zip(scalars, targets_Q):
        q_in_E1, psi_Q = anomalous_padic_log(Q, A, B, P)
        if q_in_E1:
            in_E1_ok += 1
        else:
            violations += 1
            continue
        k_rec = (psi_Q * inv_psi_P) % P
        if k_rec == k_true:
            exact_k_ok += 1
        else:
            violations += 1
        if ec_mul_unreduced(k_rec, P_BASE, A, P) == Q:
            curve_eq_ok += 1
        else:
            violations += 1
    t_attack_elapsed = time.perf_counter() - t_attack_start

    # 3. Quadratic twist control: E_tw : y^2 = x^3 + A*d^2*x + B*d^3 (order p + 2)
    d_nqr = 2
    while pow(d_nqr, (P - 1) // 2, P) != P - 1:
        d_nqr += 1
    A_tw = (A * d_nqr * d_nqr) % P
    B_tw = (B * pow(d_nqr, 3, P)) % P
    P_tw = None
    for x0 in range(1, 500):
        rhs = (pow(x0, 3, P) + A_tw * x0 + B_tw) % P
        y0 = sqrt_mod_p(rhs, P)
        if y0 is not None and y0 != 0:
            cand = (x0, y0)
            if ec_mul_unreduced(P + 2, cand, A_tw, P) is None and ec_mul_unreduced(P, cand, A_tw, P) is not None:
                P_tw = cand
                break
    twist_order_ok = (
        P_tw is not None
        and ec_on_curve(P_tw, A_tw, B_tw, P)
        and ec_mul_unreduced(P + 2, P_tw, A_tw, P) is None
        and ec_mul_unreduced(P, P_tw, A_tw, P) == ec_neg(ec_add_affine(P_tw, P_tw, A_tw, P), P)
    )
    if not twist_order_ok:
        violations += 1

    # Verify Smart's lift fails (0/25) on the quadratic twist (order p + 2)
    twist_p_in_E1, _ = anomalous_padic_log(P_tw, A_tw, B_tw, P)
    twist_recovered = 0
    twist_in_E1_count = 0
    for k_tw in scalars:
        Q_tw = ec_mul_unreduced(k_tw, P_tw, A_tw, P)
        q_tw_E1, psi_Q_tw = anomalous_padic_log(Q_tw, A_tw, B_tw, P)
        if q_tw_E1:
            twist_in_E1_count += 1
            if twist_p_in_E1 and psi_Q_tw is not None:
                twist_recovered += 1

    twist_zero_recovery_ok = (not twist_p_in_E1) and (twist_in_E1_count == 0) and (twist_recovered == 0)
    if not twist_zero_recovery_ok:
        violations += 1

    all_ok = (
        violations == 0
        and p_prime_ok
        and disc_nonzero
        and p_on_curve
        and anomalous_order_ok
        and psi_P_nonzero
        and in_E1_ok == N_TARGETS
        and exact_k_ok == N_TARGETS
        and curve_eq_ok == N_TARGETS
        and twist_order_ok
        and twist_zero_recovery_ok
    )
    assert all_ok

    out = {
        "task_id": "T-9233",
        "seed": SEED,
        "p": P,
        "p_bit_length": P.bit_length(),
        "a": A,
        "b": B,
        "Px": P_BASE[0],
        "Py": P_BASE[1],
        "p_prime_ok": p_prime_ok,
        "disc_nonzero_ok": disc_nonzero,
        "anomalous_order_p_unreduced_ok": anomalous_order_ok,
        "psi_P_mod_p": psi_P,
        "psi_P_nonzero_ok": psi_P_nonzero,
        "targets_checked": N_TARGETS,
        "anomalous_in_E1_ok": in_E1_ok,
        "anomalous_exact_k_recovered": exact_k_ok,
        "anomalous_curve_eq_verified": curve_eq_ok,
        "anomalous_recovery_rate_pct": round(100.0 * exact_k_ok / N_TARGETS, 2),
        "twist_d_nqr": d_nqr,
        "twist_order_p_plus_2_ok": twist_order_ok,
        "twist_P_in_E1": twist_p_in_E1,
        "twist_targets_in_E1": twist_in_E1_count,
        "twist_recovered": twist_recovered,
        "twist_recovery_rate_pct": round(100.0 * twist_recovered / N_TARGETS, 2),
        "verdict": "SUPPORTED",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9233.py] Anomalous p={P} (48b, [p]P=O={anomalous_order_ok}, psi_P={psi_P}): "
        f"Smart lift recovered={exact_k_ok}/{N_TARGETS} ([k]P=Q {curve_eq_ok}/{N_TARGETS}) "
        f"in {t_attack_elapsed:.4f}s (<1s); twist (order p+2) recovered={twist_recovered}/{N_TARGETS}; "
        f"violations={violations}, total_elapsed={elapsed:.4f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
