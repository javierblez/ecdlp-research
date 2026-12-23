#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7538 (Smart p-adic anomalous ECDLP solver).

Three explicit anomalous j = 0/CM D = -11 curves (64, 96, 128-bit) with
#E(F_p) = p, all parameters inline and verified via [p]G = O.  Implements:

  * Hensel lift of curve coefficients and points from F_p to Z/p^2;
  * Jacobian projective scalar multiplication over Z/p^2 for [p]P~ and [p]Q~
    in O(log p) steps without field inversions;
  * formal parameter extraction t = -x/y = -X*Z/Y in Z/p^2, mapped to
    (-X*Z/Y)/p mod p, and key recovery
        k = psi([p]Q~) / psi([p]P~) mod p;
  * 25 deterministic instances Q = [k]G per curve (75 total), verified by
    affine [k]G = Q;
  * lift-invariance across 5 distinct random curve/point lifts modulo p^2.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import random
import time

# (bit_length, p, A, B, Gx, Gy): anomalous CM D=-11 curves, 4p = 1 + 11 v^2
CURVES = [
    (
        64,
        12682136633353437319,
        27,
        5375192787594812709,
        1,
        88611886257987027,
    ),
    (
        96,
        54469361728608593860020416569,
        1,
        13714950232970468608237100060,
        2,
        4777693296245674325871954821,
    ),
    (
        128,
        233944127258145204639164568595515701719,
        27,
        127751653352886291867440089103200424964,
        1,
        13293092394133374545305042451440067490,
    ),
]
TRIALS = 25
LIFT_CHECKS = 5


def ec_add_aff(P, Q, p: int, A: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul_aff(k: int, P, p: int, A: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add_aff(R, Q, p, A)
        Q = ec_add_aff(Q, Q, p, A)
        k >>= 1
    return R


def jac_double(P, mod: int, At: int):
    X, Y, Z = P
    if Y == 0 or Z == 0:
        return 0, 1, 0
    Y2 = Y * Y % mod
    S = 4 * X * Y2 % mod
    Z2 = Z * Z % mod
    Z4 = Z2 * Z2 % mod
    M = (3 * X * X + At * Z4) % mod
    X3 = (M * M - 2 * S) % mod
    Y4 = Y2 * Y2 % mod
    Y3 = (M * (S - X3) - 8 * Y4) % mod
    Z3 = 2 * Y * Z % mod
    return X3, Y3, Z3


def jac_add(P, Q, mod: int, At: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1s = Z1 * Z1 % mod
    Z2s = Z2 * Z2 % mod
    U1 = X1 * Z2s % mod
    U2 = X2 * Z1s % mod
    S1 = Y1 * Z2s % mod * Z2 % mod
    S2 = Y2 * Z1s % mod * Z1 % mod
    H = (U2 - U1) % mod
    R = (S2 - S1) % mod
    if H == 0:
        if R == 0:
            return jac_double(P, mod, At)
        return 0, 1, 0
    H2 = H * H % mod
    H3 = H2 * H % mod
    U1H2 = U1 * H2 % mod
    X3 = (R * R - H3 - 2 * U1H2) % mod
    Y3 = (R * (U1H2 - X3) - S1 * H3) % mod
    Z3 = H * Z1 % mod * Z2 % mod
    return X3, Y3, Z3


def jac_mul(k: int, P, mod: int, At: int):
    R = (0, 1, 0)
    Q = P
    while k:
        if k & 1:
            R = jac_add(R, Q, mod, At)
        Q = jac_double(Q, mod, At)
        k >>= 1
    return R


def lift_point(p: int, A: int, B: int, x: int, y: int, mod: int,
               a1: int, b1: int, dx: int):
    At = (A + p * a1) % mod
    Bt = (B + p * b1) % mod
    xt = (x + p * dx) % mod
    rhs = (xt * xt % mod * xt + At * xt + Bt) % mod
    diff = (rhs - y * y) % mod
    assert diff % p == 0
    d1 = (diff // p) % p
    assert (2 * y) % p != 0
    yt = (y + p * (d1 * pow((2 * y) % p, -1, p) % p)) % mod
    assert (yt * yt - rhs) % mod == 0
    return At, Bt, xt, yt


def psi_lift(p: int, A: int, B: int, x: int, y: int,
             a1: int = 0, b1: int = 0, dx: int = 0) -> int:
    mod = p * p
    At, _Bt, xt, yt = lift_point(p, A, B, x, y, mod, a1, b1, dx)
    Rpt = jac_mul(p, (xt, yt, 1), mod, At)
    X, Y, Z = Rpt
    assert Y % p != 0
    t = (-(X * Z % mod) * pow(Y, -1, mod)) % mod
    assert t % p == 0
    return (t // p) % p


def main() -> None:
    t0 = time.time()
    curve_reports = []
    total_recovered = 0
    total_lift_checks = 0
    for ci, (bits, p, A, B, gx, gy) in enumerate(CURVES):
        assert p.bit_length() == bits and p % 2 == 1 and p > 3
        G = (gx, gy)
        assert (gy * gy - (gx ** 3 + A * gx + B)) % p == 0
        assert ec_mul_aff(p, G, p, A) is None  # anomalous #E(F_p) = p
        assert G != (0, 0)
        mod = p * p
        psiP = psi_lift(p, A, B, gx, gy)
        assert psiP != 0

        seed = hashlib.sha256(
            f"ECDLP-R332-T7538-{ci}-{bits}".encode()
        ).digest()
        rng = random.Random(int.from_bytes(seed, "big"))

        solved = 0
        for trial in range(TRIALS):
            h = hashlib.sha256(seed + trial.to_bytes(4, "big")).digest()
            k_true = int.from_bytes(h, "big") % (p - 1) + 1
            Q = ec_mul_aff(k_true, G, p, A)
            assert Q is not None and Q[1] % p != 0
            psiQ = psi_lift(p, A, B, Q[0], Q[1])
            k_rec = psiQ * pow(psiP, -1, p) % p
            assert k_rec == k_true
            assert ec_mul_aff(k_rec, G, p, A) == Q
            solved += 1
        assert solved == TRIALS
        total_recovered += solved

        # Lift-invariance: 5 distinct random joint curve/point lifts modulo p^2.
        k_test = int.from_bytes(
            hashlib.sha256(seed + b"lift-test").digest(), "big"
        ) % (p - 1) + 1
        Q_test = ec_mul_aff(k_test, G, p, A)
        assert Q_test is not None
        base_ratio = (
            psi_lift(p, A, B, Q_test[0], Q_test[1]) *
            pow(psiP, -1, p) % p
        )
        assert base_ratio == k_test
        used_lifts = set()
        joint_ok = 0
        while len(used_lifts) < LIFT_CHECKS:
            a1 = rng.randrange(p)
            b1 = rng.randrange(p)
            dxP = rng.randrange(p)
            dxQ = rng.randrange(p)
            sig = (a1, b1)
            if sig in used_lifts:
                continue
            used_lifts.add(sig)
            psiP_l = psi_lift(p, A, B, gx, gy, a1, b1, dxP)
            psiQ_l = psi_lift(p, A, B, Q_test[0], Q_test[1], a1, b1, dxQ)
            assert psiP_l != 0
            ratio_l = psiQ_l * pow(psiP_l, -1, p) % p
            assert ratio_l == k_test
            joint_ok += 1
        assert joint_ok == LIFT_CHECKS
        total_lift_checks += joint_ok

        # Fixed-curve point-lift invariance of each individual psi value.
        point_ok = 0
        for _ in range(LIFT_CHECKS):
            dxP = rng.randrange(p)
            dxQ = rng.randrange(p)
            assert psi_lift(p, A, B, gx, gy, 0, 0, dxP) == psiP
            psiQ0 = psi_lift(p, A, B, Q_test[0], Q_test[1])
            assert psi_lift(p, A, B, Q_test[0], Q_test[1], 0, 0, dxQ) == psiQ0
            point_ok += 1
        assert point_ok == LIFT_CHECKS

        curve_reports.append({
            "curve_index": ci,
            "p_bits": bits,
            "p_hex": hex(p),
            "A": A,
            "B_hex": hex(B),
            "G_hex": [hex(gx), hex(gy)],
            "anomalous_pG_eq_O_verified": True,
            "instances": TRIALS,
            "recovered": solved,
            "all_instances_verified_kG_eq_Q": True,
            "lift_invariance_checks": LIFT_CHECKS,
            "all_joint_lift_k_extractions_invariant": True,
            "point_lift_psi_invariance_checks": LIFT_CHECKS,
            "all_point_lift_psi_invariant": True,
        })

    assert total_recovered == 3 * TRIALS == 75
    assert total_lift_checks == 3 * LIFT_CHECKS == 15
    assert any(r["p_bits"] == 64 for r in curve_reports)
    assert any(r["p_bits"] == 128 for r in curve_reports)
    assert time.time() - t0 < 30.0

    result = {
        "ok": True,
        "curves_checked": len(curve_reports),
        "curve_reports": curve_reports,
        "total_instances": 3 * TRIALS,
        "total_recovered": total_recovered,
        "all_75_recovered_verified_kG_eq_Q": True,
        "includes_64_bit_and_128_bit_curves": True,
        "projective_coordinates": "Jacobian over Z/p^2",
        "total_lift_invariance_checks": total_lift_checks,
        "all_lift_invariance_checks_pass": True,
        "no_general_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
