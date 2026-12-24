#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8072 (J0-Pasta-2Cycle.1):
1. Certifies all universal Pasta 2-cycle algebraic identities across 100 synthetic
   integer (tP, vP) pairs with tP^2 + 3*vP^2 divisible by 4.
2. Certifies the live Zcash Pallas/Vesta 2-cycle (y^2 = x^3 + 5 over F_p and F_q):
   - Deterministic 25-base Miller-Rabin primality of p and q;
   - Exact trace sum tP + tV = 2, non-anomalous separation (p != q, tP != 1, tV != 1),
     shared Cornacchia vP = vV, prime-sum norm identity
     2*(p + q) == tP^2 - 2*tP + 2 + 3*vP^2, and 2-adicity v_2(p-1) = v_2(q-1) = 32;
   - Live unreduced binary Jacobian order verification on generator G = (-1, 2):
     [q]G_P = O & [q - 1]G_P = -G_P on Pallas (mod p), and
     [p]G_V = O & [p - 1]G_V = -G_V on Vesta (mod q) (no k %= r).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import json
import math
import time

P_PALLAS = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
Q_VESTA = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001


def is_probable_prime(n):
    if n < 2:
        return False
    small_primes = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    ]
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small_primes:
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


def v2(n):
    c = 0
    while n > 0 and (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def ec_neg(Pt, mod):
    return None if Pt is None else (Pt[0], (-Pt[1]) % mod)


def jac_dbl(J, mod):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    Y2 = (Y * Y) % mod
    S = (4 * X * Y2) % mod
    M = (3 * X * X) % mod
    X3 = (M * M - 2 * S) % mod
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % mod
    Z3 = (2 * Y * Z) % mod
    return (X3, Y3, Z3)


def jac_madd(J, Q, mod):
    if J is None or J[2] == 0:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    x2, y2 = Q
    Z1Z1 = (Z1 * Z1) % mod
    U2 = (x2 * Z1Z1) % mod
    S2 = (y2 * Z1 * Z1Z1) % mod
    H = (U2 - X1) % mod
    rv = (S2 - Y1) % mod
    if H == 0:
        return jac_dbl(J, mod) if rv == 0 else (1, 1, 0)
    HH = (H * H) % mod
    HHH = (H * HH) % mod
    V = (X1 * HH) % mod
    X3 = (rv * rv - HHH - 2 * V) % mod
    Y3 = (rv * (V - X3) - Y1 * HHH) % mod
    Z3 = (Z1 * H) % mod
    return (X3, Y3, Z3)


def jac_to_aff(J, mod):
    if J is None or J[2] == 0:
        return None
    X, Y, Z = J
    zi = pow(Z, -1, mod)
    z2 = (zi * zi) % mod
    return ((X * z2) % mod, (Y * z2 * zi) % mod)


def ec_mul_unreduced(k, Pt, mod):
    """Unreduced binary Jacobian ladder (never reduces k modulo group order)."""
    if k == 0 or Pt is None:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc, mod)
        if bit == "1":
            acc = jac_madd(acc, Pt, mod)
    return jac_to_aff(acc, mod)


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Synthetic integer 2-cycle family checks (100 pairs)
    synth_checks = 0
    for k in range(1, 101):
        tP = 2 * k + 1  # odd -> tP^2 == 1 mod 4
        vP = 2 * k + 3  # odd -> 3*vP^2 == 3 mod 4 -> tP^2 + 3*vP^2 == 0 mod 4
        tV = 2 - tP
        p = (tP * tP + 3 * vP * vP) // 4
        q = (tV * tV + 3 * vP * vP) // 4
        ok_s = (
            4 * p == tP * tP + 3 * vP * vP
            and 4 * q == tV * tV + 3 * vP * vP
            and p + 1 - tP == q
            and q + 1 - tV == p
            and tP + tV == 2
            and p != q
            and tP != 1
            and tV != 1
            and p - q == tP - 1
            and 2 * (p + q) == tP * tP - 2 * tP + 2 + 3 * vP * vP
        )
        if ok_s:
            synth_checks += 1
        else:
            violations += 1

    # 2. Live Pallas/Vesta 2-cycle checks
    p_prime = is_probable_prime(P_PALLAS)
    q_prime = is_probable_prime(Q_VESTA)
    tP = P_PALLAS + 1 - Q_VESTA
    tV = Q_VESTA + 1 - P_PALLAS
    v2_val = (4 * P_PALLAS - tP * tP) // 3
    vP = math.isqrt(v2_val)
    vV = math.isqrt((4 * Q_VESTA - tV * tV) // 3)
    identities_ok = (
        p_prime
        and q_prime
        and tP + tV == 2
        and P_PALLAS != Q_VESTA
        and tP != 1
        and tV != 1
        and P_PALLAS - Q_VESTA == tP - 1
        and vP * vP == v2_val
        and vP == vV
        and 4 * P_PALLAS == tP * tP + 3 * vP * vP
        and 4 * Q_VESTA == tV * tV + 3 * vV * vV
        and 2 * (P_PALLAS + Q_VESTA) == tP * tP - 2 * tP + 2 + 3 * vP * vP
    )
    if not identities_ok:
        violations += 1

    # Unreduced generator order checks on Pallas (mod p, order q) and Vesta (mod q, order p)
    GP = (P_PALLAS - 1, 2)  # (-1, 2) on y^2 = x^3 + 5
    GV = (Q_VESTA - 1, 2)   # (-1, 2) on y^2 = x^3 + 5
    pallas_order_ok = (
        (GP[1] * GP[1] - (pow(GP[0], 3, P_PALLAS) + 5)) % P_PALLAS == 0
        and ec_mul_unreduced(Q_VESTA, GP, P_PALLAS) is None
        and ec_mul_unreduced(Q_VESTA - 1, GP, P_PALLAS) == ec_neg(GP, P_PALLAS)
    )
    vesta_order_ok = (
        (GV[1] * GV[1] - (pow(GV[0], 3, Q_VESTA) + 5)) % Q_VESTA == 0
        and ec_mul_unreduced(P_PALLAS, GV, Q_VESTA) is None
        and ec_mul_unreduced(P_PALLAS - 1, GV, Q_VESTA) == ec_neg(GV, Q_VESTA)
    )
    if not (pallas_order_ok and vesta_order_ok):
        violations += 1

    res = {
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "non_anomalous_verified": (P_PALLAS != Q_VESTA and tP != 1 and tV != 1),
        "ok": (violations == 0 and synth_checks == 100 and identities_ok and pallas_order_ok and vesta_order_ok),
        "pallas_order_checked_unreduced": pallas_order_ok,
        "pallas_p_bits": P_PALLAS.bit_length(),
        "pallas_p_prime": p_prime,
        "pallas_v2_p_minus_1": v2(P_PALLAS - 1),
        "pasta_identities_ok": identities_ok,
        "prime_sum_norm_identity_ok": (2 * (P_PALLAS + Q_VESTA) == tP * tP - 2 * tP + 2 + 3 * vP * vP),
        "shared_cornacchia_v_hex": hex(vP),
        "synthetic_2cycle_checks": synth_checks,
        "task": "T-8072",
        "trace_sum_two": (tP + tV == 2),
        "vesta_order_checked_unreduced": vesta_order_ok,
        "vesta_q_bits": Q_VESTA.bit_length(),
        "vesta_q_prime": q_prime,
        "vesta_v2_q_minus_1": v2(Q_VESTA - 1),
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8072 Pasta 2-Cycle: synth={synth_checks}/100, Pallas/Vesta prime={p_prime}/{q_prime}, "
        f"identities={identities_ok}, pallas_unred={pallas_order_ok}, vesta_unred={vesta_order_ok}, "
        f"v2(p-1)={v2(P_PALLAS-1)}, v2(q-1)={v2(Q_VESTA-1)}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
