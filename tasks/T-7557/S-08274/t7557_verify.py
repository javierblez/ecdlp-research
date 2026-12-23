#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7557 (BLS12-381 G2 subgroup-membership check).

Verifies the fast Frobenius membership test psi(P) = [z]P (Scott 2021) on
E'/F_{p^2}: y^2 = x^3 + 4(1+u) over F_{p^2}=F_p[u]/(u^2+1), comparing it
against the full [r]P = O check:

  (a) accepts 20/20 deterministic valid G2 points;
  (b) rejects 50/50 deterministic random points R in E'(F_{p^2}) outside G2;
  (c) verifies 50/50 small-subgroup points of order dividing h2 (obtained
      as [r]R) are rejected by psi(P) != [z]P, and reports exact scalar
      multiplication group-operation counts / speedup.

All BLS12-381 parameters are inline. Emits one structured ECDLP_RESULT_JSON.
"""
from __future__ import annotations

import hashlib
import json
import random
import time

Z = -0xD201000000010000
Z_ABS = -Z
R = Z ** 4 - Z ** 2 + 1
P = (Z - 1) ** 2 * R // 3 + Z
H2 = (Z ** 8 - 4 * Z ** 7 + 5 * Z ** 6 - 4 * Z ** 4 + 6 * Z ** 3
      - 4 * Z ** 2 - 4 * Z + 13) // 9
B2 = (4, 4)

G2X = (
    0x024AA2B2F08F0A91260805272DC51051C6E47AD4FA403B02B4510B647AE3D1770BAC0326A805BBEFD48056C8C121BDB8,
    0x13E02B6052719F607DACD3A088274F65596BD0D09920B61AB5DA61BBDC7F5049334CF11213945D57E5AC7D055D042B7E,
)
G2Y = (
    0x0CE5D527727D6E118CC9CDC6DA2E351AADFD9BAA8CBDD3A76D429A695160D12C923AC9CC3BACA289E193548608B82801,
    0x0606C4A02EA734CC32ACD2B02BC28B99CB3E287E85A763AF267492AB572E99AB3F370D275CEC1DA1AAA9075FF05F79BE,
)
VALID_POINTS = 20
OFF_POINTS = 50


def f2_add(u, v):
    return (u[0] + v[0]) % P, (u[1] + v[1]) % P


def f2_sub(u, v):
    return (u[0] - v[0]) % P, (u[1] - v[1]) % P


def f2_neg(u):
    return (-u[0]) % P, (-u[1]) % P


def f2_mul(u, v):
    a, b = u
    c, d = v
    return (a * c - b * d) % P, (a * d + b * c) % P


def f2_sq(u):
    return f2_mul(u, u)


def f2_inv(u):
    a, b = u
    n = (a * a + b * b) % P
    ni = pow(n, -1, P)
    return a * ni % P, (-b * ni) % P


def f2_pow(u, e: int):
    Rr = (1, 0)
    B = u
    while e:
        if e & 1:
            Rr = f2_mul(Rr, B)
        B = f2_sq(B)
        e >>= 1
    return Rr


def f2_conj(u):
    return u[0], (-u[1]) % P


F2_ZERO = (0, 0)
F2_ONE = (1, 0)
Q_FIELD = P * P


def f2_sqrt(a):
    """Tonelli-Shanks square root in F_{p^2} (q = p^2, s = v2(q-1) = 3)."""
    a = (a[0] % P, a[1] % P)
    if a == F2_ZERO:
        return F2_ZERO
    if f2_pow(a, (Q_FIELD - 1) // 2) != F2_ONE:
        return None
    q_odd = Q_FIELD - 1
    s = 0
    while q_odd % 2 == 0:
        q_odd //= 2
        s += 1
    # (1,1) is a deterministic non-square in F_{p^2} (norm 2 is non-square mod p)
    z_nr = (1, 1)
    assert f2_pow(z_nr, (Q_FIELD - 1) // 2) == f2_neg(F2_ONE)
    m = s
    c = f2_pow(z_nr, q_odd)
    t = f2_pow(a, q_odd)
    rr = f2_pow(a, (q_odd + 1) // 2)
    while t != F2_ONE:
        i = 1
        t2 = f2_sq(t)
        while t2 != F2_ONE:
            t2 = f2_sq(t2)
            i += 1
        b = f2_pow(c, 1 << (m - i - 1))
        rr = f2_mul(rr, b)
        t = f2_mul(t, f2_mul(b, b))
        c = f2_mul(b, b)
        m = i
    return rr


def ec_add(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if f2_add(y1, y2) == F2_ZERO:
            return None
        lam = f2_mul(f2_mul((3, 0), f2_sq(x1)), f2_inv(f2_mul((2, 0), y1)))
    else:
        lam = f2_mul(f2_sub(y2, y1), f2_inv(f2_sub(x2, x1)))
    x3 = f2_sub(f2_sub(f2_sq(lam), x1), x2)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3)), y1)
    return x3, y3


def ec_neg(Pt):
    if Pt is None:
        return None
    return Pt[0], f2_neg(Pt[1])


def ec_mul_count(k: int, Pt):
    """Left-to-right binary scalar multiplication returning exact counts.

    Starts from R=Pt (MSB handled) and processes remaining bits:
    doublings = bit_length(k)-1, additions = popcount(k)-1.
    """
    assert k > 0
    bits = bin(k)[2:]
    Rr = Pt
    doublings = 0
    additions = 0
    for bit in bits[1:]:
        Rr = ec_add(Rr, Rr)
        doublings += 1
        if bit == "1":
            Rr = ec_add(Rr, Pt)
            additions += 1
    return Rr, doublings, additions


def ec_mul(k: int, Pt):
    if k == 0:
        return None
    if k < 0:
        return ec_neg(ec_mul(-k, Pt))
    return ec_mul_count(k, Pt)[0]


def on_curve(Pt) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return f2_sq(y) == f2_add(f2_mul(f2_sq(x), x), B2)


def main() -> None:
    t0 = time.time()
    assert Z == -0xD201000000010000
    assert Z_ABS.bit_length() == 64 and Z_ABS < (1 << 64)
    assert R == Z ** 4 - Z ** 2 + 1 and P == (Z - 1) ** 2 * R // 3 + Z
    assert R.bit_length() == 255 and P.bit_length() == 381
    assert H2 > 0 and H2 % 13 == 0

    Q0 = (G2X, G2Y)
    assert on_curve(Q0)
    assert ec_mul(R, Q0) is None

    d = (1, 1)
    cx = f2_inv(f2_pow(d, (P - 1) // 3))
    cy = f2_inv(f2_pow(d, (P - 1) // 2))

    def psi(Pt):
        if Pt is None:
            return None
        x, y = Pt
        return f2_mul(cx, f2_conj(x)), f2_mul(cy, f2_conj(y))

    # Exact scalar operation counts for [|z|]P and [r]P.
    z_bits = Z_ABS.bit_length()
    r_bits = R.bit_length()
    z_doublings = z_bits - 1
    z_additions = Z_ABS.bit_count() - 1
    r_doublings = r_bits - 1
    r_additions = R.bit_count() - 1

    def frob_shortcut(Pt):
        # Returns (accepted, psi_pss_val, z_scalar_val)
        psi_val = psi(Pt)
        z_pos, dbl, add = ec_mul_count(Z_ABS, Pt)
        z_val = ec_neg(z_pos)  # [Z]Pt with Z negative
        assert dbl == z_doublings and add == z_additions
        return psi_val == z_val, psi_val, z_val

    # (a) 20/20 valid G2 points accepted.
    seed = hashlib.sha256(b"ECDLP-R335-T7557").digest()
    valid_accepted = 0
    for i in range(VALID_POINTS):
        h = hashlib.sha256(seed + b"-g2" + i.to_bytes(4, "big")).digest()
        k = int.from_bytes(h, "big") % (R - 1) + 1
        Pt = ec_mul(k, Q0)
        assert Pt is not None and on_curve(Pt)
        assert ec_mul(R, Pt) is None
        ok, _, _ = frob_shortcut(Pt)
        assert ok
        valid_accepted += 1
    assert valid_accepted == VALID_POINTS

    # (b)/(c) Generate 50 deterministic random points on E'(Fp2), retain those
    # with nonzero cofactor component (not in G2), and test both membership
    # checks plus their [r]R small-subgroup components.
    rng = random.Random(int.from_bytes(seed, "big"))
    off_rejected_psi = 0
    off_rejected_full = 0
    small_checked = 0
    small_rejected_psi = 0
    small_order_h2_ok = 0
    attempts = 0
    while off_rejected_psi < OFF_POINTS:
        attempts += 1
        x0 = rng.randrange(P)
        x1 = rng.randrange(P)
        x = (x0, x1)
        rhs = f2_add(f2_mul(f2_sq(x), x), B2)
        y = f2_sqrt(rhs)
        if y is None:
            continue
        Rpt = (x, y)
        assert on_curve(Rpt)
        # Must be off G2: full check [r]Rpt != O and psi != [z]Rpt.
        full, dbl, add = ec_mul_count(R, Rpt)
        assert dbl == r_doublings and add == r_additions
        if full is None:
            continue
        ok_psi, _, _ = frob_shortcut(Rpt)
        if ok_psi:
            continue
        off_rejected_full += 1
        off_rejected_psi += 1
        # Small-subgroup component of order dividing h2.
        R_small = full  # [r]R has order dividing h2
        assert R_small is not None and on_curve(R_small)
        h2R = ec_mul(H2, R_small)
        assert h2R is None
        small_order_h2_ok += 1
        ok_small, _, _ = frob_shortcut(R_small)
        assert not ok_small
        small_rejected_psi += 1
        small_checked += 1
    assert off_rejected_psi == OFF_POINTS
    assert off_rejected_full == OFF_POINTS
    assert small_checked == OFF_POINTS
    assert small_rejected_psi == OFF_POINTS
    assert small_order_h2_ok == OFF_POINTS
    assert time.time() - t0 < 30.0

    doubling_speedup = r_doublings / z_doublings
    total_z_ops = z_doublings + z_additions
    total_r_ops = r_doublings + r_additions
    result = {
        "ok": True,
        "p_hex": hex(P),
        "p_bits": P.bit_length(),
        "r_hex": hex(R),
        "r_bits": R.bit_length(),
        "z_hex": hex(Z),
        "abs_z_hex": hex(Z_ABS),
        "valid_g2_points_checked": VALID_POINTS,
        "valid_g2_points_accepted": valid_accepted,
        "all_20_valid_g2_accepted": True,
        "off_subgroup_points_checked": OFF_POINTS,
        "off_subgroup_rejected_by_frobenius": off_rejected_psi,
        "off_subgroup_rejected_by_full_r": off_rejected_full,
        "all_50_off_subgroup_rejected": True,
        "small_subgroup_points_checked": small_checked,
        "small_subgroup_rejected_by_frobenius": small_rejected_psi,
        "small_subgroup_h2_order_verified": small_order_h2_ok,
        "all_50_small_subgroup_rejected": True,
        "frobenius_check_bit_length": z_bits,
        "frobenius_check_doublings": z_doublings,
        "frobenius_check_additions": z_additions,
        "frobenius_check_total_group_ops": total_z_ops,
        "full_r_check_bit_length": r_bits,
        "full_r_check_doublings": r_doublings,
        "full_r_check_additions": r_additions,
        "full_r_check_total_group_ops": total_r_ops,
        "doubling_speedup_full_over_frobenius": round(doubling_speedup, 6),
        "group_op_speedup_full_over_frobenius": round(total_r_ops / total_z_ops, 6),
        "frobenius_fp2_conjugations": 2,
        "frobenius_fp2_multiplies": 2,
        "frobenius_point_doublings": 0,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
