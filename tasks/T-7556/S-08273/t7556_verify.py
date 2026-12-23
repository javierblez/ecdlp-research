#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7556 (BLS12-381 G2 Frobenius and 4D GLS).

Implements F_{p^2} = F_p[u]/(u^2+1), E'/F_{p^2}: y^2 = x^3 + 4(1+u),
untwisted Frobenius endomorphism psi(x,y) = (c_x x^p, c_y y^p), and the
standard BLS12-381 G2 generator (all parameters inline). Verifies:

  * [r]Q = O, psi(Q) = [z]Q (z = -0xd201000000010000, equivalently -[|z|]Q),
    psi^2(Q) = [z^2]Q, psi^4(Q) - psi^2(Q) + Q = O, psi^6(Q) = -Q;
  * 20 deterministic 255-bit scalars k in [1,r-1] admit 4D base-|z| GLS
    decomposition [k]Q = sum_{i=0}^3 [k_i] psi^i(Q) with |k_i| < |z| < 2^64.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import time

Z = -0xD201000000010000
Z_ABS = -Z
R = Z ** 4 - Z ** 2 + 1
P = (Z - 1) ** 2 * R // 3 + Z
B2 = (4, 4)

G2X = (
    0x024AA2B2F08F0A91260805272DC51051C6E47AD4FA403B02B4510B647AE3D1770BAC0326A805BBEFD48056C8C121BDB8,
    0x13E02B6052719F607DACD3A088274F65596BD0D09920B61AB5DA61BBDC7F5049334CF11213945D57E5AC7D055D042B7E,
)
G2Y = (
    0x0CE5D527727D6E118CC9CDC6DA2E351AADFD9BAA8CBDD3A76D429A695160D12C923AC9CC3BACA289E193548608B82801,
    0x0606C4A02EA734CC32ACD2B02BC28B99CB3E287E85A763AF267492AB572E99AB3F370D275CEC1DA1AAA9075FF05F79BE,
)
TRIALS = 20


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


def ec_mul(k: int, Pt):
    assert k >= 0
    Rr = None
    Q = Pt
    while k:
        if k & 1:
            Rr = ec_add(Rr, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return Rr


def ec_mul_signed(k: int, Pt):
    if k < 0:
        return ec_neg(ec_mul(-k, Pt))
    return ec_mul(k, Pt)


def on_curve(Pt) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    lhs = f2_sq(y)
    rhs = f2_add(f2_mul(f2_sq(x), x), B2)
    return lhs == rhs


def main() -> None:
    t0 = time.time()
    assert Z == -0xD201000000010000
    assert Z_ABS < (1 << 64)
    assert R == Z ** 4 - Z ** 2 + 1
    assert R.bit_length() == 255
    assert P == (Z - 1) ** 2 * R // 3 + Z
    assert P.bit_length() == 381 and 3 * P == (Z - 1) ** 2 * R + 3 * Z

    Q = (G2X, G2Y)
    assert on_curve(Q)
    assert ec_mul(R, Q) is None
    assert Q is not None

    # Untwisted Frobenius constants for d = 1+u:
    # c_x = d^{(1-p)/3}, c_y = d^{(1-p)/2}.
    d = (1, 1)
    cx = f2_inv(f2_pow(d, (P - 1) // 3))
    cy = f2_inv(f2_pow(d, (P - 1) // 2))
    assert f2_mul(f2_pow(cx, 3), f2_pow(d, P - 1)) == (1, 0)
    assert f2_mul(f2_sq(cy), f2_pow(d, P - 1)) == (1, 0)

    def psi(Pt):
        if Pt is None:
            return None
        x, y = Pt
        return (f2_mul(cx, f2_conj(x)), f2_mul(cy, f2_conj(y)))

    psiQ = psi(Q)
    Q2 = psi(psiQ)
    Q3 = psi(Q2)
    Q4 = psi(Q3)
    assert psiQ is not None and on_curve(psiQ)
    assert Q2 is not None and Q3 is not None and Q4 is not None
    assert all(on_curve(Pt) for Pt in (Q2, Q3, Q4))

    zQ = ec_mul_signed(Z, Q)  # Z is negative: -[|Z|]Q
    z2Q = ec_mul(Z_ABS * Z_ABS, Q)
    assert psiQ == zQ
    assert Q2 == z2Q
    assert ec_mul(R, psiQ) is None
    # psi^4(Q) - psi^2(Q) + Q = O and psi^6(Q) = -Q.
    assert ec_add(ec_add(Q4, ec_neg(Q2)), Q) is None
    Q6 = psi(psi(Q4))
    assert Q6 == ec_neg(Q)

    seed = hashlib.sha256(b"ECDLP-R335-T7556").digest()
    rows = []
    for trial in range(TRIALS):
        h = hashlib.sha256(seed + trial.to_bytes(4, "big")).digest()
        k = int.from_bytes(h, "big") % (R - 1) + 1
        # Exact balanced base-|Z| expansion with signs matching powers of Z.
        tmp = k
        digits = []
        for _ in range(4):
            digits.append(tmp % Z_ABS)
            tmp //= Z_ABS
        assert tmp == 0
        coeffs = [digits[0], -digits[1], digits[2], -digits[3]]
        assert sum(coeffs[i] * (Z ** i) for i in range(4)) == k
        assert max(abs(c) for c in coeffs) < Z_ABS < (1 << 64)
        lhs = ec_mul(k, Q)
        rhs = None
        for i, c in enumerate(coeffs):
            Pi = (Q, psiQ, Q2, Q3)[i]
            rhs = ec_add(rhs, ec_mul_signed(c, Pi))
        assert rhs == lhs
        rows.append({
            "trial": trial,
            "k_bits": k.bit_length(),
            "k_hex": hex(k),
            "coefficients_hex": [hex(c) for c in coeffs],
            "max_abs_coeff_bits": max(abs(c).bit_length() for c in coeffs),
            "all_abs_coeff_lt_z": True,
            "reconstruction_exact": True,
        })
    assert all(row["max_abs_coeff_bits"] <= 64 for row in rows)
    assert time.time() - t0 < 30.0

    result = {
        "ok": True,
        "p_hex": hex(P),
        "p_bits": P.bit_length(),
        "r_hex": hex(R),
        "r_bits": R.bit_length(),
        "z_hex": hex(Z),
        "abs_z_hex": hex(Z_ABS),
        "abs_z_lt_2pow64": True,
        "curve_B2": list(B2),
        "G2_x_hex": [hex(c) for c in G2X],
        "G2_y_hex": [hex(c) for c in G2Y],
        "G2_on_curve": True,
        "rG2_is_O": True,
        "psi_cx_hex": [hex(c) for c in cx],
        "psi_cy_hex": [hex(c) for c in cy],
        "psi_G2_equals_z_scalar": True,
        "psi_G2_equals_minus_abs_z_scalar": True,
        "psi2_G2_equals_z2_scalar": True,
        "psi4_minus_psi2_plus_1_is_O": True,
        "psi6_G2_equals_minus_G2": True,
        "scalar_gls_checks": TRIALS,
        "all_20_4d_gls_reconstructions": True,
        "max_abs_coeff_bits": max(row["max_abs_coeff_bits"] for row in rows),
        "all_abs_coeff_lt_2pow64": True,
        "gls_results": rows,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
