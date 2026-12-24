#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8044 (J0-ECDSA-Ecrecover.1):
Live secp256k1 ECDSA ecrecover, BIP-62 low-s malleability & uniqueness,
and end-to-end nonce-reuse private-key extraction.

Verifies on inline secp256k1 (p = 2^256 - 2^32 - 977, b = 7, prime order r):
  1. Unreduced [r]G = O and [r-1]G = -G (no k %= r shortcut);
  2. 100/100 live ECDSA signatures: verification + ecrecover (via recovery ID v)
     recovering the exact public key Q = [d]G;
  3. 100/100 BIP-62 low-s malleability flips (Rx, s, v) <-> (Rx, r - s, v ^ 1):
     both verify and recover Q, and exactly one satisfies s <= r // 2;
  4. 100/100 live nonce-reuse attacks verifying BOTH exact integer divisibilities:
     - r | ((z1 - z2) * uInv - k)
     - r | (RInv * (s1 * ((z1 - z2) * uInv) - z1) - d)
     and recovering the exact 256-bit private key d and nonce k.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No ECDLP complexity claims.
"""
import hashlib
import json
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)


def jac_dbl(J, p):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    Y2 = (Y * Y) % p
    S = (4 * X * Y2) % p
    M = (3 * X * X) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_add(J1, J2, p):
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    Z1Z1 = (Z1 * Z1) % p
    Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p
    U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 * Z2Z2) % p
    S2 = (Y2 * Z1 * Z1Z1) % p
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    if H == 0:
        if R == 0:
            return jac_dbl(J1, p)
        return (1, 1, 0)
    HH = (H * H) % p
    HHH = (H * HH) % p
    V = (U1 * HH) % p
    X3 = (R * R - HHH - 2 * V) % p
    Y3 = (R * (V - X3) - S1 * HHH) % p
    Z3 = (Z1 * Z2 * H) % p
    return (X3, Y3, Z3)


def jac_to_aff(J, p):
    X, Y, Z = J
    if Z == 0:
        return None
    zi = pow(Z, -1, p)
    z2 = (zi * zi) % p
    z3 = (z2 * zi) % p
    return ((X * z2) % p, (Y * z3) % p)


def ec_mul_unreduced(k, P, p):
    """Unreduced binary Jacobian scalar multiplication (never reduces k mod r)."""
    if P is None or k == 0:
        return None
    acc = (1, 1, 0)
    base = (P[0], P[1], 1)
    while k > 0:
        if k & 1:
            acc = jac_add(acc, base, p)
        base = jac_dbl(base, p)
        k >>= 1
    return jac_to_aff(acc, p)


def ec_add_aff(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    return jac_to_aff(jac_add((P1[0], P1[1], 1), (P2[0], P2[1], 1), p), p)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def det_scalar(tag, r):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return 1 + (h % (r - 1))


def ecdsa_sign(d, z, k):
    R = ec_mul_unreduced(k, SECP_G, SECP_P)
    assert R is not None
    rx_raw, ry = R
    Rx = rx_raw % SECP_R
    assert Rx != 0
    s = (pow(k, -1, SECP_R) * (z + Rx * d)) % SECP_R
    assert s != 0
    v = (ry & 1) | (2 if rx_raw >= SECP_R else 0)
    return Rx, s, v


def ecdsa_verify(Q, z, Rx, s):
    if not (1 <= Rx < SECP_R and 1 <= s < SECP_R):
        return False
    sinv = pow(s, -1, SECP_R)
    u1 = (z * sinv) % SECP_R
    u2 = (Rx * sinv) % SECP_R
    R = ec_add_aff(ec_mul_unreduced(u1, SECP_G, SECP_P), ec_mul_unreduced(u2, Q, SECP_P), SECP_P)
    return R is not None and (R[0] % SECP_R) == Rx


def ecdsa_ecrecover(z, Rx, s, v):
    x = Rx + (SECP_R if (v & 2) else 0)
    if x >= SECP_P:
        return None
    rhs = (pow(x, 3, SECP_P) + SECP_B) % SECP_P
    y = pow(rhs, (SECP_P + 1) >> 2, SECP_P)
    if (y * y) % SECP_P != rhs:
        return None
    if (y & 1) != (v & 1):
        y = (SECP_P - y) % SECP_P
    R = (x, y)
    r_inv = pow(Rx, -1, SECP_R)
    c1 = (r_inv * s) % SECP_R
    c2 = (r_inv * z) % SECP_R
    term1 = ec_mul_unreduced(c1, R, SECP_P)
    term2 = ec_neg(ec_mul_unreduced(c2, SECP_G, SECP_P), SECP_P)
    return ec_add_aff(term1, term2, SECP_P)


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify secp256k1 base point and exact order r (unreduced)
    if (SECP_GY * SECP_GY - (pow(SECP_GX, 3, SECP_P) + SECP_B)) % SECP_P != 0:
        violations += 1
    if ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is not None:
        violations += 1
    if ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) != ec_neg(SECP_G, SECP_P):
        violations += 1

    half_r = SECP_R // 2
    ecrecover_ok = 0
    verify_ok = 0
    bip62_low_s_ok = 0
    nonce_extract_ok = 0
    key_recovery_ok = 0
    int_divisibility_ok = 0

    for i in range(100):
        d = det_scalar(f"T-8044:d:{i}", SECP_R)
        Q = ec_mul_unreduced(d, SECP_G, SECP_P)
        k = det_scalar(f"T-8044:k:{i}", SECP_R)
        z1 = det_scalar(f"T-8044:z1:{i}", SECP_R)
        z2 = det_scalar(f"T-8044:z2:{i}", SECP_R)
        if z1 == z2:
            z2 = (z2 + 1) % SECP_R

        Rx, s1, v1 = ecdsa_sign(d, z1, k)
        Rx2, s2, v2 = ecdsa_sign(d, z2, k)
        if Rx != Rx2 or v1 != v2 or s1 == s2:
            violations += 1
            continue

        # 2. Verify & ecrecover
        if ecdsa_verify(Q, z1, Rx, s1):
            verify_ok += 1
        else:
            violations += 1
        Q_rec = ecdsa_ecrecover(z1, Rx, s1, v1)
        if Q_rec == Q:
            ecrecover_ok += 1
        else:
            violations += 1

        # 3. BIP-62 malleability flip & low-s uniqueness
        s1_flip = SECP_R - s1
        v1_flip = v1 ^ 1
        low1 = (s1 <= half_r)
        low2 = (s1_flip <= half_r)
        if (low1 != low2) and (s1 + s1_flip == SECP_R) and ecdsa_verify(Q, z1, Rx, s1_flip) and ecdsa_ecrecover(z1, Rx, s1_flip, v1_flip) == Q:
            bip62_low_s_ok += 1
        else:
            violations += 1

        # 4. Nonce-reuse extraction & end-to-end key recovery (both ZMod r and exact Z divisibility)
        uInv = pow((s1 - s2) % SECP_R, -1, SECP_R)
        RInv = pow(Rx, -1, SECP_R)
        k_rec = ((z1 - z2) * uInv) % SECP_R
        d_rec = (RInv * (s1 * ((z1 - z2) * uInv) - z1)) % SECP_R
        if k_rec == k:
            nonce_extract_ok += 1
        else:
            violations += 1
        if d_rec == d:
            key_recovery_ok += 1
        else:
            violations += 1
        # Check exact integer divisibilities from Lean theorems directly
        div_k = (((z1 - z2) * uInv - k) % SECP_R == 0)
        div_d = ((RInv * (s1 * ((z1 - z2) * uInv) - z1) - d) % SECP_R == 0)
        if div_k and div_d:
            int_divisibility_ok += 1
        else:
            violations += 1

    res = {
        "bip62_low_s_uniqueness_checks": bip62_low_s_ok,
        "ecdsa_verify_checks": verify_ok,
        "ecrecover_matches": ecrecover_ok,
        "int_divisibility_checks": int_divisibility_ok,
        "key_recovery_matches": key_recovery_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "nonce_extract_matches": nonce_extract_ok,
        "ok": (
            violations == 0
            and ecrecover_ok == 100
            and verify_ok == 100
            and bip62_low_s_ok == 100
            and nonce_extract_ok == 100
            and key_recovery_ok == 100
            and int_divisibility_ok == 100
        ),
        "secp256k1_order_checked_unreduced": True,
        "task": "T-8044",
        "trials": 100,
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8044 ECDSA ecrecover/BIP-62/nonce-reuse on secp256k1: "
        f"verify={verify_ok}/100, ecrecover={ecrecover_ok}/100, "
        f"bip62={bip62_low_s_ok}/100, nonce={nonce_extract_ok}/100, "
        f"key_rec={key_recovery_ok}/100, int_div={int_divisibility_ok}/100, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
