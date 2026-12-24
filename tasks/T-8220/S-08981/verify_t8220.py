#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8220 (ECDLP.R359.H1):
Verifies Brier-Joye x-only doubling on NIST P-256 (a = -3) and secp256k1 (a = 0):
  1. Certifies both curves inline (basepoint on-curve, unreduced binary-ladder
     [r]G = O and [r - 1]G = -G);
  2. Tests 50 deterministic points on NIST P-256 and 50 deterministic points on
     secp256k1 for:
       - H1 cleared identity (3*x^2 + a)^2 - 8*x*y^2 == (x^2 - a)^2 - 8*b*x mod p;
       - affine Brier-Joye x-only doubling ((x^2 - a)^2 - 8*b*x)/(4*(x^3 + a*x + b)) == x([2]P);
       - inversion-free projective XZ Brier-Joye doubling (X2/Z2 == x([2]P)) with
         randomized non-trivial projective Z != 0;
  3. Verifies 10 iterated 8-step x-only doubling chains [2^8]P on each curve against
     exact affine repeated doubling.
"""

import hashlib
import json

# NIST P-256 (FIPS 186-4)
P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = (P256_P - 3) % P256_P
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)

# secp256k1 (SEC 2)
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_A = 0
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

NUM_POINTS = 50
NUM_CHAINS = 10
CHAIN_STEPS = 8


def on_curve(pt, a: int, b: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(P1, P2, a: int, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, a: int, p: int):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return acc


def brier_joye_affine_x(x: int, a: int, b: int, p: int) -> int:
    num = (pow((x * x - a) % p, 2, p) - 8 * b * x) % p
    den = (4 * (x * x * x + a * x + b)) % p
    return (num * pow(den, -1, p)) % p


def brier_joye_proj_xz(X: int, Z: int, a: int, b: int, p: int):
    X2_s = (X * X) % p
    Z2_s = (Z * Z) % p
    Z3_s = (Z2_s * Z) % p
    X_out = (pow((X2_s - a * Z2_s) % p, 2, p) - 8 * b * X * Z3_s) % p
    Z_out = (4 * Z * ((X2_s * X + a * X * Z2_s + b * Z3_s) % p)) % p
    return X_out, Z_out


def det_scalar(label: str, mod_val: int) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (mod_val - 3))


def verify_curve(name: str, p: int, a: int, b: int, r: int, G):
    violations = 0
    g_on = on_curve(G, a, b, p)
    negG = (G[0], (-G[1]) % p)
    rG_O = ec_mul_unreduced(r, G, a, p) is None
    rm1G_negG = ec_mul_unreduced(r - 1, G, a, p) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    h1_ok = 0
    affine_ok = 0
    proj_ok = 0
    chains_ok = 0

    for idx in range(NUM_POINTS):
        k = det_scalar(f"T-8220:{name}:pt:{idx}", r)
        P = ec_mul_unreduced(k, G, a, p)
        assert P is not None and on_curve(P, a, b, p)
        x, y = P
        P2 = ec_add(P, P, a, p)
        assert P2 is not None

        # 1. H1 identity
        lhs = (pow((3 * x * x + a) % p, 2, p) - 8 * x * y * y) % p
        rhs = (pow((x * x - a) % p, 2, p) - 8 * b * x) % p
        if lhs == rhs:
            h1_ok += 1
        else:
            violations += 1

        # 2. Affine Brier-Joye x-only doubling
        x_bj = brier_joye_affine_x(x, a, b, p)
        if x_bj == P2[0]:
            affine_ok += 1
        else:
            violations += 1

        # 3. Projective XZ Brier-Joye doubling with non-trivial Z != 0
        Z = det_scalar(f"T-8220:{name}:Z:{idx}", p)
        X = (x * Z) % p
        X2, Z2 = brier_joye_proj_xz(X, Z, a, b, p)
        if Z2 != 0 and (X2 * pow(Z2, -1, p)) % p == P2[0]:
            proj_ok += 1
        else:
            violations += 1

        # 4. 8-step iterated x-only doubling chain for first NUM_CHAINS points
        if idx < NUM_CHAINS:
            Q = P
            Xc, Zc = X, Z
            chain_good = True
            for _ in range(CHAIN_STEPS):
                Q = ec_add(Q, Q, a, p)
                Xc, Zc = brier_joye_proj_xz(Xc, Zc, a, b, p)
                if Q is None or Zc == 0 or (Xc * pow(Zc, -1, p)) % p != Q[0]:
                    chain_good = False
                    break
            if chain_good:
                chains_ok += 1
            else:
                violations += 1

    return {
        f"{name}_basepoint_on_curve": g_on,
        f"{name}_unreduced_rG_eq_O": rG_O,
        f"{name}_unreduced_rm1G_eq_negG": rm1G_negG,
        f"{name}_h1_ok": h1_ok,
        f"{name}_affine_bj_ok": affine_ok,
        f"{name}_proj_xz_bj_ok": proj_ok,
        f"{name}_iter8_chains_ok": chains_ok,
    }, violations


def main():
    d1, v1 = verify_curve("p256", P256_P, P256_A, P256_B, P256_R, P256_G)
    d2, v2 = verify_curve("secp256k1", SECP_P, SECP_A, SECP_B, SECP_R, SECP_G)
    violations = v1 + v2
    result = {
        "chain_steps": CHAIN_STEPS,
        "chains_per_curve": NUM_CHAINS,
        "points_per_curve": NUM_POINTS,
        "task_id": "T-8220",
        "theorem": "ECDLP.R359.H1",
        "violations": violations,
    }
    result.update(d1)
    result.update(d2)
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
