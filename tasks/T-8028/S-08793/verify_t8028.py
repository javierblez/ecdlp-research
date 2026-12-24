#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8028:
SEC1 point compression/decompression, twist rejection, and CM parity
preservation on secp256k1 and BLS12-381 G1.

All parameters are inline.  Emits flat timing-free scalar ECDLP_RESULT_JSON.
No general o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json

# --- Inline curve parameters (required by task) ---
SECP = {
    "name": "secp256k1",
    "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    "b": 7,
    "gx": 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    "gy": 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    "r": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
}
BLS = {
    "name": "bls12_381",
    "p": 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB,
    "b": 4,
    "gx": 0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
    "gy": 0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1,
    "r": 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001,
}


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


def jac_madd(J, Q, p):
    if J is None:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    if Z1 == 0:
        return (Q[0], Q[1], 1)
    x2, y2 = Q
    Z1Z1 = (Z1 * Z1) % p
    U2 = (x2 * Z1Z1) % p
    S2 = (y2 * Z1 * Z1Z1) % p
    H = (U2 - X1) % p
    r = (S2 - Y1) % p
    if H == 0:
        if r == 0:
            return jac_dbl(J, p)
        return (1, 1, 0)
    HH = (H * H) % p
    HHH = (H * HH) % p
    V = (X1 * HH) % p
    X3 = (r * r - HHH - 2 * V) % p
    Y3 = (r * (V - X3) - Y1 * HHH) % p
    Z3 = (Z1 * H) % p
    return (X3, Y3, Z3)


def jac_to_aff(J, p):
    X, Y, Z = J
    if Z == 0:
        return None
    zi = pow(Z, -1, p)
    z2 = (zi * zi) % p
    z3 = (z2 * zi) % p
    return ((X * z2) % p, (Y * z3) % p)


def scalar_mul(k, G, p):
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc, p)
        if bit == "1":
            acc = jac_madd(acc, G, p)
    return jac_to_aff(acc, p)


def on_curve(Pt, p, b):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x * x + b)) % p == 0


def byte_len(p):
    return (p.bit_length() + 7) // 8


def compress(Pt, p):
    x, y = Pt
    prefix = 0x02 if (y & 1) == 0 else 0x03
    return bytes([prefix]) + x.to_bytes(byte_len(p), "big")


def decompress(data, p, b):
    L = byte_len(p)
    if len(data) != L + 1 or data[0] not in (0x02, 0x03):
        return None, "bad_format"
    x = int.from_bytes(data[1:], "big")
    if x >= p:
        return None, "x_range"
    rhs = (x * x % p * x + b) % p
    # p == 3 mod 4: candidate square root via exponent (p+1)/4.
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p != rhs:
        return None, "non_residue"
    want_odd = (data[0] == 0x03)
    if (y & 1) != int(want_odd):
        y_alt = (-y) % p
        if (y_alt & 1) != int(want_odd):
            return None, "parity"
        y = y_alt
    if not on_curve((x, y), p, b):
        return None, "curve"
    return (x, y), "ok"


def find_cube_root_unity(p):
    for a in range(2, 100):
        w = pow(a, (p - 1) // 3, p)
        if w != 1 and pow(w, 3, p) == 1:
            return w
    raise RuntimeError("no cube root of unity found")


def main():
    violations = 0
    out = {
        "task": "T-8028",
        "ok": True,
        "violations": 0,
        "named_curve_required_by_task": True,
        "curve_parameters_inline": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    total_roundtrips = 0
    total_twist = 0
    total_cm = 0
    for c in (SECP, BLS):
        name = c["name"]
        p, b, G, r = c["p"], c["b"], (c["gx"], c["gy"]), c["r"]
        pre = name + "_"
        if not (p % 4 == 3):
            violations += 1
        if not on_curve(G, p, b):
            violations += 1
        if scalar_mul(r, G, p) is not None:
            violations += 1
        out[pre + "p_bits"] = p.bit_length()
        out[pre + "p_mod4"] = p % 4
        out[pre + "compressed_len_bytes"] = byte_len(p) + 1
        out[pre + "curve_b"] = b
        # 500 deterministic valid points [k_i]G with bit-exact SEC1 round-trip
        roundtrips = 0
        for i in range(500):
            h = int.from_bytes(hashlib.sha256(f"T-8028:{name}:k:{i}".encode()).digest(), "big")
            k = 1 + (h % (r - 1))
            P = scalar_mul(k, G, p)
            if P is None or not on_curve(P, p, b):
                violations += 1
                continue
            enc = compress(P, p)
            dec, reason = decompress(enc, p, b)
            if dec == P and enc[0] in (0x02, 0x03) and reason == "ok":
                roundtrips += 1
            else:
                violations += 1
        total_roundtrips += roundtrips
        out[pre + "roundtrip_checks"] = 500
        out[pre + "roundtrip_matches"] = roundtrips
        # 200 deterministic invalid x with x^3+b non-residue; reject & twist y^2=-(x^3+b)
        twist_rejected = 0
        twist_y2_matches = 0
        idx = 0
        while twist_rejected < 200:
            h = int.from_bytes(hashlib.sha256(f"T-8028:{name}:badx:{idx}".encode()).digest(), "big")
            idx += 1
            x = h % p
            rhs = (x * x % p * x + b) % p
            if rhs == 0 or pow(rhs, (p - 1) // 2, p) != p - 1:
                continue
            enc = bytes([0x02]) + x.to_bytes(byte_len(p), "big")
            dec, reason = decompress(enc, p, b)
            if dec is None and reason == "non_residue":
                twist_rejected += 1
            else:
                violations += 1
            neg_rhs = (-rhs) % p
            yt = pow(neg_rhs, (p + 1) // 4, p)
            if (yt * yt) % p == neg_rhs:
                twist_y2_matches += 1
            else:
                violations += 1
        total_twist += twist_rejected
        out[pre + "twist_rejection_checks"] = 200
        out[pre + "twist_rejections"] = twist_rejected
        out[pre + "twist_y2_neg_rhs_matches"] = twist_y2_matches
        # 500 CM parity preservation checks with phi(x,y)=(omega*x,y)
        omega = find_cube_root_unity(p)
        if pow(omega, 3, p) != 1 or omega == 1:
            violations += 1
        cm_checks = 0
        for i in range(500):
            h = int.from_bytes(hashlib.sha256(f"T-8028:{name}:cmk:{i}".encode()).digest(), "big")
            k = 1 + (h % (r - 1))
            P = scalar_mul(k, G, p)
            if P is None:
                violations += 1
                continue
            phiP = ((omega * P[0]) % p, P[1])
            if not on_curve(phiP, p, b):
                violations += 1
                continue
            enc1 = compress(P, p)
            enc2 = compress(phiP, p)
            dec2, reason2 = decompress(enc2, p, b)
            if enc1[0] == enc2[0] and dec2 == phiP and reason2 == "ok":
                cm_checks += 1
            else:
                violations += 1
        total_cm += cm_checks
        out[pre + "cm_parity_checks"] = 500
        out[pre + "cm_parity_matches"] = cm_checks
        out[pre + "omega_mod_p"] = hex(omega)
    out["total_roundtrip_checks"] = 1000
    out["total_roundtrip_matches"] = total_roundtrips
    out["total_twist_rejections"] = total_twist
    out["total_cm_parity_matches"] = total_cm
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_roundtrips == 1000
        and total_twist == 400
        and total_cm == 1000
    )
    print(
        f"T-8028 SEC1 compress/decompress: roundtrips={total_roundtrips}/1000 "
        f"twist_rejections={total_twist}/400 cm_parity={total_cm}/1000 "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
