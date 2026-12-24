#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7998:
RFC 9380 Section 8.7 secp256k1_XMD:SHA-256_SSWU_RO_ Simplified SWU map
to isogenous E' and Appendix E.1 degree-3 isogeny phi3 -> secp256k1.

All RFC 9380 secp256k1 E' constants, 3-isogeny constants, SHA-256
expand_message_xmd, F_p arithmetic, and secp256k1 operations are inline.
Uses only Python stdlib hashlib/json.  Emits flat timing-free scalar
ECDLP_RESULT_JSON.  No general o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json

# --- Inline secp256k1 and RFC 9380 E'/phi3 constants ---
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
B_CURVE = 7
Z_SWU = (-11) % P

# E': y^2 = x^3 + A_ISO*x + B_ISO, RFC 9380 Section 8.7
A_ISO = 0x3F8731ABDD661ADCA08A5558F0F5D272E953D363CB6F0E5D405447C01A444533 % P
B_ISO = 1771

# Appendix E.1 3-isogeny constants (ascending powers of x')
K1 = [
    0x8e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38daaaaa8c7,
    0x7d3d4c80bc321d5b9f315cea7fd44c5d595d2fc0bf63b92dfff1044f17c6581,
    0x534c328d23f234e6e2a413deca25caece4506144037c40314ecbd0b53d9dd262,
    0x8e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38daaaaa88c,
]
K2 = [
    0xd35771193d94918a9ca34ccbb7b640dd86cd409542f8487d9fe6b745781eb49b,
    0xedadc6f64383dc1df7c4b2d51b54225406d36b641f5e41bbc52a56612a8c6d14,
]
K3 = [
    0x4bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684b8e38e23c,
    0xc75e0c32d5cb7c0fa9d0a54b12a0a6d5647ab046d686da6fdffc90fc201d71a3,
    0x29a6194691f91a73715209ef6512e576722830a201be2018a765e85a9ecee931,
    0x2f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f38e38d84,
]
K4 = [
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff93b,
    0x7a06534bb8bdb49fd5e9e6632722c2989467c1bfc8e8d978dfb425d2685c2573,
    0x6484aa716545ca2cf3a70c3fa8fe337e0a3d21162f0d6299a7bf8192bfd2a76f,
]


# --- F_p helpers ---
def is_square(x):
    x %= P
    if x == 0:
        return True
    return pow(x, (P - 1) // 2, P) == 1


def fp_sqrt(x):
    x %= P
    if x == 0:
        return 0
    y = pow(x, (P + 1) // 4, P)
    if (y * y) % P != x:
        return None
    return y


def inv0(x):
    x %= P
    return 0 if x == 0 else pow(x, -1, P)


def sgn0(x):
    return x % 2


# --- secp256k1 affine arithmetic ---
def ec_add(Q1, Q2):
    if Q1 is None:
        return Q2
    if Q2 is None:
        return Q1
    x1, y1 = Q1
    x2, y2 = Q2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Q):
    return None if Q is None else (Q[0], (-Q[1]) % P)


def ec_mul(k, Q):
    k %= R
    if k == 0 or Q is None:
        return None
    res = None
    base = Q
    while k > 0:
        if k & 1:
            res = ec_add(res, base)
        base = ec_add(base, base)
        k >>= 1
    return res


def on_secp(Q):
    if Q is None:
        return True
    x, y = Q
    return (y * y - (x * x * x + 7)) % P == 0


def on_eprime(x, y):
    return (y * y - (x * x * x + A_ISO * x + B_ISO)) % P == 0


# --- RFC 9380 Section 6.6.3 Simplified SWU on E' ---
def swu_to_eprime(u):
    """Return (x, y, branch, exceptional) for Simplified SWU on E'."""
    u %= P
    Z = Z_SWU
    Z2u4 = (Z * Z * pow(u, 4, P)) % P
    Zu2 = (Z * u * u) % P
    den = (Z2u4 + Zu2) % P
    exceptional = False
    if den == 0:
        exceptional = True
        x1 = (B_ISO * pow((Z * A_ISO) % P, -1, P)) % P
    else:
        tv1 = inv0(den)
        x1 = ((-B_ISO) * inv0(A_ISO) * (1 + tv1)) % P
    gx1 = (pow(x1, 3, P) + A_ISO * x1 + B_ISO) % P
    x2 = (Z * u * u * x1) % P
    gx2 = (pow(x2, 3, P) + A_ISO * x2 + B_ISO) % P
    if is_square(gx1):
        x = x1
        y = fp_sqrt(gx1)
        branch = 1
    else:
        x = x2
        y = fp_sqrt(gx2)
        branch = 2
    if y is None:
        return None
    if sgn0(u) != sgn0(y):
        y = (-y) % P
    return (x, y, branch, exceptional, gx1, gx2, x1, x2)


def eval_poly(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % P
    return acc


# --- RFC 9380 Appendix E.1 3-isogeny phi3: E' -> secp256k1 ---
def phi3(x, y):
    xn = eval_poly([c % P for c in K1], x)
    xd = (x * x + (K2[1] % P) * x + (K2[0] % P)) % P
    yn = eval_poly([c % P for c in K3], x)
    yd = (pow(x, 3, P) + (K4[2] % P) * x * x + (K4[1] % P) * x +
          (K4[0] % P)) % P
    if xd == 0 or yd == 0:
        return None, True
    X = (xn * pow(xd, -1, P)) % P
    Y = (y * yn % P) * pow(yd, -1, P) % P
    return (X, Y), False


# --- Full RFC 9380 hash-to-curve pipeline (RO) ---
def expand_message_xmd(msg, dst, len_in_bytes):
    b_in_bytes = 32
    s_in_bytes = 64
    ell = (len_in_bytes + b_in_bytes - 1) // b_in_bytes
    if ell > 255 or len_in_bytes > 65535 or len(dst) > 255:
        raise ValueError("expand_message_xmd limits")
    dst_prime = dst + bytes([len(dst)])
    z_pad = bytes(s_in_bytes)
    msg_prime = (z_pad + msg + len_in_bytes.to_bytes(2, "big") +
                 bytes([0]) + dst_prime)
    b0 = hashlib.sha256(msg_prime).digest()
    blocks = []
    b_prev = b0
    for i in range(1, ell + 1):
        if i == 1:
            inp = b0 + bytes([1]) + dst_prime
        else:
            xor = bytes(x ^ y for x, y in zip(b0, b_prev))
            inp = xor + bytes([i]) + dst_prime
        bi = hashlib.sha256(inp).digest()
        blocks.append(bi)
        b_prev = bi
    return b"".join(blocks)[:len_in_bytes]


def hash_to_field(msg, count, dst):
    L = 48
    len_in_bytes = count * L
    uniform = expand_message_xmd(msg, dst, len_in_bytes)
    out = []
    for i in range(count):
        tv = uniform[i * L:(i + 1) * L]
        out.append(int.from_bytes(tv, "big") % P)
    return out


def hash_to_curve_ro(msg, dst):
    u0, u1 = hash_to_field(msg, 2, dst)
    res0 = swu_to_eprime(u0)
    res1 = swu_to_eprime(u1)
    if res0 is None or res1 is None:
        return None
    p0 = phi3(res0[0], res0[1])[0]
    p1 = phi3(res1[0], res1[1])[0]
    return ec_add(p0, p1)


def main():
    violations = 0
    trials = 500
    # 500 deterministic inputs u in F_p, including u=0
    inputs = [0]
    ctr = 1
    while len(inputs) < trials:
        h = hashlib.sha256(f"T-7998:SWU:u:{ctr}".encode("ascii")).digest()
        u = int.from_bytes(h, "big") % P
        if u not in inputs:
            inputs.append(u)
        ctr += 1

    branch1 = 0
    branch2 = 0
    exceptional_count = 0
    swu_valid = 0
    phi3_valid = 0
    phi3_order_r = 0
    cubic_scaling_ok = 0
    cubic_scaling_checked = 0
    phi3_exceptional = 0

    for u in inputs:
        res = swu_to_eprime(u)
        if res is None:
            violations += 1
            continue
        x, y, branch, exceptional, gx1, gx2, x1, x2 = res
        if on_eprime(x, y):
            swu_valid += 1
        else:
            violations += 1
        if branch == 1:
            branch1 += 1
        else:
            branch2 += 1
        if exceptional:
            exceptional_count += 1
        else:
            cubic_scaling_checked += 1
            rhs = (pow(Z_SWU, 3, P) * pow(u, 6, P) % P) * gx1 % P
            if gx2 == rhs:
                cubic_scaling_ok += 1
            else:
                violations += 1

        Q, iso_exc = phi3(x, y)
        if iso_exc:
            phi3_exceptional += 1
        if on_secp(Q):
            phi3_valid += 1
        else:
            violations += 1
        if ec_mul(R, Q) is None:
            phi3_order_r += 1
        else:
            violations += 1

    # Full hash-to-curve RO pipeline spot checks (including DST)
    dst = b"QUUX-V01-CS02-with-secp256k1_XMD:SHA-256_SSWU_RO_"
    h2c_vectors = 10
    h2c_ok = 0
    for i in range(h2c_vectors):
        msg = f"T-7998 hash_to_curve message {i}".encode("ascii")
        Pt = hash_to_curve_ro(msg, dst)
        if on_secp(Pt) and ec_mul(R, Pt) is None:
            h2c_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-7998",
        "ok": violations == 0,
        "violations": violations,
        "curve": "secp256k1",
        "named_curve_required_by_task": True,
        "rfc9380_secp256k1_constants_inline": True,
        "swu_inputs_tested": trials,
        "swu_valid_on_eprime": swu_valid,
        "swu_branch_x1_count": branch1,
        "swu_branch_x2_count": branch2,
        "swu_exceptional_count": exceptional_count,
        "cubic_scaling_checked": cubic_scaling_checked,
        "cubic_scaling_matches": cubic_scaling_ok,
        "phi3_denominator_exceptional_count": phi3_exceptional,
        "phi3_valid_secp256k1_points": phi3_valid,
        "phi3_order_r_points": phi3_order_r,
        "hash_to_curve_ro_vectors": h2c_vectors,
        "hash_to_curve_ro_ok": h2c_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7998 RFC9380 secp256k1 SWU+phi3: swu={swu_valid}/500 "
        f"(x1={branch1}, x2={branch2}, exc={exceptional_count}) "
        f"phi3={phi3_valid}/500 order_r={phi3_order_r}/500 "
        f"cubic={cubic_scaling_ok}/{cubic_scaling_checked} "
        f"h2c={h2c_ok}/{h2c_vectors} violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
