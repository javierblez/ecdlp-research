#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8463 (ECDLP.R373.H3):
Constant-time RFC 7748 Montgomery ladder verified against:
  (a) affine double-and-add on 200 random scalars + edge cases over p = 2029;
  (b) official RFC 7748 Section 5.2 (vectors 1, 2, 1-iter & 1000-iter u=9)
      and Section 6.1 (Alice/Bob DH basepoint u=9 & shared secret) X25519 vectors.
"""

import json
import random

P25519 = (1 << 255) - 19
A24_25519 = 121665  # (486662 - 2) // 4


def cswap(swap: int, x2: int, x3: int):
    """Constant-time conditional swap on integer coordinates."""
    dummy = (-swap) & (x2 ^ x3)
    return x2 ^ dummy, x3 ^ dummy


def montgomery_ladder_x(k: int, u: int, p: int, a24: int, nbits: int) -> int:
    """RFC 7748 Section 5 constant-time x-only Montgomery ladder."""
    x_1 = u % p
    x_2, z_2 = 1, 0
    x_3, z_3 = x_1, 1
    swap = 0
    for t in range(nbits - 1, -1, -1):
        k_t = (k >> t) & 1
        swap ^= k_t
        x_2, x_3 = cswap(swap, x_2, x_3)
        z_2, z_3 = cswap(swap, z_2, z_3)
        swap = k_t

        A = (x_2 + z_2) % p
        AA = (A * A) % p
        B = (x_2 - z_2) % p
        BB = (B * B) % p
        E = (AA - BB) % p
        C = (x_3 + z_3) % p
        D = (x_3 - z_3) % p
        DA = (D * A) % p
        CB = (C * B) % p
        x_3 = pow((DA + CB) % p, 2, p)
        z_3 = (x_1 * pow((DA - CB) % p, 2, p)) % p
        x_2 = (AA * BB) % p
        z_2 = (E * (AA + a24 * E)) % p

    x_2, x_3 = cswap(swap, x_2, x_3)
    z_2, z_3 = cswap(swap, z_2, z_3)
    return (x_2 * pow(z_2, p - 2, p)) % p


def decode_scalar_25519(s_bytes: bytes) -> int:
    b = bytearray(s_bytes)
    b[0] &= 248
    b[31] &= 127
    b[31] |= 64
    return int.from_bytes(b, "little")


def decode_u_25519(u_bytes: bytes) -> int:
    b = bytearray(u_bytes)
    b[31] &= 127
    return int.from_bytes(b, "little") % P25519


def encode_u_25519(u: int) -> bytes:
    return (u % P25519).to_bytes(32, "little")


def x25519(k_bytes: bytes, u_bytes: bytes) -> bytes:
    k = decode_scalar_25519(k_bytes)
    u = decode_u_25519(u_bytes)
    out = montgomery_ladder_x(k, u, P25519, A24_25519, 255)
    return encode_u_25519(out)


# Affine Montgomery arithmetic on y^2 = x^3 + A*x^2 + x mod p
def mont_aff_add(P1, P2, A: int, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - A - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def mont_aff_mul_unreduced(k: int, P, A: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = mont_aff_add(R, Q, A, p)
        Q = mont_aff_add(Q, Q, A, p)
        k >>= 1
    return R


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # =========================================================================
    # Part (a): 200 random scalars + edge cases over p = 2029 (A = 6, a24 = 1)
    # =========================================================================
    p_s = 2029
    A_s = 6
    a24_s = 1  # (A_s - 2) / 4 = 1
    # Count exact order of y^2 = x^3 + 6*x^2 + x mod 2029 and find a full-order / large-order generator
    pts_s = []
    for x in range(p_s):
        rhs = (x * x * x + A_s * x * x + x) % p_s
        y = tonelli_shanks(rhs, p_s)
        if y is not None:
            pts_s.append((x, y))
            if y != 0:
                pts_s.append((x, p_s - y))
    order_s = len(pts_s) + 1
    # Pick first point with x > 1 and y != 0
    G_s = next(P for P in pts_s if P[0] > 1 and P[1] != 0)
    if mont_aff_mul_unreduced(order_s, G_s, A_s, p_s) is not None:
        violations += 1

    # Verify 200 random scalars against affine double-and-add
    n_random = 200
    small_random_passed = 0
    for _ in range(n_random):
        k = rng.randrange(1, order_s)
        aff = mont_aff_mul_unreduced(k, G_s, A_s, p_s)
        aff_x = 0 if aff is None else aff[0]
        lad_x = montgomery_ladder_x(k, G_s[0], p_s, a24_s, 12)
        if lad_x == aff_x:
            small_random_passed += 1
        else:
            violations += 1

    # Edge cases: k in {0, 1, 2, 3, order_s - 1, order_s}
    edge_ks = [0, 1, 2, 3, order_s - 1, order_s]
    small_edge_passed = 0
    for k in edge_ks:
        aff = mont_aff_mul_unreduced(k, G_s, A_s, p_s)
        aff_x = 0 if aff is None else aff[0]
        lad_x = montgomery_ladder_x(k, G_s[0], p_s, a24_s, 12)
        if lad_x == aff_x:
            small_edge_passed += 1
        else:
            violations += 1

    # =========================================================================
    # Part (b): Official RFC 7748 Section 5.2 and Section 6.1 X25519 vectors
    # =========================================================================
    # RFC 7748 Sec 5.2 Vector 1
    v1_out = x25519(
        bytes.fromhex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4"),
        bytes.fromhex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"),
    ).hex()
    rfc_vec1_ok = (v1_out == "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552")

    # RFC 7748 Sec 5.2 Vector 2
    v2_out = x25519(
        bytes.fromhex("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d"),
        bytes.fromhex("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493"),
    ).hex()
    rfc_vec2_ok = (v2_out == "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957")

    # RFC 7748 Sec 5.2 Iterated basepoint u = 9 (1 and 1000 iterations)
    u9_bytes = encode_u_25519(9)
    k_it = u9_bytes
    u_it = u9_bytes
    k_next = x25519(k_it, u_it)
    rfc_iter1_ok = (k_next.hex() == "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079")
    k_it, u_it = k_next, k_it
    for _ in range(999):
        k_next = x25519(k_it, u_it)
        k_it, u_it = k_next, k_it
    rfc_iter1000_ok = (k_it.hex() == "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51")

    # RFC 7748 Sec 6.1 Diffie-Hellman basepoint u = 9 test vector
    a_priv = bytes.fromhex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
    b_priv = bytes.fromhex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
    a_pub = x25519(a_priv, u9_bytes)
    b_pub = x25519(b_priv, u9_bytes)
    shared_ab = x25519(a_priv, b_pub)
    shared_ba = x25519(b_priv, a_pub)
    rfc_dh_alice_ok = (a_pub.hex() == "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a")
    rfc_dh_bob_ok = (b_pub.hex() == "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f")
    rfc_dh_shared_ok = (
        shared_ab == shared_ba
        and shared_ab.hex() == "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"
    )

    if not all([
        rfc_vec1_ok,
        rfc_vec2_ok,
        rfc_iter1_ok,
        rfc_iter1000_ok,
        rfc_dh_alice_ok,
        rfc_dh_bob_ok,
        rfc_dh_shared_ok,
    ]):
        violations += 1

    result = {
        "task_id": "T-8463",
        "theorem": "ECDLP.R373.H3",
        "p2029_A": A_s,
        "p2029_a24": a24_s,
        "p2029_order": order_s,
        "p2029_random_scalars": n_random,
        "p2029_random_passed": small_random_passed,
        "p2029_edge_scalars": len(edge_ks),
        "p2029_edge_passed": small_edge_passed,
        "rfc7748_sec52_vec1_ok": rfc_vec1_ok,
        "rfc7748_sec52_vec2_ok": rfc_vec2_ok,
        "rfc7748_sec52_iter1_ok": rfc_iter1_ok,
        "rfc7748_sec52_iter1000_ok": rfc_iter1000_ok,
        "rfc7748_sec61_alice_ok": rfc_dh_alice_ok,
        "rfc7748_sec61_bob_ok": rfc_dh_bob_ok,
        "rfc7748_sec61_shared_ok": rfc_dh_shared_ok,
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
