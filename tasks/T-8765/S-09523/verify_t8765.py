#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8765.

Implements RFC 7748 X448 constant-time Montgomery x-only ladder (a24 = 39081
for A = 156326 over Goldilocks prime p = 2^448 - 2^224 - 1) and independent
affine Montgomery curve arithmetic on Curve448 (v^2 = u^3 + 156326*u^2 + u).

Verifies:
  1. Curve448 primality (p, ell probable prime), basepoint G = (5, v) on curve,
     and unreduced [ell]G = O and [ell - 1]G = -G in BOTH affine Montgomery
     arithmetic and the raw (unclamped) Montgomery ladder (z_2 == 0 at ell).
  2. Official RFC 7748 Section 5.2 X448 test vector (arbitrary u), RFC 7748
     Section 5.2 basepoint u = 5 iterative vector (1 iteration and 1,000
     iterations), and RFC 7748 Section 6.2 X448 Diffie-Hellman test vectors
     (Alice pubkey, Bob pubkey, and both directions of shared secret) bit-for-bit.
  3. 50 deterministic random scalars (covering both 446-bit subgroup scalars and
     clamped 448-bit X448 scalars): 100% bit-exact match between the Montgomery
     x-only ladder and affine [k]G.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

P = (1 << 448) - (1 << 224) - 1
A = 156326
A24 = 39081
ELL = (1 << 446) - 13818066809895115352007386748515426880336692474882178609894547503885
BASE_U = 5
TRIALS = 50
SEED = 8765

# Official RFC 7748 Section 5.2 & Section 6.2 X448 test vectors
RFC_52_SCALAR_HEX = (
    "3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121700a779c"
    "984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3"
)
RFC_52_U_HEX = (
    "06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9814dc031"
    "ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086"
)
RFC_52_OUT_HEX = (
    "ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239fe14fbaad"
    "eb445fc66a01b0779d98223961111e21766282f73dd96b6f"
)
RFC_52_ITER1_HEX = (
    "3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a4d23a8cd"
    "0db897086239492caf350b51f833868b9bc2b3bca9cf4113"
)
RFC_52_ITER1000_HEX = (
    "aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4af6c67cf"
    "10d087202db88286e2b79fceea3ec353ef54faa26e219f38"
)
RFC_62_ALICE_PRIV_HEX = (
    "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf5"
    "74a9419744897391006382a6f127ab1d9ac2d8c0a598726b"
)
RFC_62_ALICE_PUB_HEX = (
    "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bb"
    "c836647241d953d40c5b12da88120d53177f80e532c41fa0"
)
RFC_62_BOB_PRIV_HEX = (
    "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120"
    "bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d"
)
RFC_62_BOB_PUB_HEX = (
    "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972"
    "fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609"
)
RFC_62_SHARED_HEX = (
    "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56"
    "fd2464c335543936521c24403085d59a449a5037514a879d"
)


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def cswap(swap, x2, x3):
    if swap:
        return x3, x2
    return x2, x3


def montgomery_ladder_raw(k, u, bits=448):
    """Unclamped, unreduced RFC 7748 Montgomery x-only ladder returning (x2, z2)."""
    x1 = u % P
    x2, z2 = 1, 0
    x3, z3 = x1, 1
    swap = 0
    for t in range(bits - 1, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        x2, x3 = cswap(swap, x2, x3)
        z2, z3 = cswap(swap, z2, z3)
        swap = kt

        A_ = (x2 + z2) % P
        AA = (A_ * A_) % P
        B_ = (x2 - z2) % P
        BB = (B_ * B_) % P
        E = (AA - BB) % P
        C = (x3 + z3) % P
        D = (x3 - z3) % P
        DA = (D * A_) % P
        CB = (C * B_) % P
        s1 = (DA + CB) % P
        s2 = (DA - CB) % P
        x3 = (s1 * s1) % P
        z3 = (x1 * (s2 * s2 % P)) % P
        x2 = (AA * BB) % P
        z2 = (E * ((AA + A24 * E) % P)) % P

    x2, x3 = cswap(swap, x2, x3)
    z2, z3 = cswap(swap, z2, z3)
    return x2, z2


def decode_scalar448(k_bytes):
    b = bytearray(k_bytes)
    b[0] &= 252
    b[55] |= 128
    return int.from_bytes(b, "little")


def x448(k_bytes, u_bytes):
    k = decode_scalar448(k_bytes)
    u = int.from_bytes(u_bytes, "little") % P
    x2, z2 = montgomery_ladder_raw(k, u, bits=448)
    out = (x2 * pow(z2, P - 2, P)) % P
    return out.to_bytes(56, "little")


# Independent affine Montgomery curve arithmetic: v^2 = u^3 + A*u^2 + u (mod P)
def on_curve_mont(pt):
    if pt is None:
        return True
    u, v = pt
    return (v * v - (pow(u, 3, P) + A * (u * u % P) + u)) % P == 0


def mont_aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def mont_aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    u1, v1 = P1
    u2, v2 = P2
    if u1 == u2:
        if (v1 + v2) % P == 0:
            return None
        num = (3 * u1 * u1 + 2 * A * u1 + 1) % P
        den = (2 * v1) % P
        lam = (num * pow(den, -1, P)) % P
    else:
        lam = ((v2 - v1) * pow((u2 - u1) % P, -1, P)) % P
    u3 = (lam * lam - A - u1 - u2) % P
    v3 = (lam * (u1 - u3) - v1) % P
    return (u3, v3)


def mont_aff_scalar_mul_unreduced(k, pt):
    """Exact unreduced MSB-first binary double-and-add on affine Montgomery curve."""
    if k == 0 or pt is None:
        return None
    R = None
    Q = pt
    for bit in bin(k)[2:]:
        R = mont_aff_add(R, R)
        if bit == "1":
            R = mont_aff_add(R, Q)
    return R


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_probable_prime(P)
    ell_prime = is_probable_prime(ELL)
    a24_ok = (4 * A24 + 2 == A)
    p_mod4_ok = (P % 4 == 3)

    # Derive exact affine basepoint G = (5, v) on Curve448
    rhs_base = (pow(BASE_U, 3, P) + A * BASE_U * BASE_U + BASE_U) % P
    v_base = pow(rhs_base, (P + 1) // 4, P)
    G = (BASE_U, v_base)
    g_on_curve = on_curve_mont(G)

    # Unreduced [ell]G = O and [ell - 1]G = -G in affine arithmetic AND raw ladder
    aff_ell_G = mont_aff_scalar_mul_unreduced(ELL, G)
    aff_ellm1_G = mont_aff_scalar_mul_unreduced(ELL - 1, G)
    aff_order_ok = (aff_ell_G is None and aff_ellm1_G == mont_aff_neg(G))

    lad_ell_x, lad_ell_z = montgomery_ladder_raw(ELL, BASE_U, bits=ELL.bit_length())
    lad_ellm1_x, lad_ellm1_z = montgomery_ladder_raw(ELL - 1, BASE_U, bits=ELL.bit_length())
    lad_order_ok = (
        lad_ell_z == 0
        and lad_ellm1_z != 0
        and (lad_ellm1_x * pow(lad_ellm1_z, -1, P)) % P == BASE_U
    )
    if not (p_prime and ell_prime and a24_ok and p_mod4_ok and g_on_curve and aff_order_ok and lad_order_ok):
        violations += 1

    # Official RFC 7748 Section 5.2 X448 test vector
    v52_got = x448(bytes.fromhex(RFC_52_SCALAR_HEX), bytes.fromhex(RFC_52_U_HEX)).hex()
    rfc52_vec1_ok = (v52_got == RFC_52_OUT_HEX)

    # Official RFC 7748 Section 5.2 iterative test vectors (1 and 1,000 iterations)
    base_bytes = BASE_U.to_bytes(56, "little")
    k_iter = base_bytes
    u_iter = base_bytes
    rfc52_iter1_ok = False
    for step in range(1, 1001):
        new_k = x448(k_iter, u_iter)
        u_iter = k_iter
        k_iter = new_k
        if step == 1:
            rfc52_iter1_ok = (k_iter.hex() == RFC_52_ITER1_HEX)
    rfc52_iter1000_ok = (k_iter.hex() == RFC_52_ITER1000_HEX)

    # Official RFC 7748 Section 6.2 X448 Diffie-Hellman test vectors (basepoint u = 5)
    alice_priv = bytes.fromhex(RFC_62_ALICE_PRIV_HEX)
    bob_priv = bytes.fromhex(RFC_62_BOB_PRIV_HEX)
    alice_pub = x448(alice_priv, base_bytes)
    bob_pub = x448(bob_priv, base_bytes)
    shared_ab = x448(alice_priv, bob_pub)
    shared_ba = x448(bob_priv, alice_pub)
    rfc62_alice_pub_ok = (alice_pub.hex() == RFC_62_ALICE_PUB_HEX)
    rfc62_bob_pub_ok = (bob_pub.hex() == RFC_62_BOB_PUB_HEX)
    rfc62_shared_ok = (
        shared_ab.hex() == RFC_62_SHARED_HEX
        and shared_ba.hex() == RFC_62_SHARED_HEX
    )

    if not (
        rfc52_vec1_ok
        and rfc52_iter1_ok
        and rfc52_iter1000_ok
        and rfc62_alice_pub_ok
        and rfc62_bob_pub_ok
        and rfc62_shared_ok
    ):
        violations += 1

    # 50 random scalars cross-check: Montgomery ladder vs affine [k]G
    # 25 random 446-bit subgroup scalars + 25 random clamped 448-bit X448 scalars
    rng = random.Random(SEED)
    subgroup_match_ok = 0
    clamped_match_ok = 0

    for i in range(TRIALS):
        if i < TRIALS // 2:
            k = rng.randrange(1, ELL)
            x2, z2 = montgomery_ladder_raw(k, BASE_U, bits=448)
            lad_u = (x2 * pow(z2, P - 2, P)) % P
            aff_pt = mont_aff_scalar_mul_unreduced(k, G)
            if aff_pt is not None and on_curve_mont(aff_pt) and lad_u == aff_pt[0]:
                subgroup_match_ok += 1
            else:
                violations += 1
        else:
            raw_bytes = rng.getrandbits(448).to_bytes(56, "little")
            k_clamped = decode_scalar448(raw_bytes)
            lad_bytes = x448(raw_bytes, base_bytes)
            lad_u = int.from_bytes(lad_bytes, "little")
            aff_pt = mont_aff_scalar_mul_unreduced(k_clamped, G)
            if aff_pt is not None and on_curve_mont(aff_pt) and lad_u == aff_pt[0]:
                clamped_match_ok += 1
            else:
                violations += 1

    total_match_ok = subgroup_match_ok + clamped_match_ok
    ok = (
        violations == 0
        and p_prime
        and ell_prime
        and a24_ok
        and g_on_curve
        and aff_order_ok
        and lad_order_ok
        and rfc52_vec1_ok
        and rfc52_iter1_ok
        and rfc52_iter1000_ok
        and rfc62_alice_pub_ok
        and rfc62_bob_pub_ok
        and rfc62_shared_ok
        and total_match_ok == TRIALS
    )

    out = {
        "task": "T-8765",
        "curve": "Curve448",
        "seed": SEED,
        "A": A,
        "a24": A24,
        "base_u": BASE_U,
        "p_bits": P.bit_length(),
        "ell_bits": ELL.bit_length(),
        "p_probable_prime_ok": p_prime,
        "ell_probable_prime_ok": ell_prime,
        "a24_formula_ok": a24_ok,
        "g_on_curve_ok": g_on_curve,
        "aff_ellG_unreduced_ok": aff_order_ok,
        "ladder_ellG_unreduced_ok": lad_order_ok,
        "rfc7748_sec52_vec1_ok": rfc52_vec1_ok,
        "rfc7748_sec52_iter1_ok": rfc52_iter1_ok,
        "rfc7748_sec52_iter1000_ok": rfc52_iter1000_ok,
        "rfc7748_sec62_alice_pub_ok": rfc62_alice_pub_ok,
        "rfc7748_sec62_bob_pub_ok": rfc62_bob_pub_ok,
        "rfc7748_sec62_shared_ok": rfc62_shared_ok,
        "random_trials": TRIALS,
        "subgroup_446b_match_ok": subgroup_match_ok,
        "clamped_448b_match_ok": clamped_match_ok,
        "total_ladder_vs_affine_ok": total_match_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8765 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
