#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8027 (J0-PointCompress.1):
p == 3 (mod 4) decompression, twist detection, SEC 1 parity selection,
Euler disjointness / -1 non-square, and j = 0 CM parity invariance.

Tests:
  1. Exhaustive verification over 8 primes p == 7 (mod 12) (so p == 3 mod 4
     and F_p contains nontrivial cube roots of unity beta):
     - Euler disjointness: no a in F_p has p | (a^(2m+1)-1) and p | (a^(2m+1)+1);
     - -1 is never a square in F_p;
     - p3mod4_sqrt_qr & p3mod4_sqrt_nqr on every x in F_p for y^2 = x^3 + b;
     - SEC 1 compress/decompress round-trip and exact opposite parity of y, -y;
     - j = 0 CM orbit {(x, y), (beta*x, y), (beta^2*x, y)} RHS & parity invariance.
  2. Live 256-bit secp256k1 (b = 7) and 381-bit BLS12-381 G1 (b = 4):
     - SEC 1 compressed round-trips on 50 deterministic multiples [k]G;
     - Genuine unreduced [r]G = O check (no k %= r);
     - Twist detection on 50 deterministic non-curve x-coordinates where
       (rhs^((p+1)//4))^2 == -rhs mod p;
     - CM orbit (beta*x, y) and (beta^2*x, y) curve & parity invariance on all 50 points.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No ECDLP complexity claims.
"""
import json
import time

# secp256k1 parameters (inline)
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

# BLS12-381 G1 parameters (inline)
BLS_P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
BLS_B = 4
BLS_R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
BLS_GX = 0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB
BLS_GY = 0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1
BLS_BETA = 0x1A0111EA397FE699EC02408663D4DE85AA0D857D89759AD4897D29650FB85F9B409427EB4F49FFFD8BFD00000000AAAC


def ec_add(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, p):
    """Unreduced binary ladder (never performs k %= r)."""
    res = None
    base = P
    while k > 0:
        if k & 1:
            res = ec_add(res, base, p)
        base = ec_add(base, base, p)
        k >>= 1
    return res


def sec1_compress(x, y):
    return (0x02 | (y & 1), x)


def sec1_decompress_p3mod4(prefix, x, b, p):
    """Decompress using y = rhs^((p+1)//4) mod p; returns (status, y)."""
    rhs = (pow(x, 3, p) + b) % p
    cand = pow(rhs, (p + 1) >> 2, p)
    sq = (cand * cand) % p
    if sq == rhs:
        bit = prefix & 1
        y = cand if (cand & 1) == bit else (p - cand) % p
        return ("curve", y)
    elif sq == (-rhs) % p:
        return ("twist", cand)
    return ("error", cand)


def find_cube_root(p):
    assert p % 3 == 1
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and pow(beta, 3, p) == 1:
            return beta
    raise AssertionError("no cube root")


def main():
    t0 = time.perf_counter()
    violations = 0

    small_primes = [7, 19, 31, 43, 67, 79, 103, 127]
    euler_disjoint_checks = 0
    neg_one_nonsquare_checks = 0
    small_qr_checks = 0
    small_nqr_twist_checks = 0
    small_sec1_roundtrips = 0
    small_cm_orbit_checks = 0

    for p in small_primes:
        assert p % 12 == 7 and p % 4 == 3
        m = (p - 3) // 4
        beta = find_cube_root(p)
        if (beta * beta + beta + 1) % p != 0:
            violations += 1

        # 1. -1 is never a square & Euler divisibility disjointness
        for y in range(p):
            if (y * y) % p == p - 1:
                violations += 1
            neg_one_nonsquare_checks += 1
            e = pow(y, 2 * m + 1, p)
            if (e - 1) % p == 0 and (e + 1) % p == 0:
                violations += 1
            euler_disjoint_checks += 1

        # 2. Exhaustive curve/twist decompression, SEC 1 parity, and CM invariance
        for b in [1, 2, 4, 7]:
            b_mod = b % p
            if b_mod == 0:
                continue
            for x in range(p):
                rhs = (pow(x, 3, p) + b_mod) % p
                e = pow(rhs, 2 * m + 1, p)
                cand = pow(rhs, m + 1, p)
                if rhs == 0:
                    if cand != 0:
                        violations += 1
                    small_qr_checks += 1
                elif e == 1:
                    if (cand * cand) % p != rhs:
                        violations += 1
                    small_qr_checks += 1
                    # Opposite parity of y and -y + SEC 1 round-trip
                    for y in (cand, p - cand):
                        if (y & 1) + ((p - y) & 1) != 1:
                            violations += 1
                        prefix, xc = sec1_compress(x, y)
                        status, yd = sec1_decompress_p3mod4(prefix, xc, b_mod, p)
                        if status != "curve" or yd != y:
                            violations += 1
                        small_sec1_roundtrips += 1
                        # CM orbit RHS & parity invariance
                        x1 = (beta * x) % p
                        x2 = (beta * x1) % p
                        for x_cm in (x1, x2):
                            if (pow(x_cm, 3, p) + b_mod) % p != (y * y) % p:
                                violations += 1
                            st_cm, y_cm = sec1_decompress_p3mod4(prefix, x_cm, b_mod, p)
                            if st_cm != "curve" or y_cm != y or (y_cm & 1) != (y & 1):
                                violations += 1
                            small_cm_orbit_checks += 1
                elif e == p - 1:
                    if (cand * cand) % p != (-rhs) % p:
                        violations += 1
                    st_tw, _ = sec1_decompress_p3mod4(0x02, x, b_mod, p)
                    if st_tw != "twist":
                        violations += 1
                    small_nqr_twist_checks += 1
                else:
                    violations += 1

    # 3. Named curves: secp256k1 & BLS12-381 G1
    named_specs = [
        ("secp256k1", SECP_P, SECP_B, SECP_R, (SECP_GX, SECP_GY), SECP_BETA),
        ("bls12_381", BLS_P, BLS_B, BLS_R, (BLS_GX, BLS_GY), BLS_BETA),
    ]
    named_roundtrips = 0
    named_twist_detections = 0
    named_cm_checks = 0
    named_order_checks = 0

    for name, p, b, r, G, beta in named_specs:
        if p % 4 != 3 or p % 12 != 7:
            violations += 1
        if (beta * beta + beta + 1) % p != 0 or pow(beta, 3, p) != 1:
            violations += 1
        if (G[1] * G[1] - (pow(G[0], 3, p) + b)) % p != 0:
            violations += 1
        # Genuine unreduced [r]G = O and [r-1]G = -G
        if ec_mul_unreduced(r, G, p) is not None:
            violations += 1
        negG = (G[0], (p - G[1]) % p)
        if ec_mul_unreduced(r - 1, G, p) != negG:
            violations += 1
        named_order_checks += 1

        # 50 multiples [k]G: SEC 1 round-trip + CM orbit invariance
        P = G
        for k in range(1, 51):
            x, y = P
            prefix, xc = sec1_compress(x, y)
            st, yd = sec1_decompress_p3mod4(prefix, xc, b, p)
            if st != "curve" or yd != y:
                violations += 1
            if (y & 1) + ((p - y) & 1) != 1:
                violations += 1
            named_roundtrips += 1
            for bx in ((beta * x) % p, (beta * beta * x) % p):
                st_cm, y_cm = sec1_decompress_p3mod4(prefix, bx, b, p)
                if st_cm != "curve" or y_cm != y:
                    violations += 1
                named_cm_checks += 1
            P = ec_add(P, G, p)

        # 50 deterministic twist coordinates
        found_twists = 0
        xcand = 1
        while found_twists < 50:
            rhs = (pow(xcand, 3, p) + b) % p
            if rhs != 0:
                st, cand = sec1_decompress_p3mod4(0x02, xcand, b, p)
                if st == "twist":
                    if (cand * cand) % p != (-rhs) % p:
                        violations += 1
                    found_twists += 1
                    named_twist_detections += 1
            xcand += 1

    elapsed = time.perf_counter() - t0
    res = {
        "euler_disjoint_checks": euler_disjoint_checks,
        "named_cm_orbit_checks": named_cm_checks,
        "named_order_checks_unreduced": named_order_checks,
        "named_sec1_roundtrips": named_roundtrips,
        "named_twist_detections": named_twist_detections,
        "neg_one_nonsquare_checks": neg_one_nonsquare_checks,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": violations == 0,
        "small_cm_orbit_checks": small_cm_orbit_checks,
        "small_nqr_twist_checks": small_nqr_twist_checks,
        "small_primes_checked": len(small_primes),
        "small_qr_checks": small_qr_checks,
        "small_sec1_roundtrips": small_sec1_roundtrips,
        "task": "T-8027",
        "violations": violations,
    }
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8027 J0-PointCompress.1: small_primes={len(small_primes)}, "
        f"qr={small_qr_checks}, twist={small_nqr_twist_checks}, "
        f"sec1={small_sec1_roundtrips}, cm={small_cm_orbit_checks}, "
        f"named_sec1={named_roundtrips}, named_twist={named_twist_detections}, "
        f"named_cm={named_cm_checks}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
