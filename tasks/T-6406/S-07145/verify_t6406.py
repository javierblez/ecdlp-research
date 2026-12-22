#!/usr/bin/env python3
"""Check 50 Jacobian additions against affine addition on secp256k1 and BLS12-381."""

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

BLS_P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
BLS_B = 4
BLS_G = (
    0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
    0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1,
)


def inv(a, p):
    return pow(a % p, -1, p)


def add(p1, p2, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if p1 == p2:
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, point, p):
    result = None
    addend = point
    while k:
        if k & 1:
            result = add(result, addend, p)
        addend = add(addend, addend, p)
        k >>= 1
    return result


def jac_add(U1, S1, U2, S2, p):
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    X3 = (R * R - H * H * H - 2 * H * H * U1) % p
    Y3 = (R * (H * H * U1 - X3) - S1 * H * H * H) % p
    return X3, Y3, H


def check_add(p1, p2, z, p, b):
    U1 = (p1[0] * z * z) % p
    S1 = (p1[1] * z * z * z) % p
    U2 = (p2[0] * z * z) % p
    S2 = (p2[1] * z * z * z) % p
    B = (b * pow(z, 6, p)) % p
    if (S1 * S1 - (U1 * U1 * U1 + B)) % p != 0:
        raise SystemExit("first lifted point is off the curve")
    if (S2 * S2 - (U2 * U2 * U2 + B)) % p != 0:
        raise SystemExit("second lifted point is off the curve")
    X3, Y3, H = jac_add(U1, S1, U2, S2, p)
    if H == 0:
        raise SystemExit("addition used equal lifted abscissae")
    if (Y3 * Y3 - (X3 * X3 * X3 + B * pow(H, 6, p))) % p != 0:
        raise SystemExit("Jacobian sum is off the curve")
    x3 = (X3 * inv(H * H * z * z, p)) % p
    y3 = (Y3 * inv(H * H * H * z * z * z, p)) % p
    affine = add(p1, p2, p)
    if affine is None or (x3, y3) != affine:
        raise SystemExit("Jacobian addition does not match affine addition")


def run_curve(p, b, generator, seed, count):
    checked = 0
    k = seed
    while checked < count:
        p1 = mul(k, generator, p)
        p2 = mul(k + 2, generator, p)
        if p1 is None or p2 is None or p1[0] == p2[0]:
            k += 1
            continue
        z = 2 + (k * 11) % (p - 3)
        check_add(p1, p2, z, p, b)
        checked += 1
        k += 1
    return checked


def main():
    n1 = run_curve(SECP_P, SECP_B, SECP_G, 17, 25)
    n2 = run_curve(BLS_P, BLS_B, BLS_G, 19, 25)
    if n1 + n2 != 50:
        raise SystemExit("expected 50 additions")
    print('{"ok": true, "checked": 50, "secp256k1": 25, "bls12_381": 25}')


if __name__ == "__main__":
    main()
