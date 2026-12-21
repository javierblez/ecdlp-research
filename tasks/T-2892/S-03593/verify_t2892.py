#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for Montgomery-Edwards birational equivalence & x-only ladder."""
import json
import time


def mont_points(A, B, p):
    pts = []
    for x in range(p):
        rhs = ((x * x * x + A * x * x + x) * pow(B, -1, p)) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            for y in range(1, p):
                if (y * y) % p == rhs:
                    pts.append((x, y))
    return pts


def mont_dbl_x(A, B, x, y, p):
    m = ((3 * x * x + 2 * A * x + 1) * pow(2 * B * y, -1, p)) % p
    return (B * m * m - A - 2 * x) % p


def mont_chord_x(A, B, x1, y1, x2, y2, p):
    m = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    return (B * m * m - A - x1 - x2) % p


def mont_xdbl(A, X, Z, p):
    u = pow(X + Z, 2, p)
    v = pow(X - Z, 2, p)
    diff = (u - v) % p
    a24 = ((A + 2) * pow(4, -1, p)) % p
    return (u * v) % p, (diff * (v + a24 * diff)) % p


def mont_xadd(XP, ZP, XQ, ZQ, Xd, Zd, p):
    u = ((XP - ZP) * (XQ + ZQ)) % p
    v = ((XP + ZP) * (XQ - ZQ)) % p
    return (Zd * pow(u + v, 2, p)) % p, (Xd * pow(u - v, 2, p)) % p


def main():
    t0 = time.monotonic()
    # Includes Curve25519-style A=486662 mod p and small Montgomery curves
    cases = [
        (486662, 1, 101),
        (6, 1, 43),
        (5, 2, 59),
        (3, 1, 71),
        (7, 3, 83),
    ]
    birat_ok = 0
    xdbl_ok = 0
    xadd_ok = 0

    for A, B, p in cases:
        A %= p
        B %= p
        assert (A * A - 4) % p != 0 and B != 0
        a = ((A + 2) * pow(B, -1, p)) % p
        d = ((A - 2) * pow(B, -1, p)) % p
        pts = mont_points(A, B, p)
        for x, y in pts:
            if y != 0 and (x + 1) % p != 0:
                u = (x * pow(y, -1, p)) % p
                v = ((x - 1) * pow(x + 1, -1, p)) % p
                assert (a * u * u + v * v) % p == (1 + d * u * u * v * v) % p
                if x != 0:
                    x_back = ((1 + v) * pow(1 - v, -1, p)) % p
                    y_back = ((1 + v) * pow((1 - v) * u, -1, p)) % p
                    assert (x_back, y_back) == (x, y)
                    birat_ok += 1
            if y != 0:
                dx_aff = mont_dbl_x(A, B, x, y, p)
                X2, Z2 = mont_xdbl(A, (3 * x) % p, 3 % p, p)
                assert Z2 != 0
                assert (X2 * pow(Z2, -1, p)) % p == dx_aff
                xdbl_ok += 1

        # Test differential addition identity & projective xADD across pairs
        sample = pts[: min(len(pts), 40)]
        for x1, y1 in sample:
            for x2, y2 in sample:
                if (x1 - x2) % p == 0:
                    continue
                xp = mont_chord_x(A, B, x1, y1, x2, y2, p)
                xm = mont_chord_x(A, B, x1, y1, x2, (-y2) % p, p)
                rhs = pow((x1 * x2 - 1) * pow(x1 - x2, -1, p), 2, p)
                assert (xp * xm) % p == rhs
                if xm != 0:
                    X3, Z3 = mont_xadd((2 * x1) % p, 2 % p, (3 * x2) % p, 3 % p, (5 * xm) % p, 5 % p, p)
                    assert Z3 != 0
                    assert (X3 * pow(Z3, -1, p)) % p == xp
                    xadd_ok += 1

    # Also spot-check Curve25519 (p = 2^255 - 19, A = 486662, B = 1, basepoint x=9)
    p255 = (1 << 255) - 19
    A255 = 486662
    x9 = 9
    rhs9 = (pow(x9, 3, p255) + A255 * x9 * x9 + x9) % p255
    y9 = pow(rhs9, (p255 + 3) // 8, p255)
    if (y9 * y9) % p255 != rhs9:
        y9 = (y9 * pow(2, (p255 - 1) // 4, p255)) % p255
    assert (y9 * y9) % p255 == rhs9
    X2, Z2 = mont_xdbl(A255, x9, 1, p255)
    assert (X2 * pow(Z2, -1, p255)) % p255 == mont_dbl_x(A255, 1, x9, y9, p255)

    out = {
        "ok": True,
        "curves_verified": len(cases),
        "birational_points_ok": birat_ok,
        "xdbl_checks_ok": xdbl_ok,
        "xadd_checks_ok": xadd_ok,
        "curve25519_basepoint_xdbl_ok": True,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()
