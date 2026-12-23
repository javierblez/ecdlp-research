#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7588 j=0 RCB complete addition formulas."""
import json

CURVES = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7),
    ("bls12-381-g1", 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB, 4),
    ("pallas", 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001, 5),
    ("vesta", 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001, 5),
]

SYNTHETIC = [(7, 3), (13, 2), (19, 2), (31, 3), (37, 5), (43, 7)]


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        assert y * y % p == n
        return y
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, bb * bb % p, t * bb * bb % p, r * bb % p
    assert r * r % p == n
    return r


def cube_root(p):
    if p % 3 != 1:
        return 1
    exp = (p - 1) // 3
    g = 2
    while True:
        beta = pow(g, exp, p)
        if beta != 1:
            assert pow(beta, 3, p) == 1
            return beta
        g += 1


def sample_points(p, b, count=12):
    pts = []
    x = 2
    while len(pts) < count and x < p:
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            pts.append((x, 0, 1))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = sqrt_mod(rhs, p)
            pts.append((x, y, 1))
        x += 1
    return pts


def rcb_add(p, b, P, Q):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    X3 = ((X1 * Y2 + X2 * Y1) * (Y1 * Y2 - 3 * b * Z1 * Z2)
          - 3 * b * (Y1 * Z2 + Y2 * Z1) * (X1 * Z2 + X2 * Z1)) % p
    Y3 = (((Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2))
          + 9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)) % p
    Z3 = ((Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1)
          + 3 * X1 * X2 * (X1 * Y2 + X2 * Y1)) % p
    return (X3, Y3, Z3)


def rcb_double(p, b, P):
    X, Y, Z = P
    X3 = (2 * X * Y * (Y * Y - 9 * b * Z * Z)) % p
    Y3 = (pow(Y, 4, p) + 18 * b * Y * Y * Z * Z - 27 * b * b * pow(Z, 4, p)) % p
    Z3 = (8 * pow(Y, 3, p) * Z) % p
    return (X3, Y3, Z3)


def on_curve(p, b, P):
    X, Y, Z = P
    return (Y * Y * Z - X * X * X - b * pow(Z, 3, p)) % p == 0


def main():
    violations = 0
    points_checked = 0
    add_checks = 0
    double_checks = 0
    cm_checks = 0
    neg_checks = 0
    zero_checks = 0
    curve_cases = CURVES + [(f"synth-{p}", p, b) for p, b in SYNTHETIC]

    for name, p, b in curve_cases:
        pts = sample_points(p, b, 10)
        beta = cube_root(p)
        O = (0, 1, 0)
        for P in pts:
            points_checked += 1
            if not on_curve(p, b, P):
                violations += 1
            # zero left/right exact coordinate identity
            Y = P[1]
            scale = (Y * P[0] % p, Y * Y % p, Y * P[2] % p)
            if rcb_add(p, b, O, P) != scale:
                violations += 1
            if rcb_add(p, b, P, O) != scale:
                violations += 1
            zero_checks += 2
            # neg law
            negP = (P[0], (-P[1]) % p, P[2])
            Xn, Yn, Zn = rcb_add(p, b, P, negP)
            expY = (pow(P[1], 4, p) + 18 * b * P[1] * P[1] * P[2] * P[2]
                    - 27 * b * b * pow(P[2], 4, p)) % p
            if (Xn, Yn, Zn) != (0, expY, 0):
                violations += 1
            neg_checks += 1
            # doubling exact and curve preservation
            D = rcb_add(p, b, P, P)
            if D != rcb_double(p, b, P):
                violations += 1
            if not on_curve(p, b, D):
                violations += 1
            double_checks += 1
            # comm and cm equivariance against other sampled points
            Q = pts[(pts.index(P) + 1) % len(pts)]
            if rcb_add(p, b, P, Q) != rcb_add(p, b, Q, P):
                violations += 1
            add_checks += 1
            bP = (beta * P[0] % p, P[1], P[2])
            bQ = (beta * Q[0] % p, Q[1], Q[2])
            L = rcb_add(p, b, bP, bQ)
            R = rcb_add(p, b, P, Q)
            expL = (beta * R[0] % p, R[1], R[2])
            if L != expL:
                violations += 1
            cm_checks += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "curve_cases": len(curve_cases),
        "points_checked": points_checked,
        "zero_law_checks": zero_checks,
        "neg_law_checks": neg_checks,
        "double_law_checks": double_checks,
        "commutativity_checks": add_checks,
        "cm_equivariance_checks": cm_checks,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
