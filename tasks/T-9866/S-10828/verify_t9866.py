"""Deterministic pure-stdlib finite-field verification of ECDLP.R988.H2
for the a = 0 RCB-2016 addition (namespace ECDLP.R988 definitions).

For arbitrary projective triples over F_p, checks:
  1. exact coordinatewise commutativity: rcb(P2, P1) = rcb(P1, P2)
  2. neutral-element action: rcb(P, (0,1,0)) = (Y1*X1, Y1*Y1, Y1*Z1)
  3. projective negation-equivariance: rcb(-P1, -P2) = (-X3, Y3, -Z3)
  4. exact inverse cancellation: rcbX(P, -P) = 0 and rcbZ(P, -P) = 0
where -P = (-X, Y, -Z).

Curves: secp256k1 (p = 2^256 - 2^32 - 977, b = 7) and the small
prime-order j = 0 CM curve p = 1009, b = 11 (order 967).
"""
import json
import random


def rcb_coords(p, b, X1, Y1, Z1, X2, Y2, Z2):
    t3 = (X1 * Y2 + Y1 * X2) % p
    t5 = (Y1 * Z2 + Z1 * Y2) % p
    A = (Y1 * Y2 - 3 * b * (Z1 * Z2)) % p
    D = (3 * b * (X1 * Z2 + Z1 * X2)) % p
    X3 = (t3 * A - t5 * D) % p
    B = (Y1 * Y2 + 3 * b * (Z1 * Z2)) % p
    C = (3 * (X1 * X2)) % p
    Y3 = (A * B + C * D) % p
    Z3 = (t5 * B + t3 * C) % p
    return (X3, Y3, Z3)


def rcb(p, b, P, Q):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    return rcb_coords(p, b, X1, Y1, Z1, X2, Y2, Z2)


def neg(P, p):
    return ((-P[0]) % p, P[1], (-P[2]) % p)


def check_pair(p, b, P1, P2):
    """Check the four H2 laws for the projective triples P1, P2."""
    bad = 0
    # 1. commutativity
    if rcb(p, b, P2, P1) != rcb(p, b, P1, P2):
        bad += 1
    # 2. neutral element
    n = rcb(p, b, P1, (0, 1, 0))
    exp = (P1[1] * P1[0] % p, P1[1] * P1[1] % p, P1[1] * P1[2] % p)
    if n != exp:
        bad += 1
    # 3. negation equivariance
    r3 = rcb(p, b, neg(P1, p), neg(P2, p))
    base = rcb(p, b, P1, P2)
    exp3 = ((-base[0]) % p, base[1], (-base[2]) % p)
    if r3 != exp3:
        bad += 1
    # 4. inverse cancellation: rcb(P1, -P1) has X = 0 and Z = 0
    inv = rcb(p, b, P1, neg(P1, p))
    if inv[0] != 0 or inv[2] != 0:
        bad += 1
    return bad


def is_probable_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def curve_order(p, b):
    total = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            total += 1
        else:
            if pow(rhs, (p - 1) // 2, p) == 1:
                total += 2
    return total


def check_triples(p, b, seed, trials):
    rng = random.Random(seed)
    bad = 0
    for _ in range(trials):
        X1, Y1, Z1, X2, Y2, Z2 = [rng.randrange(p) for _ in range(6)]
        bad += check_pair(p, b, (X1, Y1, Z1), (X2, Y2, Z2))
    return {"random_checks": trials * 4, "random_bad": bad}


def secp256k1_points():
    p = 2 ** 256 - 2 ** 32 - 977
    b = 7
    G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
         0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
    pts = [(G[0], G[1], 1)]
    for _ in range(3):
        x1, y1, _ = pts[-1]
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
        x3 = (lam * lam - 2 * x1) % p
        y3 = (lam * (x1 - x3) - y1) % p
        pts.append((x3, y3, 1))
    return p, b, pts


def small_curve_points(p, b):
    pts = []
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            pts.append((x, 0, 1))
        else:
            y = next((yy for yy in range(p) if (yy * yy - rhs) % p == 0), None)
            if y is not None:
                pts.append((x, y, 1))
    return pts


def run():
    rows = []
    # secp256k1
    p, b, pts = secp256k1_points()
    res = check_triples(p, b, 9866, 120)
    for i in range(len(pts) - 1):
        res["random_bad"] += check_pair(p, b, pts[i], pts[i + 1])
    rows.append({"label": "secp256k1", "p_bits": p.bit_length(), "b": b,
                  "generator": True, **res})
    # small prime-order j = 0 CM curve p = 1009, b = 11
    p2, b2 = 1009, 11
    assert is_probable_prime(p2) and p2 % 3 == 1
    order = curve_order(p2, b2)
    res2 = check_triples(p2, b2, 1009, 120)
    pts2 = small_curve_points(p2, b2)
    on_curve_bad = 0
    on_curve_checks = 0
    for i in range(len(pts2) - 1):
        on_curve_bad += check_pair(p2, b2, pts2[i], pts2[i + 1])
        on_curve_checks += 4
    rows.append({"label": "prime-order j=0 CM p=1009 b=11", "p_bits": p2.bit_length(),
                  "b": b2, "curve_order": order, "points": len(pts2),
                  "on_curve_checks": on_curve_checks, "on_curve_bad": on_curve_bad,
                  **res2})
    total_bad = sum(r.get("random_bad", 0) for r in rows) + \
        sum(r.get("on_curve_bad", 0) for r in rows if "on_curve_bad" in r)
    ok = (total_bad == 0) and rows[1]["curve_order"] == 967
    out = {"ok": bool(ok), "violations": total_bad,
           "checks": sum(r.get("random_checks", 0) for r in rows) +
                      sum(r.get("on_curve_checks", 0) for r in rows if "on_curve_checks" in r),
           "curves": rows}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    run()
