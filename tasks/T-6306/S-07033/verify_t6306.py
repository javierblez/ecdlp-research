#!/usr/bin/env python3
"""Check the BN254 sextic-twist order, cofactor, and G2 generator."""

U = 4965661367192848881
P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
R = 21888242871839275222246405745257275088548364400416034343698204186575808495617

# EIP-197 G2 generator. Coordinates are c0 + c1 * i with i^2 = -1.
G2 = (
    (
        10857046999023057135944570762232829481370756359578518086990519993285655852781,
        11559732032986387107991004021392285783925812861821192530917403151452391805634,
    ),
    (
        8495653923123431417604973247489272438418190587263600148770280649306958101930,
        4082367875863433681332203403145435568316851327593401208105741076214120093531,
    ),
)


def bn_p(u):
    return 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1


def bn_r(u):
    return 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1


def bn_t(u):
    return 6 * u * u + 1


def fp2_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def fp2_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def fp2_mul(x, y):
    return ((x[0] * y[0] - x[1] * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P)


def fp2_inv(x):
    norm = (x[0] * x[0] + x[1] * x[1]) % P
    inv = pow(norm, -1, P)
    return ((x[0] * inv) % P, ((-x[1]) * inv) % P)


def fp2_eq(x, y):
    return x[0] % P == y[0] % P and x[1] % P == y[1] % P


def twist_b():
    # D-type sextic twist: b' = 3 / (9 + i).
    return fp2_mul((3, 0), fp2_inv((9, 1)))


B2 = None


def on_twist(pt):
    if pt is None:
        return True
    x, y = pt
    lhs = fp2_mul(y, y)
    rhs = fp2_add(fp2_mul(fp2_mul(x, x), x), B2)
    return fp2_eq(lhs, rhs)


def twist_neg(pt):
    if pt is None:
        return None
    x, y = pt
    return (x, ((-y[0]) % P, (-y[1]) % P))


def twist_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if fp2_eq(x1, x2):
        if fp2_eq(y1, y2) and not fp2_eq(y1, (0, 0)):
            lam = fp2_mul(fp2_mul((3, 0), fp2_mul(x1, x1)), fp2_inv(fp2_add(y1, y1)))
        else:
            return None
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
    return (x3, y3)


def twist_mul(pt, scalar):
    result = None
    addend = pt
    k = scalar
    while k:
        if k & 1:
            result = twist_add(result, addend)
        addend = twist_add(addend, addend)
        k >>= 1
    return result


def find_twist_point():
    # Deterministic search for an affine point on the twist.
    for a in range(1, 200):
        for b in range(0, 20):
            x = (a, b)
            rhs = fp2_add(fp2_mul(fp2_mul(x, x), x), B2)
            # Try to take a square root in F_p2 by testing candidate y from a short search
            # is too weak. Use Tonelli-style only if rhs is a square; instead scan y.
            # A direct square-root: solve y^2 = rhs.
            y = fp2_sqrt(rhs)
            if y is not None:
                pt = (x, y)
                if on_twist(pt):
                    return pt
    raise SystemExit("no twist point found")


def fp2_sqrt(a):
    # Square root in F_p2 via the formula for p = 3 mod 4 is not available (p = 3 mod 4? BN p = 3 mod 4).
    # p % 4 == 3, so square roots in F_p use a^{(p+1)/4}. For F_p2, use a^{(p^2+1?)} carefully.
    # Check residuosity with Euler: a^{(p^2-1)/2} == 1.
    if a == (0, 0):
        return (0, 0)
    exp = (P * P - 1) // 2
    if fp2_pow(a, exp) != (1, 0):
        return None
    # p^2 % 4: p is 3 mod 4, so p^2 is 1 mod 4. Use Cipolla or Tonelli in F_p2.
    return fp2_tonelli(a)


def fp2_pow(a, e):
    result = (1, 0)
    base = a
    while e:
        if e & 1:
            result = fp2_mul(result, base)
        base = fp2_mul(base, base)
        e >>= 1
    return result


def fp2_tonelli(a):
    # Tonelli-Shanks in F_p2. Group order p^2 - 1.
    q = P * P - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # Find a non-residue z.
    z = None
    for c0 in range(1, 40):
        cand = (c0, 1)
        if fp2_pow(cand, (P * P - 1) // 2) == (P - 1, 0):
            z = cand
            break
    if z is None:
        raise SystemExit("no quadratic non-residue found")
    m = s
    c = fp2_pow(z, q)
    t = fp2_pow(a, q)
    r = fp2_pow(a, (q + 1) // 2)
    while t != (1, 0):
        i = 1
        tmp = fp2_mul(t, t)
        while tmp != (1, 0):
            tmp = fp2_mul(tmp, tmp)
            i += 1
            if i >= m:
                raise SystemExit("tonelli failed")
        b = fp2_pow(c, 1 << (m - i - 1))
        r = fp2_mul(r, b)
        c = fp2_mul(b, b)
        t = fp2_mul(t, c)
        m = i
    return r


def main():
    global B2
    if bn_p(U) != P or bn_r(U) != R:
        raise SystemExit("BN254 parameters do not match the published polynomials")
    t = bn_t(U)
    cofactor = 2 * P - R
    twist_order = R * cofactor
    if twist_order != (P - 1 + t) * (P + 1 - t):
        raise SystemExit("twist order does not match (p - 1 + t)(p + 1 - t)")
    if cofactor != P + t - 1:
        raise SystemExit("cofactor is not 2p - r")
    B2 = twist_b()
    if not on_twist(G2):
        raise SystemExit("G2 generator is not on the twist")
    if twist_mul(G2, R) is not None:
        raise SystemExit("G2 generator does not have order dividing r")
    if G2 is None:
        raise SystemExit("G2 generator is infinity")
    extra = find_twist_point()
    # Clear a possible order-r component only after recording a point outside G2 if needed.
    killed = 0
    samples = [G2, extra, twist_add(G2, extra)]
    outside = False
    for pt in samples:
        if pt is None:
            continue
        if not on_twist(pt):
            raise SystemExit("sample point left the twist")
        if twist_mul(pt, twist_order) is not None:
            raise SystemExit("twist order does not annihilate a twist point")
        killed += 1
        if twist_mul(pt, R) is not None:
            outside = True
    if not outside:
        raise SystemExit("no sampled twist point lies outside the order-r subgroup")
    if killed < 2:
        raise SystemExit("too few twist points checked")
    print('{"ok": true, "g2_order": true, "cofactor": true, "twist_order": true}')


if __name__ == "__main__":
    main()
