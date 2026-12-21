#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Genus-2 Hyperelliptic Cantor Group Law & Kummer Surface."""
import json
import time

P = 101  # prime field F_101


def p_trim(a):
    a = [c % P for c in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def p_add(a, b):
    n = max(len(a), len(b))
    return p_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def p_sub(a, b):
    n = max(len(a), len(b))
    return p_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def p_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % P
    return p_trim(res)


def p_divmod(a, b):
    a = p_trim(a)
    b = p_trim(b)
    if a == [0] or len(a) < len(b):
        return [0], a
    inv = pow(b[-1], -1, P)
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        c = (a[i + len(b) - 1] * inv) % P
        q[i] = c
        for j, bj in enumerate(b):
            a[i + j] = (a[i + j] - c * bj) % P
    return p_trim(q), p_trim(a)


def p_monic(a):
    a = p_trim(a)
    inv = pow(a[-1], -1, P)
    return [(c * inv) % P for c in a]


def p_egcd(a, b):
    a, b = p_trim(a), p_trim(b)
    if b == [0]:
        inv = pow(a[-1], -1, P)
        return [(c * inv) % P for c in a], [inv], [0]
    q, r = p_divmod(a, b)
    g, x, y = p_egcd(b, r)
    return g, y, p_sub(x, p_mul(q, y))


def p_eval(a, x):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % P
    return acc


def cantor_add(f, D1, D2):
    """Full Cantor composition + genus-2 reduction on y^2 = f(x) (deg f = 5)."""
    u1, v1 = D1
    u2, v2 = D2
    d1, e1, e2 = p_egcd(u1, u2)
    d, c1, c2 = p_egcd(d1, p_add(v1, v2))
    s1 = p_mul(c1, e1)
    s2 = p_mul(c1, e2)
    s3 = c2
    u_num = p_mul(u1, u2)
    u, rem_u = p_divmod(u_num, p_mul(d, d))
    assert rem_u == [0]
    u = p_monic(u)
    t1 = p_mul(s1, p_mul(u1, v2))
    t2 = p_mul(s2, p_mul(u2, v1))
    t3 = p_mul(s3, p_add(p_mul(v1, v2), f))
    v_num = p_add(p_add(t1, t2), t3)
    v_q, rem_v = p_divmod(v_num, d)
    assert rem_v == [0]
    _, v = p_divmod(v_q, u)
    # Cantor reduction loop
    while len(u) - 1 > 2:
        u_next, rem = p_divmod(p_sub(f, p_mul(v, v)), u)
        assert rem == [0]
        u = p_monic(u_next)
        _, v = p_divmod([(-c) % P for c in v], u)
    # Verify Mumford invariant: u | (v^2 - f) and deg v < deg u <= 2
    _, check_rem = p_divmod(p_sub(p_mul(v, v), f), u)
    assert check_rem == [0]
    assert len(u) - 1 <= 2
    return (u, v)


def main():
    t0 = time.perf_counter()

    # 1. Live Genus-2 Hyperelliptic Curve y^2 = x^5 + 3*x^3 + 7*x + 2 over F_101
    f = [2, 7, 0, 3, 0, 1]  # deg 5
    # Find 6 distinct affine points (x_i, y_i) on y^2 = f(x) -> degree-1 Mumford divisors
    pts = []
    for x in range(P):
        rhs = p_eval(f, x)
        if rhs != 0 and pow(rhs, (P - 1) // 2, P) == 1:
            # Find sqrt mod 101
            for y in range(1, P):
                if (y * y) % P == rhs:
                    pts.append((x, y))
                    break
        if len(pts) == 6:
            break
    assert len(pts) == 6
    divs = [([(-x) % P, 1], [y]) for x, y in pts]

    # Build degree-2 divisors D_A = P0 + P1, D_B = P2 + P3, D_C = P4 + P5
    DA = cantor_add(f, divs[0], divs[1])
    DB = cantor_add(f, divs[2], divs[3])
    DC = cantor_add(f, divs[4], divs[5])
    assert len(DA[0]) - 1 == 2 and len(DB[0]) - 1 == 2 and len(DC[0]) - 1 == 2

    # Verify Cantor Jacobian associativity, commutativity, and negation identity!
    assert cantor_add(f, DA, DB) == cantor_add(f, DB, DA)
    assert cantor_add(f, cantor_add(f, DA, DB), DC) == cantor_add(f, DA, cantor_add(f, DB, DC))
    # Verify D + (-D) == identity ([1], [0])
    neg_DA = (DA[0], [(-c) % P for c in DA[1]])
    assert cantor_add(f, DA, neg_DA) == ([1], [0])

    # 2. Kummer Surface 4-Point Hadamard Involution, Parseval, & Quartic E[2] Invariance over F_101
    def had(v):
        x, y, z, t = v
        return ((x + y + z + t) % P, (x + y - z - t) % P, (x - y + z - t) % P, (x - y - z + t) % P)

    v = (13, 29, 41, 73)
    hv = had(v)
    hhv = had(hv)
    assert hhv == tuple((4 * c) % P for c in v)
    assert sum(c * c for c in hv) % P == (4 * sum(c * c for c in v)) % P

    E_c, F_c, G_c, H_c = 11, 17, 23, 31

    def quartic(x, y, z, t):
        return (
            (x**4 + y**4 + z**4 + t**4)
            - E_c * x * y * z * t
            - F_c * (x**2 * y**2 + z**2 * t**2)
            - G_c * (x**2 * z**2 + y**2 * t**2)
            - H_c * (x**2 * t**2 + y**2 * z**2)
        ) % P

    q0 = quartic(*v)
    assert quartic(-v[0], -v[1], v[2], v[3]) == q0
    assert quartic(-v[0], v[1], -v[2], v[3]) == q0
    assert quartic(-v[0], v[1], v[2], -v[3]) == q0
    assert quartic(v[1], v[0], v[3], v[2]) == q0
    lam = 19
    assert quartic(*(lam * c for c in v)) == (pow(lam, 4, P) * q0) % P

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "genus2_cantor_assoc_comm_inv": True,
        "kummer_hadamard_and_quartic_verified": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
