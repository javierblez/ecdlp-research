#!/usr/bin/env python3
"""Pure-stdlib verifier for T-8245 / ECDLP.R394J0.H1.

Verifies:
  * primality (deterministic Miller-Rabin bases below 2^64, 20 bases up to 256 bits)
  * Cornacchia representations p = a^2 + 3 b^2, hence 4p = t^2 + 3 y^2
  * the H1 integer identity and parity lock 2 | (t - y)
  * all six sextic-twist orders on p = 1000033 by exact character-sum point counts
  * all six sextic-twist orders on secp256k1 by CM trace decomposition plus
    unreduced scalar-multiplication annihilation tests on every twist
"""

import json
import math
import time

MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
            31, 37, 41, 43, 47, 53, 59, 61, 67, 71]


def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR_BASES:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        raise ValueError("not a quadratic residue")
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
            if i == m:
                raise ValueError("Tonelli-Shanks failed")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def cornacchia_3(p):
    """Return a, b > 0 with p = a^2 + 3 b^2 for prime p == 1 (mod 3)."""
    r = tonelli_shanks((p - 3) % p, p)
    for rr in (r, (-r) % p):
        u, v = p, rr
        while v * v > p:
            u, v = v, u % v
        rem = p - v * v
        if rem >= 0 and rem % 3 == 0:
            b = math.isqrt(rem // 3)
            if b * b == rem // 3:
                return v, b
    raise ValueError("Cornacchia failed")


def sixth_class_generator(p):
    """Smallest d whose class generates F_p^* / (F_p^*)^6 (p == 1 mod 6)."""
    if (p - 1) % 6 != 0:
        raise ValueError("p != 1 mod 6")
    d = 2
    while True:
        if (pow(d, (p - 1) // 2, p) == p - 1 and
                pow(d, (p - 1) // 3, p) != 1):
            return d
        d += 1


def candidate_traces(p):
    a, b = cornacchia_3(p)
    # 4p = (2a)^2 + 3 (2b)^2 = (a + 3b)^2 + 3 (a - b)^2
    t0, y0 = 2 * a, 2 * b
    traces = [
        t0, -t0,
        (t0 + 3 * y0) // 2, -(t0 + 3 * y0) // 2,
        (t0 - 3 * y0) // 2, -(t0 - 3 * y0) // 2,
    ]
    return a, b, t0, y0, traces


def check_h1_integer_identities(p, a, b):
    cases = [(2 * a, 2 * b), (a + 3 * b, a - b)]
    checks = []
    for t, y in cases:
        norm_ok = (4 * p == t * t + 3 * y * y)
        moment_ok = (4 * (t * t + t * t) +
                     2 * ((t + 3 * y) ** 2 + (t - 3 * y) ** 2) == 48 * p)
        parity_ok = ((t - y) % 2 == 0)
        if not (norm_ok and moment_ok and parity_ok):
            raise AssertionError("H1 integer identity failed")
        checks.append({"t": t, "y": y, "norm_ok": norm_ok,
                       "moment_ok": moment_ok, "parity_ok": parity_ok})
    return checks


def count_points_small(p, twists):
    qr = bytearray(p)
    half = (p + 1) // 2
    for i in range(1, half):
        qr[(i * i) % p] = 1
    counts = []
    for b in twists:
        char_sum = 0
        for x in range(p):
            rhs = (x * x % p * x + b) % p
            if qr[rhs]:
                char_sum += 1
            elif rhs != 0:
                char_sum -= 1
        counts.append(p + 1 + char_sum)
    return counts


def jdbl(P, p):
    X, Y, Z = P
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = X * X % p
    B = Y * Y % p
    C = B * B % p
    D = (2 * ((X + B) * (X + B) % p - A - C)) % p
    E = 3 * A % p
    F = E * E % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jadd(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1Z1 = Z1 * Z1 % p
    Z2Z2 = Z2 * Z2 % p
    U1 = X1 * Z2Z2 % p
    U2 = X2 * Z1Z1 % p
    S1 = Y1 * Z2 % p * Z2Z2 % p
    S2 = Y2 * Z1 % p * Z1Z1 % p
    H = (U2 - U1) % p
    r = (2 * (S2 - S1)) % p
    if H == 0:
        if r == 0:
            return jdbl(P, p)
        return (0, 1, 0)
    I = (2 * H) * (2 * H) % p
    J = H * I % p
    V = U1 * I % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * S1 * J) % p
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) % p) * H % p
    return (X3, Y3, Z3)


def jmul(k, P, p):
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = jadd(R, Q, p)
        Q = jdbl(Q, p)
        k >>= 1
    return R


def find_points(b, p, npts=2):
    pts = []
    x = 0
    while len(pts) < npts:
        rhs = (x * x % p * x + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y * y % p == rhs:
                pts.append((x % p, y, 1))
        x += 1
    return pts


def self_test_jacobian():
    p = 1000003
    b = 2
    P = find_points(b, p, 1)[0]
    Q = find_points(b, p, 1)[0]
    # affine helpers
    def inv(a):
        return pow(a, p - 2, p)

    def add_aff(A, B):
        if A is None:
            return B
        if B is None:
            return A
        x1, y1 = A
        x2, y2 = B
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if A == B:
            lam = (3 * x1 * x1 % p) * inv(2 * y1 % p) % p
        else:
            lam = (y2 - y1) * inv((x2 - x1) % p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul_aff(k, A):
        R = None
        Q2 = A
        while k:
            if k & 1:
                R = add_aff(R, Q2)
            Q2 = add_aff(Q2, Q2)
            k >>= 1
        return R

    def jac_to_aff(Pj):
        X, Y, Z = Pj
        if Z == 0:
            return None
        zi = inv(Z)
        zi2 = zi * zi % p
        return (X * zi2 % p, Y * zi2 % p * zi % p)

    Pj = (P[0], P[1], 1)
    for k in (2, 3, 5, 17, 12345):
        if jac_to_aff(jmul(k, Pj, p)) != mul_aff(k, (P[0], P[1])):
            raise AssertionError("Jacobian self-test failed")


def verify_small_prime():
    p = 1000033
    assert is_prime(p) and p % 6 == 1
    a, b, t0, y0, cands = candidate_traces(p)
    h1_checks = check_h1_integer_identities(p, a, b)
    d = sixth_class_generator(p)
    twists = []
    cur = 1
    for _ in range(6):
        twists.append(cur)
        cur = cur * d % p
    counts = count_points_small(p, twists)
    traces = [p + 1 - n for n in counts]
    if sorted(traces) != sorted(cands):
        raise AssertionError("small-prime trace multiset mismatch")
    sum_orders = sum(counts)
    sum_sq = sum(t * t for t in traces)
    if sum_orders != 6 * (p + 1):
        raise AssertionError("small-prime order-sum mismatch")
    if sum_sq != 12 * p:
        raise AssertionError("small-prime squared-trace mismatch")
    return {
        "p": p, "prime": True, "p_mod_6": p % 6,
        "cornacchia": [a, b], "plet": "a^2+3*b^2",
        "sixth_class_generator": d,
        "twist_parameters": twists,
        "orders": counts,
        "traces": traces,
        "candidate_traces": cands,
        "sum_orders": sum_orders,
        "expected_sum_orders": 6 * (p + 1),
        "squared_trace_sum": sum_sq,
        "expected_squared_trace_sum": 12 * p,
        "h1_integer_checks": h1_checks,
    }


def verify_secp256k1():
    p = 2 ** 256 - 2 ** 32 - 977
    base_b = 7
    expected_n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    assert is_prime(p) and p % 6 == 1
    a, b, t0, y0, cands = candidate_traces(p)
    if len(set(cands)) != 6:
        raise AssertionError("expected six distinct secp256k1 CM traces")
    h1_checks = check_h1_integer_identities(p, a, b)
    d = sixth_class_generator(p)
    twists = []
    cur = base_b
    for _ in range(6):
        twists.append(cur)
        cur = cur * d % p
    cand_orders = [p + 1 - t for t in cands]
    traces = []
    orders = []
    for idx, b_tw in enumerate(twists):
        pts = find_points(b_tw, p, 3)
        possible = None
        for tr in cands:
            N = p + 1 - tr
            ok = True
            for P in pts:
                R = jmul(N, P, p)
                if R[2] != 0:
                    ok = False
                    break
            if ok:
                if possible is None:
                    possible = tr
                elif possible != tr:
                    raise AssertionError("multiple candidate traces fit a twist")
        if possible is None:
            raise AssertionError("no candidate trace fit twist %d" % idx)
        traces.append(possible)
        orders.append(p + 1 - possible)
    if traces[0] != p + 1 - expected_n:
        raise AssertionError("base secp256k1 trace disagrees with known order")
    if sorted(traces) != sorted(cands):
        raise AssertionError("secp256k1 trace multiset mismatch")
    sum_orders = sum(orders)
    sum_sq = sum(t * t for t in traces)
    if sum_orders != 6 * (p + 1):
        raise AssertionError("secp256k1 order-sum mismatch")
    if sum_sq != 12 * p:
        raise AssertionError("secp256k1 squared-trace mismatch")
    return {
        "p_hex": hex(p), "p_bits": p.bit_length(), "prime": True,
        "p_mod_6": p % 6,
        "cornacchia": [a, b],
        "sixth_class_generator": d,
        "twist_parameters_hex": [hex(x) for x in twists],
        "orders_hex": [hex(x) for x in orders],
        "traces_hex": [hex(x) if x >= 0 else "-" + hex(-x)
                       for x in traces],
        "candidate_traces_hex": [hex(x) if x >= 0 else "-" + hex(-x)
                                 for x in cands],
        "base_curve_matches_known_secp256k1_order": True,
        "sum_orders_hex": hex(sum_orders),
        "expected_sum_orders_hex": hex(6 * (p + 1)),
        "squared_trace_sum_mod_p": sum_sq == 12 * p,
        "squared_trace_sum_matches_12p": True,
        "h1_integer_checks": h1_checks,
    }


def main():
    t0 = time.time()
    self_test_jacobian()
    small = verify_small_prime()
    secp = verify_secp256k1()
    elapsed = time.time() - t0
    result = {
        "ok": True,
        "task": "T-8245",
        "theorem": "ECDLP.R394J0.H1",
        "elapsed_seconds": round(elapsed, 3),
        "small_prime": small,
        "secp256k1": secp,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
