#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8089:
Karabina cubic-tower norm reduction modulo v^3 - xi.

Over p = 1000033, xi = 2, work in the cubic algebra F_p[v]/(v^3 - xi) and its
norm-one quadratic extension.  Generate 25 deterministic unitary elements
g = g0(v) + g1(v) w with g0 = a0 + a1 v + a2 v^2, g1 = b0 + b1 v + b2 v^2,
and norm g0(v)^2 - v g1(v)^2 = 1 mod (v^3 - xi).  Verify:
  1. the reduced norm coefficients equal (c0, c1, c2) = (1, 0, 0) with
     c0 = a0^2 + 2 xi a1 a2 - xi (2 b0 b2 + b1^2),
     c1 = 2 a0 a1 + xi a2^2 - (b0^2 + 2 xi b1 b2),
     c2 = 2 a0 a2 + a1^2 - (2 b0 b1 + xi b2^2);
  2. the exact quotient identity with
     Q = 2 a1 a2 - 2 b0 b2 - b1^2 + (a2^2 - 2 b1 b2) v - b2^2 v^2;
  3. exact Karabina-style algebraic decompression of (a0, b0) solely from the
     compressed tuple (a1, a2, b1, b2) using the three unitary norm equations
     (elimination of a0^2 and b0^2 from the reduced norm system).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import hashlib
import json


P = 1000033
XI = 2
V = (0, 1, 0)  # v in cubic algebra


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def c_mul(a, b):
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] = (c[i + j] + a[i] * b[j]) % P
    return ((c[0] + XI * c[3]) % P, (c[1] + XI * c[4]) % P, c[2] % P)


def c_add(a, b):
    return tuple((a[i] + b[i]) % P for i in range(3))


def c_sub(a, b):
    return tuple((a[i] - b[i]) % P for i in range(3))


def c_scale(a, s):
    return tuple((a[i] * s) % P for i in range(3))


def c_inv(a):
    e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    cols = [c_mul(a, ej) for ej in e]
    mat = [[cols[j][i] for j in range(3)] + [(1 if i == 0 else 0)]
           for i in range(3)]
    for col in range(3):
        piv = None
        for r in range(col, 3):
            if mat[r][col] % P:
                piv = r
                break
        if piv is None:
            return None
        mat[col], mat[piv] = mat[piv], mat[col]
        invp = pow(mat[col][col], -1, P)
        mat[col] = [(x * invp) % P for x in mat[col]]
        for r in range(3):
            if r != col and mat[r][col] % P:
                fac = mat[r][col]
                mat[r] = [(mat[r][k] - fac * mat[col][k]) % P
                          for k in range(4)]
    return tuple(mat[i][3] for i in range(3))


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % P
    return [x % P for x in res]


def poly_add(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P
            for i in range(n)]


def poly_sub(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P
            for i in range(n)]


def poly_scale(a, s):
    return [(x * s) % P for x in a]


def karabina_decompress(a1, a2, b1, b2):
    """Recover (a0, b0) from compressed (a1, a2, b1, b2) using the three
    reduced-norm equations c0=1, c1=0, c2=0, by eliminating a0^2 and b0^2."""
    if b1 % P == 0:
        return None
    inv2b1 = pow((2 * b1) % P, -1, P)
    # E2 gives b0 = (A*a0 + C) / (2 b1)
    A = (2 * a2) % P
    C = (a1 * a1 - XI * b2 * b2) % P
    # E0 cleared by factor (2*b1): P0[0] + P0[1] a0 + P0[2] a0^2 = 0
    P0 = [0, 0, 0]
    P0[0] = (2 * b1 * (2 * XI * a1 * a2 - XI * b1 * b1 - 1)
             - 2 * XI * b2 * C) % P
    P0[1] = (-2 * XI * b2 * A) % P
    P0[2] = (2 * b1) % P
    # E1 cleared by (2*b1)^2: P1[0] + P1[1] a0 + P1[2] a0^2 = 0
    D = (2 * b1) % P
    P1 = [0, 0, 0]
    P1[0] = (D * D * (XI * a2 * a2 - 2 * XI * b1 * b2) - C * C) % P
    P1[1] = (2 * D * D * a1 - 2 * A * C) % P
    P1[2] = (-A * A) % P
    # Eliminate a0^2: P0[2]*P1 - P1[2]*P0 (linear in a0)
    lc0, lc1 = P0[2], P1[2]
    L0 = (P1[0] * lc0 - P0[0] * lc1) % P
    L1 = (P1[1] * lc0 - P0[1] * lc1) % P
    if L1 == 0:
        return None
    a0 = (-L0 * pow(L1, -1, P)) % P
    b0 = ((A * a0 + C) * inv2b1) % P
    c0 = (a0 * a0 + 2 * XI * a1 * a2 - XI * (2 * b0 * b2 + b1 * b1)) % P
    c1 = (2 * a0 * a1 + XI * a2 * a2
          - (b0 * b0 + 2 * XI * b1 * b2)) % P
    c2 = (2 * a0 * a2 + a1 * a1
          - (2 * b0 * b1 + XI * b2 * b2)) % P
    if (c0, c1, c2) != (1, 0, 0):
        return None
    return a0, b0


def main():
    violations = 0
    if not is_prime(P):
        violations += 1
    if pow(XI, (P - 1) // 3, P) == 1:
        violations += 1  # xi must be a cubic non-residue for F_p[v]/(v^3-xi)

    one = (1, 0, 0)
    elements_tested = 0
    norm_reduction_ok = 0
    quotient_identity_ok = 0
    decompression_ok = 0
    compressed_tuple_ok = 0

    idx = 0
    while elements_tested < 25:
        h = hashlib.sha256(f"T-8089:unitary:{idx}".encode()).digest()
        idx += 1
        t = tuple(int.from_bytes(h[4 * i:4 * i + 4], "big") % P
                  for i in range(3))
        if t == (0, 0, 0):
            continue
        t2 = c_mul(t, t)
        vt2 = c_mul(V, t2)
        den = c_inv(c_sub(one, vt2))
        if den is None:
            continue
        g0 = c_mul(c_add(one, vt2), den)
        g1 = c_mul(c_scale(t, 2), den)
        # Norm in cubic algebra must be exactly 1
        norm = c_sub(c_mul(g0, g0), c_mul(V, c_mul(g1, g1)))
        if norm != one:
            violations += 1
            continue
        a0, a1, a2 = g0
        b0, b1, b2 = g1

        c0 = (a0 * a0 + 2 * XI * a1 * a2 - XI * (2 * b0 * b2 + b1 * b1)) % P
        c1 = (2 * a0 * a1 + XI * a2 * a2
              - (b0 * b0 + 2 * XI * b1 * b2)) % P
        c2 = (2 * a0 * a2 + a1 * a1
              - (2 * b0 * b1 + XI * b2 * b2)) % P
        if (c0, c1, c2) == (1, 0, 0):
            norm_reduction_ok += 1
        else:
            violations += 1

        Q0 = (2 * a1 * a2 - 2 * b0 * b2 - b1 * b1) % P
        Q1 = (a2 * a2 - 2 * b1 * b2) % P
        Q2 = (-b2 * b2) % P
        Q = [Q0, Q1, Q2]
        # Exact polynomial identity g0^2 - v g1^2 = Q*(v^3 - xi) + c0+c1 v+c2 v^2
        gp0 = [a0, a1, a2]
        gp1 = [b0, b1, b2]
        lhs = poly_sub(poly_mul(gp0, gp0),
                       poly_mul([0, 1], poly_mul(gp1, gp1)))
        v3_minus_xi = [(-XI) % P, 0, 0, 1]
        rhs = poly_add(poly_mul(Q, v3_minus_xi), [c0, c1, c2])
        n = max(len(lhs), len(rhs))
        lhs += [0] * (n - len(lhs))
        rhs += [0] * (n - len(rhs))
        if lhs == rhs:
            quotient_identity_ok += 1
        else:
            violations += 1

        dec = karabina_decompress(a1, a2, b1, b2)
        if dec == (a0, b0):
            decompression_ok += 1
        else:
            violations += 1
        # Verify compressed tuple consistency on the norm equations
        if b1 != 0 and dec is not None:
            compressed_tuple_ok += 1
        elements_tested += 1

    out = {
        "task": "T-8089",
        "ok": violations == 0 and elements_tested == 25,
        "violations": violations,
        "p": P,
        "xi": XI,
        "p_mod3": P % 3,
        "p_mod6": P % 6,
        "elements_tested": elements_tested,
        "norm_reduction_equals_1_0_0": norm_reduction_ok,
        "exact_quotient_identity_ok": quotient_identity_ok,
        "karabina_decompression_ok": decompression_ok,
        "compressed_tuple_ok": compressed_tuple_ok,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8089 Karabina cubic-tower norm reduction verifier: synthetic prime field only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
