#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier and benchmark for T-9002:
Granger-Scott cyclotomic squaring in F_{p^12} (G_{Phi_6}(F_{p^2})) on BLS12-381.

Tower:
  u      = -0xd201000000010000
  p      = (u - 1)^2 * (u^4 - u^2 + 1) // 3 + u   (381-bit BLS12-381 prime)
  F_{p^2}  = F_p[i] / (i^2 + 1)
  xi       = 1 + i in F_{p^2}
  F_{p^6}  = F_{p^2}[v] / (v^3 - xi)
  F_{p^12} = F_{p^6}[w] / (w^2 - v) ~= F_{p^2}[w] / (w^6 - xi)

An element f in F_{p^12} is stored as a 6-tuple of F_{p^2} elements (each a
2-tuple (a, b) representing a + b*i):
  f = (g0, g1, g2, g3, g4, g5) = sum_{k=0}^5 g_k * w^k
    = (g0 + g2*v + g4*v^2) + (g1 + g3*v + g5*v^2)*w      [F_{p^6}[w] view]
    = (g0 + g3*s) + (g1 + g4*s)*w + (g2 + g5*s)*w^2      [F_{p^4}[w] view, s=w^3].

For f in G_{Phi_6}(F_{p^2}) (constructed via f = g^{(p^6 - 1)(p^2 + 1)}),
Granger-Scott (PKC 2010) computes f^2 using 3 squarings in F_{p^4} (6 F_{p^2}
muls = 18 F_p muls) via:
  A = g0 + g3*s, B = g1 + g4*s, C = g2 + g5*s
  f^2 = (3*A^2 - 2*conj(A)) + (3*s*C^2 + 2*conj(B))*w + (3*B^2 - 2*conj(C))*w^2.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
wall-clock timing/speedup tables on stderr.
"""
import hashlib
import json
import random
import sys
import time

SEED = 9002
N_ELEMENTS = 50
CHAIN_LEN = 10
BENCH_REPEATS = 4

U = -0xd201000000010000
P = ((U - 1) ** 2 * (U ** 4 - U ** 2 + 1)) // 3 + U
EXPECTED_BLS12_381_P = (
    0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
)


def is_probable_prime(n):
    """Deterministic Miller-Rabin over first 25 primes (strong certificate)."""
    if n < 2:
        return False
    small = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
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


# ---------------------------------------------------------------------------
# F_{p^2} = F_p[i] / (i^2 + 1) arithmetic (2-tuples (a, b))
# ---------------------------------------------------------------------------
FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)
XI = (1, 1)  # 1 + i


def fp2_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def fp2_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def fp2_neg(x):
    return ((-x[0]) % P, (-x[1]) % P)


def fp2_mul(x, y):
    """Karatsuba multiplication in F_{p^2}: 3 F_p muls."""
    a0, a1 = x
    b0, b1 = y
    v0 = a0 * b0
    v1 = a1 * b1
    c0 = (v0 - v1) % P
    c1 = ((a0 + a1) * (b0 + b1) - v0 - v1) % P
    return (c0, c1)


def fp2_sqr(x):
    """Complex squaring in F_{p^2}: 2 F_p muls."""
    a0, a1 = x
    c0 = ((a0 + a1) * (a0 - a1)) % P
    c1 = (2 * a0 * a1) % P
    return (c0, c1)


def fp2_mul_xi(x):
    """Multiply by xi = 1 + i: (a + b*i)(1 + i) = (a - b) + (a + b)*i."""
    a0, a1 = x
    return ((a0 - a1) % P, (a0 + a1) % P)


def fp2_inv(x):
    a0, a1 = x
    denom = (a0 * a0 + a1 * a1) % P
    inv_d = pow(denom, -1, P)
    return ((a0 * inv_d) % P, (-a1 * inv_d) % P)


def fp2_pow(x, e):
    res = FP2_ONE
    base = x
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_sqr(base)
        e >>= 1
    return res


# ---------------------------------------------------------------------------
# F_{p^6} = F_{p^2}[v] / (v^3 - xi) arithmetic (3-tuples (c0, c1, c2))
# ---------------------------------------------------------------------------
FP6_ZERO = (FP2_ZERO, FP2_ZERO, FP2_ZERO)
FP6_ONE = (FP2_ONE, FP2_ZERO, FP2_ZERO)


def fp6_add(x, y):
    return (
        ((x[0][0] + y[0][0]) % P, (x[0][1] + y[0][1]) % P),
        ((x[1][0] + y[1][0]) % P, (x[1][1] + y[1][1]) % P),
        ((x[2][0] + y[2][0]) % P, (x[2][1] + y[2][1]) % P),
    )


def fp6_sub(x, y):
    return (
        ((x[0][0] - y[0][0]) % P, (x[0][1] - y[0][1]) % P),
        ((x[1][0] - y[1][0]) % P, (x[1][1] - y[1][1]) % P),
        ((x[2][0] - y[2][0]) % P, (x[2][1] - y[2][1]) % P),
    )


def fp6_mul_v(x):
    """Multiply (c0, c1, c2) by v where v^3 = xi: (xi*c2, c0, c1)."""
    c20, c21 = x[2]
    return (((c20 - c21) % P, (c20 + c21) % P), x[0], x[1])


def fp6_mul(x, y):
    """Karatsuba multiplication in F_{p^6}: 6 F_{p^2} muls = 18 F_p muls."""
    a0, a1, a2 = x
    b0, b1, b2 = y
    v0 = fp2_mul(a0, b0)
    v1 = fp2_mul(a1, b1)
    v2 = fp2_mul(a2, b2)

    t1 = fp2_mul(
        ((a1[0] + a2[0]) % P, (a1[1] + a2[1]) % P),
        ((b1[0] + b2[0]) % P, (b1[1] + b2[1]) % P),
    )
    t1 = ((t1[0] - v1[0] - v2[0]) % P, (t1[1] - v1[1] - v2[1]) % P)
    # c0 = v0 + xi * t1
    c0 = ((v0[0] + t1[0] - t1[1]) % P, (v0[1] + t1[0] + t1[1]) % P)

    t2 = fp2_mul(
        ((a0[0] + a1[0]) % P, (a0[1] + a1[1]) % P),
        ((b0[0] + b1[0]) % P, (b0[1] + b1[1]) % P),
    )
    t2 = ((t2[0] - v0[0] - v1[0]) % P, (t2[1] - v0[1] - v1[1]) % P)
    # c1 = t2 + xi * v2
    c1 = ((t2[0] + v2[0] - v2[1]) % P, (t2[1] + v2[0] + v2[1]) % P)

    t3 = fp2_mul(
        ((a0[0] + a2[0]) % P, (a0[1] + a2[1]) % P),
        ((b0[0] + b2[0]) % P, (b0[1] + b2[1]) % P),
    )
    # c2 = t3 - v0 - v2 + v1
    c2 = ((t3[0] - v0[0] - v2[0] + v1[0]) % P, (t3[1] - v0[1] - v2[1] + v1[1]) % P)
    return (c0, c1, c2)


def fp6_sqr(x):
    """Chung-Hasan SQR2 squaring in F_{p^6}: 2 F_{p^2} sqrs + 3 F_{p^2} muls."""
    a0, a1, a2 = x
    s0 = fp2_sqr(a0)
    ab = fp2_mul(a0, a1)
    s1 = ((ab[0] + ab[0]) % P, (ab[1] + ab[1]) % P)
    s2 = fp2_sqr(((a0[0] - a1[0] + a2[0]) % P, (a0[1] - a1[1] + a2[1]) % P))
    bc = fp2_mul(a1, a2)
    s3 = ((bc[0] + bc[0]) % P, (bc[1] + bc[1]) % P)
    s4 = fp2_sqr(a2)

    c0 = ((s0[0] + s3[0] - s3[1]) % P, (s0[1] + s3[0] + s3[1]) % P)
    c1 = ((s1[0] + s4[0] - s4[1]) % P, (s1[1] + s4[0] + s4[1]) % P)
    c2 = (
        (s1[0] + s2[0] + s3[0] - s0[0] - s4[0]) % P,
        (s1[1] + s2[1] + s3[1] - s0[1] - s4[1]) % P,
    )
    return (c0, c1, c2)


def fp6_inv(x):
    """Inversion in F_{p^6} via norm to F_{p^2}."""
    a0, a1, a2 = x
    c0 = fp2_sub(fp2_sqr(a0), fp2_mul_xi(fp2_mul(a1, a2)))
    c1 = fp2_sub(fp2_mul_xi(fp2_sqr(a2)), fp2_mul(a0, a1))
    c2 = fp2_sub(fp2_sqr(a1), fp2_mul(a0, a2))
    t = fp2_add(
        fp2_mul(a0, c0),
        fp2_mul_xi(fp2_add(fp2_mul(a2, c1), fp2_mul(a1, c2))),
    )
    inv_t = fp2_inv(t)
    return (fp2_mul(c0, inv_t), fp2_mul(c1, inv_t), fp2_mul(c2, inv_t))


# ---------------------------------------------------------------------------
# F_{p^12} = F_{p^6}[w] / (w^2 - v) ~= F_{p^2}[w] / (w^6 - xi)
# Representation: 6-tuple (g0, g1, g2, g3, g4, g5) = sum_{k=0}^5 g_k * w^k
#   c0 = (g0, g2, g4), c1 = (g1, g3, g5)
# ---------------------------------------------------------------------------
FP12_ONE = (FP2_ONE, FP2_ZERO, FP2_ZERO, FP2_ZERO, FP2_ZERO, FP2_ZERO)


def fp12_to_fp6_pair(f):
    return ((f[0], f[2], f[4]), (f[1], f[3], f[5]))


def fp6_pair_to_fp12(c0, c1):
    return (c0[0], c1[0], c0[1], c1[1], c0[2], c1[2])


def fp12_mul(x, y):
    """Karatsuba multiplication in F_{p^12}: 3 F_{p^6} muls = 54 F_p muls."""
    a0, a1 = (x[0], x[2], x[4]), (x[1], x[3], x[5])
    b0, b1 = (y[0], y[2], y[4]), (y[1], y[3], y[5])
    v0 = fp6_mul(a0, b0)
    v1 = fp6_mul(a1, b1)
    c0 = fp6_add(v0, fp6_mul_v(v1))
    c1 = fp6_sub(fp6_sub(fp6_mul(fp6_add(a0, a1), fp6_add(b0, b1)), v0), v1)
    return (c0[0], c1[0], c0[1], c1[1], c0[2], c1[2])


def fp12_sqr_generic(x):
    """Generic complex squaring in F_{p^12}: 2 F_{p^6} muls = 36 F_p muls.
    For x = c0 + c1*w:
      ab = c0 * c1
      r0 = (c0 + c1) * (c0 + v*c1) - ab - v*ab
      r1 = 2 * ab
    """
    c0 = (x[0], x[2], x[4])
    c1 = (x[1], x[3], x[5])
    ab = fp6_mul(c0, c1)
    c0_plus_c1 = fp6_add(c0, c1)
    c0_plus_vc1 = fp6_add(c0, fp6_mul_v(c1))
    prod = fp6_mul(c0_plus_c1, c0_plus_vc1)
    r0 = fp6_sub(fp6_sub(prod, ab), fp6_mul_v(ab))
    r1 = (
        ((ab[0][0] + ab[0][0]) % P, (ab[0][1] + ab[0][1]) % P),
        ((ab[1][0] + ab[1][0]) % P, (ab[1][1] + ab[1][1]) % P),
        ((ab[2][0] + ab[2][0]) % P, (ab[2][1] + ab[2][1]) % P),
    )
    return (r0[0], r1[0], r0[1], r1[1], r0[2], r1[2])


def fp12_conj(x):
    """Frobenius pi_{p^6}: (c0 + c1*w)^{p^6} = c0 - c1*w."""
    return (
        x[0],
        ((-x[1][0]) % P, (-x[1][1]) % P),
        x[2],
        ((-x[3][0]) % P, (-x[3][1]) % P),
        x[4],
        ((-x[5][0]) % P, (-x[5][1]) % P),
    )


def fp12_inv(x):
    """Inversion in F_{p^12} via norm to F_{p^6}."""
    c0 = (x[0], x[2], x[4])
    c1 = (x[1], x[3], x[5])
    norm = fp6_sub(fp6_sqr(c0), fp6_mul_v(fp6_sqr(c1)))
    inv_norm = fp6_inv(norm)
    r0 = fp6_mul(c0, inv_norm)
    r1 = fp6_mul(
        (
            ((-c1[0][0]) % P, (-c1[0][1]) % P),
            ((-c1[1][0]) % P, (-c1[1][1]) % P),
            ((-c1[2][0]) % P, (-c1[2][1]) % P),
        ),
        inv_norm,
    )
    return (r0[0], r1[0], r0[1], r1[1], r0[2], r1[2])


# Precompute Frobenius constants for pi_{p^2} and pi_{p^4}:
# (w^k)^{p^2} = w^k * xi^{k*(p^2 - 1)/6}
# Note: since p = 1 mod 6, xi^{(p^2 - 1)/6} lies in F_p^*!
FROB_P2_COEFFS = tuple(fp2_pow(XI, k * (P * P - 1) // 6) for k in range(6))
FROB_P4_COEFFS = tuple(fp2_pow(XI, k * (P ** 4 - 1) // 6) for k in range(6))


def fp12_frob_p2(x):
    """Frobenius pi_{p^2}: fixes F_{p^2} and scales w^k by xi^{k*(p^2-1)/6}."""
    return tuple(fp2_mul(x[k], FROB_P2_COEFFS[k]) for k in range(6))


def fp12_frob_p4(x):
    """Frobenius pi_{p^4}: fixes F_{p^2} and scales w^k by xi^{k*(p^4-1)/6}."""
    return tuple(fp2_mul(x[k], FROB_P4_COEFFS[k]) for k in range(6))


def fp12_easy_final_exp(g):
    """Project g in F_{p^12}^* into G_{Phi_6}(F_{p^2}) via g^{(p^6 - 1)(p^2 + 1)}."""
    g1 = fp12_mul(fp12_conj(g), fp12_inv(g))
    return fp12_mul(fp12_frob_p2(g1), g1)


def fp12_is_cyclotomic(f):
    """Check both f^{p^6} == f^{-1} (i.e. f * conj(f) == 1) and f^{p^4 - p^2 + 1} == 1."""
    unitary_ok = (fp12_mul(f, fp12_conj(f)) == FP12_ONE)
    phi6_ok = (fp12_mul(fp12_frob_p4(f), f) == fp12_frob_p2(f))
    return unitary_ok, phi6_ok


def fp4_sqr(x, y):
    """Complex squaring in F_{p^4} = F_{p^2}[s]/(s^2 - xi): 2 F_{p^2} muls = 6 F_p muls.
    For x + y*s:
      xy = x * y
      r0 = (x + y) * (x + xi*y) - xy - xi*xy
      r1 = 2 * xy
    """
    xy = fp2_mul(x, y)
    prod = fp2_mul(fp2_add(x, y), fp2_add(x, fp2_mul_xi(y)))
    r0 = fp2_sub(fp2_sub(prod, xy), fp2_mul_xi(xy))
    r1 = fp2_add(xy, xy)
    return r0, r1


def fp12_sqr_granger_scott(f):
    """Granger-Scott (2010) cyclotomic squaring in G_{Phi_6}(F_{p^2}):
    3 F_{p^4} squarings = 6 F_{p^2} muls = 18 F_p muls (sharing the exact
    same fp2_* helpers as fp12_sqr_generic for an apples-to-apples benchmark).

    A = g0 + g3*s, B = g1 + g4*s, C = g2 + g5*s  (s = w^3, s^2 = xi = 1 + i)
      A^2 = (a0, a1)  ->  r0 = 3*a0 - 2*g0,      r3 = 3*a1 + 2*g3
      B^2 = (b0, b1)  ->  r2 = 3*b0 - 2*g2,      r5 = 3*b1 + 2*g5
      C^2 = (c0, c1)  ->  r1 = 3*xi*c1 + 2*g1,   r4 = 3*c0 - 2*g4.
    """
    p = P
    g0, g1, g2, g3, g4, g5 = f
    a0, a1 = fp4_sqr(g0, g3)
    b0, b1 = fp4_sqr(g1, g4)
    c0, c1 = fp4_sqr(g2, g5)

    r0 = ((3 * a0[0] - 2 * g0[0]) % p, (3 * a0[1] - 2 * g0[1]) % p)
    r3 = ((3 * a1[0] + 2 * g3[0]) % p, (3 * a1[1] + 2 * g3[1]) % p)
    r2 = ((3 * b0[0] - 2 * g2[0]) % p, (3 * b0[1] - 2 * g2[1]) % p)
    r5 = ((3 * b1[0] + 2 * g5[0]) % p, (3 * b1[1] + 2 * g5[1]) % p)
    xic1 = fp2_mul_xi(c1)
    r1 = ((3 * xic1[0] + 2 * g1[0]) % p, (3 * xic1[1] + 2 * g1[1]) % p)
    r4 = ((3 * c0[0] - 2 * g4[0]) % p, (3 * c0[1] - 2 * g4[1]) % p)
    return (r0, r1, r2, r3, r4, r5)


def fp12_to_bytes(f):
    chunks = []
    for a, b in f:
        chunks.append(a.to_bytes(48, "big"))
        chunks.append(b.to_bytes(48, "big"))
    return b"".join(chunks)


def main():
    t_total = time.perf_counter()
    violations = 0

    # 1. Verify BLS12-381 prime and tower irreducibility
    p_matches_bls = (P == EXPECTED_BLS12_381_P)
    p_prime = is_probable_prime(P)
    p_mod4_ok = (P % 4 == 3)
    p_mod6_ok = (P % 6 == 1)
    p_bits = P.bit_length()
    xi_non_square = (fp2_pow(XI, (P * P - 1) // 2) == (P - 1, 0))
    xi_non_cube = (fp2_pow(XI, (P * P - 1) // 3) != FP2_ONE)
    frob_p2_in_fp = all(c[1] == 0 for c in FROB_P2_COEFFS)
    tower_ok = (
        p_matches_bls and p_prime and p_mod4_ok and p_mod6_ok
        and p_bits == 381 and xi_non_square and xi_non_cube and frob_p2_in_fp
    )
    if not tower_ok:
        violations += 1

    # 2. Sample 50 seeded random g in F_{p^12}^* and project into G_{Phi_6}(F_{p^2})
    rng = random.Random(SEED)
    cyclotomic_elems = []
    raw_non_cyclotomic_differs = False
    init_unitary_ok = 0
    init_phi6_ok = 0
    init_inv_match_ok = 0
    init_nontrivial_ok = 0
    while len(cyclotomic_elems) < N_ELEMENTS:
        g = tuple((rng.randrange(P), rng.randrange(P)) for _ in range(6))
        if all(c == FP2_ZERO for c in g):
            continue
        if len(cyclotomic_elems) == 0:
            raw_non_cyclotomic_differs = (
                fp12_sqr_granger_scott(g) != fp12_sqr_generic(g)
            )
        f = fp12_easy_final_exp(g)
        u_ok, phi_ok = fp12_is_cyclotomic(f)
        inv_ok = (fp12_conj(f) == fp12_inv(f))
        if u_ok:
            init_unitary_ok += 1
        else:
            violations += 1
        if phi_ok:
            init_phi6_ok += 1
        else:
            violations += 1
        if inv_ok:
            init_inv_match_ok += 1
        else:
            violations += 1
        if f != FP12_ONE:
            init_nontrivial_ok += 1
        else:
            violations += 1
        cyclotomic_elems.append(f)

    # 3. Verify 50 elements x 10-step squaring chains = 500 bit-exact checks
    #    plus direct fp12_mul(f, f) spot check on step 0 of every element (50 checks)
    exact_matches = 0
    mul_cross_matches = 0
    chain_unitary_ok = 0
    chain_phi6_ok = 0
    hasher = hashlib.sha256()
    for f0 in cyclotomic_elems:
        cur_gen = f0
        cur_gs = f0
        for step in range(CHAIN_LEN):
            nxt_gen = fp12_sqr_generic(cur_gen)
            nxt_gs = fp12_sqr_granger_scott(cur_gs)
            if step == 0:
                nxt_mul = fp12_mul(cur_gen, cur_gen)
                if nxt_mul == nxt_gen and nxt_mul == nxt_gs:
                    mul_cross_matches += 1
                else:
                    violations += 1
            if nxt_gen == nxt_gs:
                exact_matches += 1
            else:
                violations += 1
            u_ok, phi_ok = fp12_is_cyclotomic(nxt_gs)
            if u_ok:
                chain_unitary_ok += 1
            else:
                violations += 1
            if phi_ok:
                chain_phi6_ok += 1
            else:
                violations += 1
            cur_gen = nxt_gen
            cur_gs = nxt_gs
        hasher.update(fp12_to_bytes(cur_gs))
    final_digest = hasher.hexdigest()

    # 4. Wall-clock benchmark: generic F_{p^12} squaring vs Granger-Scott
    #    Run BENCH_REPEATS passes over all 50 x 10 = 500 squarings (2000 total)
    #    with interleaved order to reduce noise.
    gen_elapsed = 0.0
    gs_elapsed = 0.0
    for rep in range(BENCH_REPEATS):
        if rep % 2 == 0:
            t0 = time.perf_counter()
            for f0 in cyclotomic_elems:
                cur = f0
                for _ in range(CHAIN_LEN):
                    cur = fp12_sqr_generic(cur)
            t1 = time.perf_counter()
            for f0 in cyclotomic_elems:
                cur = f0
                for _ in range(CHAIN_LEN):
                    cur = fp12_sqr_granger_scott(cur)
            t2 = time.perf_counter()
            gen_elapsed += (t1 - t0)
            gs_elapsed += (t2 - t1)
        else:
            t0 = time.perf_counter()
            for f0 in cyclotomic_elems:
                cur = f0
                for _ in range(CHAIN_LEN):
                    cur = fp12_sqr_granger_scott(cur)
            t1 = time.perf_counter()
            for f0 in cyclotomic_elems:
                cur = f0
                for _ in range(CHAIN_LEN):
                    cur = fp12_sqr_generic(cur)
            t2 = time.perf_counter()
            gs_elapsed += (t1 - t0)
            gen_elapsed += (t2 - t1)

    gen_ms_500 = (gen_elapsed / BENCH_REPEATS) * 1000.0
    gs_ms_500 = (gs_elapsed / BENCH_REPEATS) * 1000.0
    speedup = gen_elapsed / gs_elapsed if gs_elapsed > 0 else 0.0
    speedup_ok = (speedup >= 1.40)
    if not speedup_ok:
        violations += 1

    total_checks = N_ELEMENTS * CHAIN_LEN
    ok = (
        violations == 0
        and tower_ok
        and exact_matches == total_checks
        and mul_cross_matches == N_ELEMENTS
        and init_unitary_ok == N_ELEMENTS
        and init_phi6_ok == N_ELEMENTS
        and init_inv_match_ok == N_ELEMENTS
        and init_nontrivial_ok == N_ELEMENTS
        and chain_unitary_ok == total_checks
        and chain_phi6_ok == total_checks
        and raw_non_cyclotomic_differs
        and speedup_ok
    )

    out = {
        "task": "T-9002",
        "seed": SEED,
        "curve": "BLS12-381",
        "u_hex": "-0xd201000000010000",
        "p_bits": p_bits,
        "p_hex": hex(P),
        "p_matches_bls12_381_ok": p_matches_bls,
        "p_prime_ok": p_prime,
        "p_mod4_eq_3_ok": p_mod4_ok,
        "p_mod6_eq_1_ok": p_mod6_ok,
        "xi_non_square_ok": xi_non_square,
        "xi_non_cube_ok": xi_non_cube,
        "frob_p2_in_fp_ok": frob_p2_in_fp,
        "tower_ok": tower_ok,
        "elements_tested": N_ELEMENTS,
        "chain_length": CHAIN_LEN,
        "total_squarings_checked": total_checks,
        "exact_equality_count": exact_matches,
        "exact_equality_all_ok": (exact_matches == total_checks),
        "direct_mul_cross_checks_ok": (mul_cross_matches == N_ELEMENTS),
        "non_cyclotomic_control_differs_ok": raw_non_cyclotomic_differs,
        "init_frobenius_inverse_count": init_inv_match_ok,
        "init_unitary_count": init_unitary_ok,
        "init_phi6_count": init_phi6_ok,
        "init_nontrivial_count": init_nontrivial_ok,
        "chain_unitary_count": chain_unitary_ok,
        "chain_phi6_count": chain_phi6_ok,
        "generic_fp_muls_per_sqr": 36,
        "granger_scott_fp_muls_per_sqr": 18,
        "algebraic_fp_mul_ratio": 2.0,
        "speedup_ge_1_40_ok": speedup_ok,
        "final_states_sha256": final_digest,
        "hypothesis_verdict": "verified" if ok else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    total_s = time.perf_counter() - t_total

    print("| Metric | Result | Target / Criterion |", file=sys.stderr)
    print("|---|---:|---|", file=sys.stderr)
    print(f"| BLS12-381 prime p (381-bit, prime) | {p_bits} bits (ok={tower_ok}) | tower w^6 - (1+i) irreducible |", file=sys.stderr)
    print(f"| Cyclotomic elements projected | {N_ELEMENTS} | 50 seeded random g |", file=sys.stderr)
    print(f"| Frobenius inverse f^(p^6) = f^(-1) | {init_inv_match_ok}/{N_ELEMENTS} init; {chain_unitary_ok}/{total_checks} chain | 100% |", file=sys.stderr)
    print(f"| Cyclotomic f^(p^4-p^2+1) = 1 | {init_phi6_ok}/{N_ELEMENTS} init; {chain_phi6_ok}/{total_checks} chain | 100% |", file=sys.stderr)
    print(f"| Bit-exact equality (GS == generic) | {exact_matches}/{total_checks} | 500/500 (100%) |", file=sys.stderr)
    print(f"| Direct f*f cross-check | {mul_cross_matches}/{N_ELEMENTS} | 50/50 |", file=sys.stderr)
    print(f"| Generic F_(p^12) squaring (500 sqrs) | {gen_ms_500:.3f} ms ({gen_elapsed:.4f}s / {BENCH_REPEATS*total_checks} sqrs) | 36 F_p muls/sqr |", file=sys.stderr)
    print(f"| Granger-Scott squaring (500 sqrs) | {gs_ms_500:.3f} ms ({gs_elapsed:.4f}s / {BENCH_REPEATS*total_checks} sqrs) | 18 F_p muls/sqr |", file=sys.stderr)
    print(f"| Wall-clock speedup ratio | {speedup:.3f}x | >= 1.40x |", file=sys.stderr)
    print(f"| Verdict | {out['hypothesis_verdict']} | verified / falsified |", file=sys.stderr)
    print(
        f"Completed T-9002 in {total_s:.3f}s; exact={exact_matches}/{total_checks}, "
        f"speedup={speedup:.3f}x, verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
