#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8600:
4-limb radix-2^64 schoolbook/Karatsuba multiplication, Montgomery CIOS REDC,
pseudo-Mersenne Solinas folding, and limb-based secp256k1 scalar multiplication.

Verifies across 2,000 deterministic random 256-bit pairs plus all boundary /
carry-stress ordered pairs:
  (a) 100% bit-exact agreement with native (a*b) % p for schoolbook,
      Karatsuba, Montgomery-domain multiplication, and Solinas folding;
  (b) exact limb-product counts: schoolbook 16 vs 2-level Karatsuba 9;
  (c) 50 deterministic secp256k1 scalar multiplications using limb-based
      Montgomery Jacobian arithmetic match native [k]G identically.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental arithmetic
benchmark only; no ECDLP complexity or security claim.
"""
import json
import random
import time

LIMB_BITS = 64
BASE = 1 << LIMB_BITS
MASK = BASE - 1
S = 4

P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B_CURVE = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

R_MOD_P = (1 << 256) % P
R2_MOD_P = (1 << 512) % P
P_LIMBS = [((P >> (LIMB_BITS * i)) & MASK) for i in range(S)]
P0_INV_NEG = (-pow(P_LIMBS[0], -1, BASE)) & MASK


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def to_limbs(x):
    return [((x >> (LIMB_BITS * i)) & MASK) for i in range(S)]


def from_limbs(limbs):
    acc = 0
    for i, c in enumerate(limbs):
        acc += c << (LIMB_BITS * i)
    return acc


# ---------- limb-product counting multiplication ----------

def schoolbook_mul4(a, b, counter):
    A = to_limbs(a)
    B = to_limbs(b)
    acc = 0
    for i in range(S):
        for j in range(S):
            counter[0] += 1
            acc += (A[i] * B[j]) << (LIMB_BITS * (i + j))
    return acc


def karatsuba2(x0, x1, y0, y1, counter):
    counter[0] += 1
    z0 = x0 * y0
    counter[0] += 1
    z2 = x1 * y1
    counter[0] += 1
    z1 = (x0 + x1) * (y0 + y1) - z0 - z2
    return z0 + (z1 << LIMB_BITS) + (z2 << (2 * LIMB_BITS))


def karatsuba_mul4(a, b, counter):
    A = to_limbs(a)
    B = to_limbs(b)
    z0 = karatsuba2(A[0], A[1], B[0], B[1], counter)
    z2 = karatsuba2(A[2], A[3], B[2], B[3], counter)
    z1 = karatsuba2(
        A[0] + A[2], A[1] + A[3],
        B[0] + B[2], B[1] + B[3], counter
    ) - z0 - z2
    return z0 + (z1 << (2 * LIMB_BITS)) + (z2 << (4 * LIMB_BITS))


# ---------- Montgomery CIOS REDC ----------

def redc_raw(a, b):
    """CIOS Montgomery REDC: returns a*b*R^{-1} mod p (R=2^256)."""
    A = to_limbs(a)
    B = to_limbs(b)
    t = [0] * (S + 1)
    for i in range(S):
        carry = 0
        bi = B[i]
        for j in range(S):
            v = t[j] + A[j] * bi + carry
            t[j] = v & MASK
            carry = v >> LIMB_BITS
        v = t[S] + carry
        t[S] = v & MASK
        overflow = v >> LIMB_BITS
        m = (t[0] * P0_INV_NEG) & MASK
        v = t[0] + m * P_LIMBS[0]
        carry = v >> LIMB_BITS
        for j in range(1, S):
            v = t[j] + m * P_LIMBS[j] + carry
            t[j - 1] = v & MASK
            carry = v >> LIMB_BITS
        v = t[S] + carry
        t[S - 1] = v & MASK
        t[S] = overflow + (v >> LIMB_BITS)
    res = from_limbs(t)
    while res >= P:
        res -= P
    return res


def mont_mul_standard(a, b):
    """Standard-domain product a*b mod p in 4-limb CIOS Montgomery arithmetic:
    REDC(REDC(a,b), R^2 mod p) = a*b mod p."""
    s = redc_raw(a, b)
    return redc_raw(s, R2_MOD_P)


# ---------- pseudo-Mersenne Solinas folding ----------

def solinas_mul(a, b):
    t = a * b
    while t >= (1 << 256):
        lo = t & ((1 << 256) - 1)
        hi = t >> 256
        t = lo + hi * ((1 << 32) + 977)
    while t >= P:
        t -= P
    return t


# ---------- native reference secp256k1 arithmetic ----------

def ref_double(Q):
    if Q is None:
        return None
    X1, Y1, Z1 = Q
    if Z1 == 0 or Y1 == 0:
        return (0, 1, 0)
    Y1s = (Y1 * Y1) % P
    Sval = (4 * X1 * Y1s) % P
    M = (3 * X1 * X1) % P
    X3 = (M * M - 2 * Sval) % P
    Y3 = (M * (Sval - X3) - 8 * Y1s * Y1s) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def ref_add_mixed(Q, A):
    if A is None:
        return Q
    if Q[2] == 0:
        return (A[0], A[1], 1)
    X1, Y1, Z1 = Q
    x2, y2 = A
    Z1s = (Z1 * Z1) % P
    U2 = (x2 * Z1s) % P
    S2 = (y2 * Z1 * Z1s) % P
    H = (U2 - X1) % P
    R = (S2 - Y1) % P
    if H == 0:
        if R == 0:
            return ref_double(Q)
        return (0, 1, 0)
    H2 = (H * H) % P
    H3 = (H2 * H) % P
    V = (X1 * H2) % P
    X3 = (R * R - H3 - 2 * V) % P
    Y3 = (R * (V - X3) - Y1 * H3) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def ref_to_aff(Q):
    if Q is None or Q[2] == 0:
        return None
    X, Y, Z = Q
    iz = pow(Z, -1, P)
    iz2 = (iz * iz) % P
    iz3 = (iz2 * iz) % P
    return ((X * iz2) % P, (Y * iz3) % P)


def ref_mul(k, A):
    R_pt = (0, 1, 0)
    for i in range(k.bit_length() - 1, -1, -1):
        R_pt = ref_double(R_pt)
        if (k >> i) & 1:
            R_pt = ref_add_mixed(R_pt, A)
    return ref_to_aff(R_pt)


# ---------- limb-based Montgomery secp256k1 arithmetic ----------

# In Montgomery form x_m = x * R mod p; multiplication is redc_raw(a_m,b_m).
G_M = ((GX * R_MOD_P) % P, (GY * R_MOD_P) % P)
MONT_REDC_CALLS = 0


def mmul(a, b):
    global MONT_REDC_CALLS
    MONT_REDC_CALLS += 1
    return redc_raw(a, b)


def mdouble(Q):
    X1, Y1, Z1 = Q
    if Z1 == 0 or Y1 == 0:
        return (0, R_MOD_P, 0)
    Y1s = mmul(Y1, Y1)
    Sval = (4 * mmul(X1, Y1s)) % P
    M = (3 * mmul(X1, X1)) % P
    X3 = (mmul(M, M) - 2 * Sval) % P
    # 8 * Y1s^2
    Y1s2 = mmul(Y1s, Y1s)
    Y3 = (mmul(M, (Sval - X3) % P) - 8 * Y1s2) % P
    Z3 = (2 * mmul(Y1, Z1)) % P
    return (X3, Y3, Z3)


def madd_mixed(Q, A):
    if A is None:
        return Q
    if Q[2] == 0:
        return (A[0], A[1], R_MOD_P)
    X1, Y1, Z1 = Q
    x2, y2 = A
    Z1s = mmul(Z1, Z1)
    U2 = mmul(x2, Z1s)
    S2 = mmul(y2, mmul(Z1, Z1s))
    H = (U2 - X1) % P
    R = (S2 - Y1) % P
    if H == 0:
        if R == 0:
            return mdouble(Q)
        return (0, R_MOD_P, 0)
    H2 = mmul(H, H)
    H3 = mmul(H2, H)
    V = mmul(X1, H2)
    X3 = (mmul(R, R) - H3 - 2 * V) % P
    Y3 = (mmul(R, (V - X3) % P) - mmul(Y1, H3)) % P
    Z3 = mmul(Z1, H)
    return (X3, Y3, Z3)


def mont_to_aff(Q):
    if Q is None or Q[2] == 0:
        return None
    X, Y, Z = Q
    # convert from Montgomery form via REDC(value, 1)
    Xa = redc_raw(X, 1)
    Ya = redc_raw(Y, 1)
    Za = redc_raw(Z, 1)
    iz = pow(Za, -1, P)
    iz2 = (iz * iz) % P
    iz3 = (iz2 * iz) % P
    return ((Xa * iz2) % P, (Ya * iz3) % P)


def mont_mul_scalar(k):
    R_pt = (0, R_MOD_P, 0)
    for i in range(k.bit_length() - 1, -1, -1):
        R_pt = mdouble(R_pt)
        if (k >> i) & 1:
            R_pt = madd_mixed(R_pt, G_M)
    return mont_to_aff(R_pt)


def main():
    t0 = time.perf_counter()
    violations = 0

    p_ok = is_prime(P)
    if not p_ok:
        violations += 1

    # Deterministic 2000 random 256-bit pairs (uniform in [0, 2^256-1]).
    rng = random.Random(202612258600)
    random_pairs = [(rng.getrandbits(256), rng.getrandbits(256)) for _ in range(2000)]

    boundary_vals = [
        0, 1, P - 1,
        (1 << 64) - 1,
        (1 << 128) - 1,
        (1 << 192) - 1,
        (1 << 255),
        (1 << 256) - 1,
        (1 << 32) + 977,
    ]
    boundary_pairs = [(a, b) for a in boundary_vals for b in boundary_vals]

    schoolbook_count = 0
    karatsuba_count = 0
    rand_school_ok = rand_karat_ok = rand_mont_ok = rand_solinas_ok = 0
    rand_redc_raw_ok = 0
    bnd_school_ok = bnd_karat_ok = bnd_mont_ok = bnd_solinas_ok = 0
    bnd_redc_raw_ok = 0

    for a, b in random_pairs:
        target = (a * b) % P
        c_s = [0]
        prod_s = schoolbook_mul4(a, b, c_s)
        if prod_s == a * b and prod_s % P == target:
            rand_school_ok += 1
        else:
            violations += 1
        if schoolbook_count == 0:
            schoolbook_count = c_s[0]
        elif c_s[0] != schoolbook_count:
            violations += 1

        c_k = [0]
        prod_k = karatsuba_mul4(a, b, c_k)
        if prod_k == a * b and prod_k % P == target:
            rand_karat_ok += 1
        else:
            violations += 1
        if karatsuba_count == 0:
            karatsuba_count = c_k[0]
        elif c_k[0] != karatsuba_count:
            violations += 1

        if mont_mul_standard(a, b) == target:
            rand_mont_ok += 1
        else:
            violations += 1
        if redc_raw(a, b) == (a * b * pow(1 << 256, -1, P)) % P:
            rand_redc_raw_ok += 1
        else:
            violations += 1
        if solinas_mul(a, b) == target:
            rand_solinas_ok += 1
        else:
            violations += 1

    for a, b in boundary_pairs:
        target = (a * b) % P
        c_s = [0]
        if schoolbook_mul4(a, b, c_s) % P == target and c_s[0] == 16:
            bnd_school_ok += 1
        else:
            violations += 1
        c_k = [0]
        if karatsuba_mul4(a, b, c_k) % P == target and c_k[0] == 9:
            bnd_karat_ok += 1
        else:
            violations += 1
        if mont_mul_standard(a, b) == target:
            bnd_mont_ok += 1
        else:
            violations += 1
        if redc_raw(a, b) == (a * b * pow(1 << 256, -1, P)) % P:
            bnd_redc_raw_ok += 1
        else:
            violations += 1
        if solinas_mul(a, b) == target:
            bnd_solinas_ok += 1
        else:
            violations += 1

    # Deterministic limb-product counts on every pair must be 16 and 9.
    schoolbook_count_ok = (schoolbook_count == 16 and karatsuba_count == 9)
    # Re-count on one fresh pair to record canonical constants.
    c_s = [0]
    c_k = [0]
    if schoolbook_mul4(123456789, 987654321, c_s) != 123456789 * 987654321:
        violations += 1
    if karatsuba_mul4(123456789, 987654321, c_k) != 123456789 * 987654321:
        violations += 1
    if c_s[0] != 16 or c_k[0] != 9:
        schoolbook_count_ok = False
        violations += 1

    # 50 deterministic secp256k1 scalar multiplications via limb Montgomery arithmetic.
    scalar_rng = random.Random(202612258601)
    scalars = [scalar_rng.randrange(1, N) for _ in range(50)]
    scalar_ok = 0
    for k in scalars:
        ref = ref_mul(k, G)
        got = mont_mul_scalar(k)
        if got == ref:
            scalar_ok += 1
        else:
            violations += 1

    elapsed = time.perf_counter() - t0
    out = {
        "task": "T-8600",
        "no_security_claim": True,
        "p_hex": hex(P),
        "p_prime_ok": p_ok,
        "random_pairs": len(random_pairs),
        "schoolbook_random_ok": rand_school_ok,
        "karatsuba_random_ok": rand_karat_ok,
        "montgomery_standard_random_ok": rand_mont_ok,
        "redc_raw_domain_random_ok": rand_redc_raw_ok,
        "solinas_random_ok": rand_solinas_ok,
        "boundary_values": len(boundary_vals),
        "boundary_pairs": len(boundary_pairs),
        "schoolbook_boundary_ok": bnd_school_ok,
        "karatsuba_boundary_ok": bnd_karat_ok,
        "montgomery_boundary_ok": bnd_mont_ok,
        "redc_raw_domain_boundary_ok": bnd_redc_raw_ok,
        "solinas_boundary_ok": bnd_solinas_ok,
        "schoolbook_limb_products": schoolbook_count,
        "karatsuba_limb_products": karatsuba_count,
        "limb_product_counts_ok": schoolbook_count_ok,
        "scalar_muls": len(scalars),
        "scalar_matches_native": scalar_ok,
        "mont_redc_calls_in_scalar_muls": MONT_REDC_CALLS,
        "violations": violations,
    }
    out["ok"] = (
        violations == 0
        and p_ok
        and rand_school_ok == len(random_pairs)
        and rand_karat_ok == len(random_pairs)
        and rand_mont_ok == len(random_pairs)
        and rand_redc_raw_ok == len(random_pairs)
        and rand_solinas_ok == len(random_pairs)
        and bnd_school_ok == len(boundary_pairs)
        and bnd_karat_ok == len(boundary_pairs)
        and bnd_mont_ok == len(boundary_pairs)
        and bnd_redc_raw_ok == len(boundary_pairs)
        and bnd_solinas_ok == len(boundary_pairs)
        and schoolbook_count_ok
        and schoolbook_count == 16
        and karatsuba_count == 9
        and scalar_ok == len(scalars)
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"Completed T-8600 verification in {elapsed:.3f}s")
    print(
        f"random schoolbook={rand_school_ok}/{len(random_pairs)} karatsuba={rand_karat_ok}/{len(random_pairs)} "
        f"mont={rand_mont_ok}/{len(random_pairs)} solinas={rand_solinas_ok}/{len(random_pairs)}; "
        f"boundary={bnd_school_ok}/{len(boundary_pairs)}; limb counts {schoolbook_count} vs {karatsuba_count}; "
        f"scalars={scalar_ok}/{len(scalars)}; violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
