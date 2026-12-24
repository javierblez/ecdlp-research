#!/usr/bin/env python3
"""Self-contained pure-stdlib verifier for T-8012 (Mont-REDC.3).

Compares three division-free modular reduction algorithms at the exact
64-bit limb level across 3 canonical 256-bit primes (inline):
  - secp256k1: p = 2^256 - 2^32 - 977
  - NIST P-256: p = 2^256 - 2^224 + 2^192 + 2^96 - 1
  - Random 256-bit prime p_rand: 0xab28844ceacaaeae...06a0342d

Methods compared:
  1. Montgomery REDC (R = 2^256, 4x64-bit SOS limb-by-limb reduction)
  2. Barrett reduction (b = 2^256, mu = floor(2^512 / p), 4x64-bit limb arithmetic)
  3. Pseudo-Mersenne folding (secp256k1) & FIPS 186-4 Solinas folding (NIST P-256)

Verifies 100% (3,000/3,000 = 1,000 deterministic + boundary pairs per prime)
bit-exact agreement with `(a * b) % p` and tracks exact 64x64-bit limb
multiplication counts and maximum conditional subtractions/corrections.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json
import time

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
MASK256 = (1 << 256) - 1

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_P256 = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P_RAND = 0xAB28844CEACAAEAE937AA5DA4378275F10EFFBFD45FF968A4FD20A7706A0342D

PRIMES = (
    ("secp256k1", P_SECP),
    ("p256", P_P256),
    ("p_rand", P_RAND),
)
PAIRS_PER_PRIME = 1000


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
        return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


# --- Exact 64-bit limb helpers ---

def to_limbs64(x: int, n: int) -> list:
    return [(x >> (64 * i)) & MASK64 for i in range(n)]


def from_limbs64(limbs: list) -> int:
    acc = 0
    for i in range(len(limbs) - 1, -1, -1):
        acc = (acc << 64) | limbs[i]
    return acc


def schoolbook_mul_limbs64(a_limbs: list, b_limbs: list):
    """Exact schoolbook 64x64-bit limb multiplication; returns (out_limbs, limb_muls)."""
    na, nb = len(a_limbs), len(b_limbs)
    out = [0] * (na + nb)
    limb_muls = 0
    for i in range(na):
        ai = a_limbs[i]
        carry = 0
        for j in range(nb):
            prod = ai * b_limbs[j] + out[i + j] + carry
            limb_muls += 1
            out[i + j] = prod & MASK64
            carry = prod >> 64
        out[i + nb] += carry
    return out, limb_muls


# --- Method 1: Montgomery REDC (R = 2^256, 4x64-bit SOS) ---

def montgomery_precomp(p: int):
    p_limbs = to_limbs64(p, 4)
    n0_prime = (-pow(p_limbs[0], -1, 1 << 64)) & MASK64
    r2_mod_p = pow(1 << 256, 2, p)
    return p_limbs, n0_prime, r2_mod_p


def montgomery_redc_limbs64(t_limbs: list, p: int, p_limbs: list, n0_prime: int):
    """Division-free 4x64-bit SOS Montgomery REDC on 8-limb T < p * 2^256.

    Returns (result_mod_p, redc_limb_muls, cond_subs).
    """
    t = t_limbs[:] + [0]  # 9 limbs (index 8 holds final carry)
    limb_muls = 0
    for i in range(4):
        m = (t[i] * n0_prime) & MASK64
        limb_muls += 1
        carry = 0
        for j in range(4):
            prod = t[i + j] + m * p_limbs[j] + carry
            limb_muls += 1
            t[i + j] = prod & MASK64
            carry = prod >> 64
        # Propagate carry through remaining upper limbs
        k = i + 4
        while carry:
            s = t[k] + carry
            t[k] = s & MASK64
            carry = s >> 64
            k += 1
    # Shift right by 4 limbs (division by R = 2^256)
    res = from_limbs64(t[4:9])
    cond_subs = 0
    if res >= p:
        res -= p
        cond_subs = 1
    return res, limb_muls, cond_subs


def montgomery_mul(a_mont: int, b_mont: int, p: int, p_limbs: list, n0_prime: int):
    """Full Montgomery multiply-and-reduce: returns (c_mont, mul_muls, redc_muls, cond_subs)."""
    t_limbs, mul_muls = schoolbook_mul_limbs64(to_limbs64(a_mont, 4), to_limbs64(b_mont, 4))
    res, redc_muls, cond_subs = montgomery_redc_limbs64(t_limbs, p, p_limbs, n0_prime)
    return res, mul_muls, redc_muls, cond_subs


# --- Method 2: Barrett reduction (b = 2^256, mu = floor(2^512 / p), 4x64-bit limbs) ---

def barrett_precomp(p: int):
    mu = (1 << 512) // p
    # Since 2^255 < p < 2^256, 2^256 < mu < 2^257, so mu = 2^256 + mu_lo (4 limbs)
    assert (mu >> 256) == 1
    mu_lo_limbs = to_limbs64(mu & MASK256, 4)
    p_limbs = to_limbs64(p, 4)
    return mu, mu_lo_limbs, p_limbs


def barrett_reduce_limbs64(t_limbs: list, p: int, mu_lo_limbs: list, p_limbs: list):
    """Division-free Barrett reduction of 8-limb T < p^2 using b = 2^256.

    q_hi = floor(T / 2^256) (upper 4 limbs of T).
    q_3  = floor((q_hi * mu) / 2^256) = q_hi + floor((q_hi * mu_lo) / 2^256).
    r    = T - q_3 * p (followed by conditional subtractions).

    Returns (result_mod_p, barrett_limb_muls, cond_subs).
    """
    q_hi_limbs = t_limbs[4:8]  # floor(T / 2^256), 4 limbs
    # Step 1: q_hi * mu_lo (4x4 = 16 limb muls)
    q_prod, muls1 = schoolbook_mul_limbs64(q_hi_limbs, mu_lo_limbs)
    q3 = from_limbs64(q_hi_limbs) + from_limbs64(q_prod[4:8])

    # Step 2: q3 * p (q3 < p < 2^256, so q3 fits in 4 limbs; 4x4 = 16 limb muls)
    q3_limbs = to_limbs64(q3, 4)
    q3p_limbs, muls2 = schoolbook_mul_limbs64(q3_limbs, p_limbs)
    r = from_limbs64(t_limbs) - from_limbs64(q3p_limbs)
    assert r >= 0

    cond_subs = 0
    while r >= p:
        r -= p
        cond_subs += 1
    return r, muls1 + muls2, cond_subs


# --- Method 3a: secp256k1 pseudo-Mersenne folding (p = 2^256 - c, c = 2^32 + 977) ---

SECP_C = (1 << 32) + 977


def secp256k1_pseudo_mersenne_reduce(t_limbs: list):
    """Division-free 2-fold pseudo-Mersenne reduction mod P_SECP.

    Fold 1: U = T_lo + T_hi * c  (4 limb muls of 64-bit limb by 33-bit c)
    Fold 2: V = U_lo + U_hi * c  (1 limb mul)
    Total: 5 limb muls, at most 1 conditional subtraction.
    """
    # Fold 1: multiply upper 4 limbs by SECP_C and add into lower 4 limbs
    u = [0] * 5
    carry = 0
    limb_muls = 0
    for i in range(4):
        s = t_limbs[i] + t_limbs[i + 4] * SECP_C + carry
        limb_muls += 1
        u[i] = s & MASK64
        carry = s >> 64
    u[4] = carry  # < 2^33

    # Fold 2: multiply carry limb u[4] by SECP_C and add into u[0..3]
    v = [0] * 5
    p_fold = u[4] * SECP_C
    limb_muls += 1
    carry = p_fold
    for i in range(4):
        s = u[i] + (carry & MASK64)
        v[i] = s & MASK64
        carry = (carry >> 64) + (s >> 64)
    v[4] = carry

    res = from_limbs64(v)
    cond_subs = 0
    if res >= P_SECP:
        res -= P_SECP
        cond_subs = 1
    return res, limb_muls, cond_subs


# --- Method 3b: NIST P-256 FIPS 186-4 Solinas 16-word (32-bit) folding ---

def p256_solinas_reduce(t_limbs: list):
    """Division-free, multiplication-free FIPS 186-4 Solinas reduction mod P_P256.

    0 limb multiplications! Uses exact 16 x 32-bit word permutations and
    signed 256-bit additions/subtractions, followed by conditional adjustments
    (at most 4 conditional subs or adds of P_P256).
    """
    t = from_limbs64(t_limbs)
    c = [(t >> (32 * i)) & MASK32 for i in range(16)]

    def pack32(w7, w6, w5, w4, w3, w2, w1, w0):
        return (
            (w7 << 224) | (w6 << 192) | (w5 << 160) | (w4 << 128) |
            (w3 << 96)  | (w2 << 64)  | (w1 << 32)  | w0
        )

    s1 = pack32(c[7],  c[6],  c[5],  c[4],  c[3],  c[2],  c[1],  c[0])
    s2 = pack32(c[15], c[14], c[13], c[12], c[11], 0,     0,     0)
    s3 = pack32(0,     c[15], c[14], c[13], c[12], 0,     0,     0)
    s4 = pack32(c[15], c[14], 0,     0,     0,     c[10], c[9],  c[8])
    s5 = pack32(c[8],  c[13], c[15], c[14], c[13], c[11], c[10], c[9])
    s6 = pack32(c[10], c[8],  0,     0,     0,     c[13], c[12], c[11])
    s7 = pack32(c[11], c[9],  0,     0,     c[15], c[14], c[13], c[12])
    s8 = pack32(c[12], 0,     c[10], c[9],  c[8],  c[15], c[14], c[13])
    s9 = pack32(c[13], 0,     c[11], c[10], c[9],  0,     c[15], c[14])

    acc = s1 + 2 * s2 + 2 * s3 + s4 + s5 - s6 - s7 - s8 - s9
    cond_subs = 0
    cond_adds = 0
    while acc >= P_P256:
        acc -= P_P256
        cond_subs += 1
    while acc < 0:
        acc += P_P256
        cond_adds += 1
    return acc, 0, cond_subs, cond_adds


def generate_test_pairs(name: str, p: int, count: int) -> list:
    """Generate deterministic test pairs including adversarial boundary values near p-1."""
    boundary = [
        (0, 0),
        (1, 1),
        (p - 1, p - 1),
        (p - 1, p - 2),
        (p - 2, p - 2),
        (p - 1, 1),
        ((1 << 255) - 1, p - 1),
        (p - 1, (1 << 128) - 1),
        ((p - 1) >> 1, p - 1),
        (p - 3, p - 5),
    ]
    pairs = list(boundary)
    idx = 0
    while len(pairs) < count:
        ha = hashlib.sha256(f"T-8012:{name}:a:{idx}".encode("ascii")).digest()
        hb = hashlib.sha256(f"T-8012:{name}:b:{idx}".encode("ascii")).digest()
        a = int.from_bytes(ha, "big") % p
        b = int.from_bytes(hb, "big") % p
        pairs.append((a, b))
        idx += 1
    return pairs[:count]


def main():
    t0 = time.monotonic()
    violations = 0

    out = {
        "task": "T-8012",
        "primes_tested": len(PRIMES),
        "pairs_per_prime": PAIRS_PER_PRIME,
        "total_pairs_tested": len(PRIMES) * PAIRS_PER_PRIME,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    total_exact_agreements = 0

    for name, p in PRIMES:
        if not (is_prime(p) and p.bit_length() == 256):
            violations += 1

        p_limbs_m, n0_prime, r2_mod_p = montgomery_precomp(p)
        _mu, mu_lo_limbs, p_limbs_b = barrett_precomp(p)

        # Verify Montgomery constant n0_prime * p == -1 mod 2^64
        if ((p * n0_prime + 1) & MASK64) != 0:
            violations += 1

        pairs = generate_test_pairs(name, p, PAIRS_PER_PRIME)

        redc_ok = 0
        barrett_ok = 0
        special_ok = 0

        redc_muls_const = None
        barrett_muls_const = None
        special_muls_const = None

        redc_max_subs = 0
        redc_total_subs = 0
        barrett_max_subs = 0
        barrett_total_subs = 0
        special_max_subs = 0
        special_max_adds = 0
        special_max_adjusts = 0

        for a, b in pairs:
            ref = (a * b) % p
            t_limbs, mul_muls = schoolbook_mul_limbs64(to_limbs64(a, 4), to_limbs64(b, 4))
            if mul_muls != 16:
                violations += 1

            # 1. Montgomery REDC round-trip: a_m = REDC(a*R^2), b_m = REDC(b*R^2),
            #    c_m = REDC(a_m * b_m), c = REDC(c_m)
            a_m, _, _, _ = montgomery_mul(a, r2_mod_p, p, p_limbs_m, n0_prime)
            b_m, _, _, _ = montgomery_mul(b, r2_mod_p, p, p_limbs_m, n0_prime)
            c_m, m_mul, m_redc, m_subs = montgomery_mul(a_m, b_m, p, p_limbs_m, n0_prime)
            c_out, _, _ = montgomery_redc_limbs64(to_limbs64(c_m, 8), p, p_limbs_m, n0_prime)
            if c_out == ref:
                redc_ok += 1
            else:
                violations += 1
            redc_muls_const = m_redc
            redc_max_subs = max(redc_max_subs, m_subs)
            redc_total_subs += m_subs

            # 2. Barrett reduction on T = a * b
            b_out, b_muls, b_subs = barrett_reduce_limbs64(t_limbs, p, mu_lo_limbs, p_limbs_b)
            if b_out == ref:
                barrett_ok += 1
            else:
                violations += 1
            barrett_muls_const = b_muls
            barrett_max_subs = max(barrett_max_subs, b_subs)
            barrett_total_subs += b_subs

            # 3. Special folding (secp256k1 pseudo-Mersenne / P-256 Solinas)
            if name == "secp256k1":
                s_out, s_muls, s_subs = secp256k1_pseudo_mersenne_reduce(t_limbs)
                if s_out == ref:
                    special_ok += 1
                else:
                    violations += 1
                special_muls_const = s_muls
                special_max_subs = max(special_max_subs, s_subs)
                special_max_adjusts = max(special_max_adjusts, s_subs)
            elif name == "p256":
                s_out, s_muls, s_subs, s_adds = p256_solinas_reduce(t_limbs)
                if s_out == ref:
                    special_ok += 1
                else:
                    violations += 1
                special_muls_const = s_muls
                special_max_subs = max(special_max_subs, s_subs)
                special_max_adds = max(special_max_adds, s_adds)
                special_max_adjusts = max(special_max_adjusts, s_subs + s_adds)

            if c_out == ref and b_out == ref and (name == "p_rand" or s_out == ref):
                total_exact_agreements += 1

        print(
            f"{name:10s}: REDC {redc_ok}/1000 (redc_muls={redc_muls_const}, full_muls={16+redc_muls_const}, max_subs={redc_max_subs}) | "
            f"Barrett {barrett_ok}/1000 (red_muls={barrett_muls_const}, full_muls={16+barrett_muls_const}, max_subs={barrett_max_subs}) | "
            + (f"Folding {special_ok}/1000 (red_muls={special_muls_const}, full_muls={16+special_muls_const}, max_subs={special_max_subs}, max_adds={special_max_adds})"
               if name != "p_rand" else "Folding N/A (unstructured random prime)")
        )

        out[f"{name}_redc_exact_matches"] = redc_ok
        out[f"{name}_redc_reduction_limb_muls"] = redc_muls_const
        out[f"{name}_redc_total_mul_limb_muls"] = 16 + redc_muls_const
        out[f"{name}_redc_max_cond_subs"] = redc_max_subs
        out[f"{name}_redc_total_cond_subs"] = redc_total_subs

        out[f"{name}_barrett_exact_matches"] = barrett_ok
        out[f"{name}_barrett_reduction_limb_muls"] = barrett_muls_const
        out[f"{name}_barrett_total_mul_limb_muls"] = 16 + barrett_muls_const
        out[f"{name}_barrett_max_cond_subs"] = barrett_max_subs
        out[f"{name}_barrett_total_cond_subs"] = barrett_total_subs

        if name != "p_rand":
            out[f"{name}_folding_exact_matches"] = special_ok
            out[f"{name}_folding_reduction_limb_muls"] = special_muls_const
            out[f"{name}_folding_total_mul_limb_muls"] = 16 + special_muls_const
            out[f"{name}_folding_max_cond_subs"] = special_max_subs
            out[f"{name}_folding_max_cond_adds"] = special_max_adds
            out[f"{name}_folding_max_cond_adjusts"] = special_max_adjusts

    out["total_exact_agreements"] = total_exact_agreements
    out["p_rand_hex"] = hex(P_RAND)
    out["violations"] = violations
    out["ok"] = (violations == 0 and total_exact_agreements == len(PRIMES) * PAIRS_PER_PRIME)

    elapsed = time.monotonic() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
