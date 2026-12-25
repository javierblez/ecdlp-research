#!/usr/bin/env python3
"""
Falsifiable verification for T-8595:
Exact modular square-root algorithms for elliptic-curve compressed point
decompression across three 256-bit primes in the three congruence classes:
  (a) secp256k1  (p = 2^256 - 2^32 - 977 == 3 mod 4):   1-exp y = a^((p+1)/4)
  (b) Curve25519 (p = 2^255 - 19 == 5 mod 8):           1-exp Atkin/Euler y = a^((p+3)/8) * {1, sqrt(-1)}
  (c) Pallas     (p == 1 mod 2^32, v_2(p-1) = 32):      Tonelli-Shanks

For each curve:
  - Certifies curve parameters inline & unreduced [r]G = O, [r-1]G = -G.
  - Tests 200 deterministic valid compressed points (exact 33-byte compress ->
    decompress round-trip with y-parity bit, plus y=0 edge case).
  - Tests 100 deterministic invalid x-coordinates (non-residues, independently
    confirmed by Euler criterion) verifying 100% rejection.
  - Compares exact instrumented modular multiplication & squaring counts across
    all three congruence classes under an identical binary mod-pow primitive.

Pure Python stdlib only; deterministic seeds; all parameters inline.
"""

import json
import random
import sys
import time


# ---------------------------------------------------------------------------
# Exact inline parameters for secp256k1, Curve25519 (Montgomery), and Pallas
# ---------------------------------------------------------------------------

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

C25519_P = (1 << 255) - 19
C25519_A = 486662
C25519_R = (1 << 252) + 27742317777372353535851937790883648493
C25519_G = (
    9,
    14781619447589544791020593568409986887264606134616475288964881837755586237401,
)
C25519_SQRT_M1 = pow(2, (C25519_P - 1) // 4, C25519_P)

PALLAS_P = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
PALLAS_B = 5
PALLAS_R = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
PALLAS_G = (PALLAS_P - 1, 2)
PALLAS_Z = 5  # canonical quadratic non-residue mod PALLAS_P


# ---------------------------------------------------------------------------
# Instrumented modular arithmetic (exact M and S counting)
# ---------------------------------------------------------------------------

def mod_pow_counted(base, exp, p, ops):
    """Left-to-right binary square-and-multiply counting exact S and M."""
    base %= p
    if exp == 0:
        return 1
    res = base
    bits = exp.bit_length()
    for shift in range(bits - 2, -1, -1):
        res = (res * res) % p
        ops["sq"] += 1
        if (exp >> shift) & 1:
            res = (res * base) % p
            ops["mul"] += 1
    return res


def sqrt_mod_3mod4(a, p):
    """Exact square root for p == 3 (mod 4): y = a^((p+1)/4) mod p."""
    ops = {"mul": 0, "sq": 0}
    a %= p
    if a == 0:
        return 0, ops
    y = mod_pow_counted(a, (p + 1) // 4, p, ops)
    check = (y * y) % p
    ops["sq"] += 1
    if check == a:
        return y, ops
    return None, ops


def sqrt_mod_5mod8_atkin_euler(a, p, sqrt_m1):
    """Exact 1-exp square root for p == 5 (mod 8): y = a^((p+3)/8), adjust by sqrt(-1)."""
    ops = {"mul": 0, "sq": 0}
    a %= p
    if a == 0:
        return 0, ops
    y = mod_pow_counted(a, (p + 3) // 8, p, ops)
    y2 = (y * y) % p
    ops["sq"] += 1
    if y2 == a:
        return y, ops
    if y2 == (-a) % p:
        y = (y * sqrt_m1) % p
        ops["mul"] += 1
        # Verify post-adjustment
        if (y * y) % p == a:
            ops["sq"] += 1
            return y, ops
    return None, ops


def sqrt_mod_5mod8_atkin_classic(a, p):
    """Classic Atkin formula for p == 5 (mod 8): b=(2a)^((p-5)/8), i=2ab^2, y=ab(i-1)."""
    ops = {"mul": 0, "sq": 0}
    a %= p
    if a == 0:
        return 0, ops
    two_a = (2 * a) % p
    b = mod_pow_counted(two_a, (p - 5) // 8, p, ops)
    b2 = (b * b) % p
    ops["sq"] += 1
    i = (two_a * b2) % p
    ops["mul"] += 1
    ab = (a * b) % p
    ops["mul"] += 1
    y = (ab * (i - 1)) % p
    ops["mul"] += 1
    if (y * y) % p == a:
        ops["sq"] += 1
        return y, ops
    return None, ops


def make_tonelli_shanks_params(p, z):
    """Precompute (S, Q, c0 = z^Q mod p) for p - 1 = 2^S * Q with Q odd."""
    assert pow(z, (p - 1) // 2, p) == p - 1
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    c0 = pow(z, q, p)
    return s, q, c0


def sqrt_mod_tonelli_shanks(a, p, ts_params):
    """Exact Tonelli-Shanks square root for p == 1 (mod 8) using 1-exp init a^((Q-1)/2)."""
    ops = {"mul": 0, "sq": 0}
    a %= p
    if a == 0:
        return 0, ops
    S, Q, c = ts_params

    # Single exponentiation computes both r = a^((Q+1)/2) and t = a^Q
    x0 = mod_pow_counted(a, (Q - 1) // 2, p, ops)
    r = (a * x0) % p
    ops["mul"] += 1
    t = (r * x0) % p
    ops["mul"] += 1

    m = S
    while t != 1:
        # Find least i in 1..m-1 with t^(2^i) == 1
        i = 0
        temp = t
        while temp != 1:
            temp = (temp * temp) % p
            ops["sq"] += 1
            i += 1
            if i == m:
                # Non-residue detected!
                return None, ops
        # b = c^(2^(m - i - 1))
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
            ops["sq"] += 1
        b2 = (b * b) % p
        ops["sq"] += 1
        r = (r * b) % p
        ops["mul"] += 1
        t = (t * b2) % p
        ops["mul"] += 1
        c = b2
        m = i

    # Final verification
    if (r * r) % p == a:
        ops["sq"] += 1
        return r, ops
    return None, ops


# ---------------------------------------------------------------------------
# Curve arithmetic (Weierstrass a=0 and Montgomery) + unreduced order checks
# ---------------------------------------------------------------------------

def weier_add_a0(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mont_add(P1, P2, A, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    u1, v1 = P1
    u2, v2 = P2
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + 2 * A * u1 + 1) * pow(2 * v1, -1, p)) % p
    else:
        lam = ((v2 - v1) * pow(u2 - u1, -1, p)) % p
    u3 = (lam * lam - A - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def scalar_mul_unreduced(k, G, add_fn):
    """Unreduced binary double-and-add (NO k %= r)."""
    R = None
    Q = G
    while k > 0:
        if k & 1:
            R = add_fn(R, Q)
        Q = add_fn(Q, Q)
        k >>= 1
    return R


def build_dbl_table(G, add_fn, bits=256):
    tab = [G]
    for _ in range(bits - 1):
        tab.append(add_fn(tab[-1], tab[-1]))
    return tab


def fast_mul_from_tab(k, tab, add_fn):
    R = None
    bit = 0
    while k > 0:
        if k & 1:
            R = add_fn(R, tab[bit])
        k >>= 1
        bit += 1
    return R


# ---------------------------------------------------------------------------
# Compressed point encoding/decoding (33-byte SEC1 style: parity || x)
# ---------------------------------------------------------------------------

def compress_point(pt):
    x, y = pt
    prefix = 0x02 | (y & 1)
    return bytes([prefix]) + x.to_bytes(32, "big")


def decompress_point(comp_bytes, p, rhs_fn, sqrt_fn):
    assert len(comp_bytes) == 33 and comp_bytes[0] in (0x02, 0x03)
    want_odd = comp_bytes[0] & 1
    x = int.from_bytes(comp_bytes[1:], "big")
    if x >= p:
        return None, {"mul": 0, "sq": 0}
    rhs = rhs_fn(x)
    y, ops = sqrt_fn(rhs)
    if y is None:
        return None, ops
    if (y & 1) != want_odd and y != 0:
        y = p - y
    return (x, y), ops


def run_curve_suite(name, p, r, G, add_fn, rhs_fn, sqrt_fn, rng, alt_sqrt_fn=None):
    # 1. Certify G on curve and unreduced [r]G = O, [r-1]G = -G
    assert (G[1] * G[1]) % p == rhs_fn(G[0])
    rG = scalar_mul_unreduced(r, G, add_fn)
    rm1G = scalar_mul_unreduced(r - 1, G, add_fn)
    order_ok = (rG is None) and (rm1G == (G[0], (-G[1]) % p))
    assert order_ok, f"Order check failed for {name}"

    tab = build_dbl_table(G, add_fn, bits=256)

    # 2. 200 valid compressed points (ensure both even & odd y parities covered)
    valid_n = 200
    valid_ok = 0
    alt_valid_ok = 0
    even_y_cnt = 0
    odd_y_cnt = 0
    res_totals = []
    res_muls = []
    res_sqs = []

    for _ in range(valid_n):
        k = rng.randrange(1, r)
        pt = fast_mul_from_tab(k, tab, add_fn)
        assert pt is not None
        if pt[1] & 1:
            odd_y_cnt += 1
        else:
            even_y_cnt += 1
        comp = compress_point(pt)
        rec, ops = decompress_point(comp, p, rhs_fn, sqrt_fn)
        if rec == pt and (rec[1] * rec[1]) % p == rhs_fn(rec[0]):
            valid_ok += 1
        res_muls.append(ops["mul"])
        res_sqs.append(ops["sq"])
        res_totals.append(ops["mul"] + ops["sq"])
        if alt_sqrt_fn is not None:
            rec2, _ = decompress_point(comp, p, rhs_fn, alt_sqrt_fn)
            if rec2 == pt:
                alt_valid_ok += 1

    # Edge case: sqrt(0) = 0
    y0, _ = sqrt_fn(0)
    zero_ok = (y0 == 0)

    # 3. 100 invalid x-coordinates (quadratic non-residues verified via Euler criterion)
    nonres_n = 100
    nonres_rejected = 0
    alt_nonres_rejected = 0
    nonres_totals = []
    tested_nr = 0
    while tested_nr < nonres_n:
        x = rng.randrange(1, p)
        rhs = rhs_fn(x)
        if rhs == 0 or pow(rhs, (p - 1) // 2, p) != p - 1:
            continue
        tested_nr += 1
        comp = bytes([0x02]) + x.to_bytes(32, "big")
        rec, ops = decompress_point(comp, p, rhs_fn, sqrt_fn)
        if rec is None:
            nonres_rejected += 1
        nonres_totals.append(ops["mul"] + ops["sq"])
        if alt_sqrt_fn is not None:
            rec2, _ = decompress_point(comp, p, rhs_fn, alt_sqrt_fn)
            if rec2 is None:
                alt_nonres_rejected += 1

    return {
        "order_ok": order_ok,
        "valid_ok": valid_ok,
        "even_y_cnt": even_y_cnt,
        "odd_y_cnt": odd_y_cnt,
        "zero_ok": zero_ok,
        "nonres_rejected": nonres_rejected,
        "alt_valid_ok": alt_valid_ok,
        "alt_nonres_rejected": alt_nonres_rejected,
        "avg_res_mul": round(sum(res_muls) / len(res_muls), 2),
        "avg_res_sq": round(sum(res_sqs) / len(res_sqs), 2),
        "avg_res_total": round(sum(res_totals) / len(res_totals), 2),
        "min_res_total": min(res_totals),
        "max_res_total": max(res_totals),
        "avg_nonres_total": round(sum(nonres_totals) / len(nonres_totals), 2),
    }


def main():
    t0 = time.perf_counter()

    # Check congruence classes and precomputed constants
    assert SECP_P % 4 == 3
    assert C25519_P % 8 == 5
    assert (C25519_SQRT_M1 * C25519_SQRT_M1) % C25519_P == C25519_P - 1
    assert PALLAS_P % 8 == 1
    ts_params = make_tonelli_shanks_params(PALLAS_P, PALLAS_Z)
    assert ts_params[0] == 32

    rng = random.Random(85952026)

    secp = run_curve_suite(
        "secp256k1",
        SECP_P,
        SECP_R,
        SECP_G,
        lambda A, B: weier_add_a0(A, B, SECP_P),
        lambda x: (x * x * x + SECP_B) % SECP_P,
        lambda a: sqrt_mod_3mod4(a, SECP_P),
        rng,
    )

    c25519 = run_curve_suite(
        "Curve25519",
        C25519_P,
        C25519_R,
        C25519_G,
        lambda A, B: mont_add(A, B, C25519_A, C25519_P),
        lambda u: (u * u * u + C25519_A * u * u + u) % C25519_P,
        lambda a: sqrt_mod_5mod8_atkin_euler(a, C25519_P, C25519_SQRT_M1),
        rng,
        alt_sqrt_fn=lambda a: sqrt_mod_5mod8_atkin_classic(a, C25519_P),
    )

    pallas = run_curve_suite(
        "Pallas",
        PALLAS_P,
        PALLAS_R,
        PALLAS_G,
        lambda A, B: weier_add_a0(A, B, PALLAS_P),
        lambda x: (x * x * x + PALLAS_B) % PALLAS_P,
        lambda a: sqrt_mod_tonelli_shanks(a, PALLAS_P, ts_params),
        rng,
    )

    elapsed = time.perf_counter() - t0

    ratio_c25519_vs_secp = round(c25519["avg_res_total"] / secp["avg_res_total"], 4)
    ratio_pallas_vs_secp = round(pallas["avg_res_total"] / secp["avg_res_total"], 4)
    ratio_pallas_max_vs_secp = round(pallas["max_res_total"] / secp["avg_res_total"], 4)

    all_ok = (
        secp["order_ok"] and secp["valid_ok"] == 200 and secp["nonres_rejected"] == 100 and secp["zero_ok"]
        and c25519["order_ok"] and c25519["valid_ok"] == 200 and c25519["nonres_rejected"] == 100 and c25519["zero_ok"]
        and c25519["alt_valid_ok"] == 200 and c25519["alt_nonres_rejected"] == 100
        and pallas["order_ok"] and pallas["valid_ok"] == 200 and pallas["nonres_rejected"] == 100 and pallas["zero_ok"]
        and ratio_pallas_vs_secp < 2.5
        and ratio_pallas_max_vs_secp < 2.5
    )

    out = {
        "task": "T-8595",
        "secp_p_mod8": SECP_P % 8,
        "secp_order_ok": secp["order_ok"],
        "secp_valid_passed": secp["valid_ok"],
        "secp_nonres_rejected": secp["nonres_rejected"],
        "secp_zero_ok": secp["zero_ok"],
        "secp_avg_res_mul": secp["avg_res_mul"],
        "secp_avg_res_sq": secp["avg_res_sq"],
        "secp_avg_res_total": secp["avg_res_total"],
        "secp_avg_nonres_total": secp["avg_nonres_total"],
        "c25519_p_mod8": C25519_P % 8,
        "c25519_order_ok": c25519["order_ok"],
        "c25519_valid_passed": c25519["valid_ok"],
        "c25519_nonres_rejected": c25519["nonres_rejected"],
        "c25519_atkin_classic_valid_passed": c25519["alt_valid_ok"],
        "c25519_atkin_classic_nonres_rejected": c25519["alt_nonres_rejected"],
        "c25519_zero_ok": c25519["zero_ok"],
        "c25519_avg_res_mul": c25519["avg_res_mul"],
        "c25519_avg_res_sq": c25519["avg_res_sq"],
        "c25519_avg_res_total": c25519["avg_res_total"],
        "c25519_avg_nonres_total": c25519["avg_nonres_total"],
        "pallas_p_mod8": PALLAS_P % 8,
        "pallas_v2_p_minus_1": ts_params[0],
        "pallas_order_ok": pallas["order_ok"],
        "pallas_valid_passed": pallas["valid_ok"],
        "pallas_nonres_rejected": pallas["nonres_rejected"],
        "pallas_zero_ok": pallas["zero_ok"],
        "pallas_avg_res_mul": pallas["avg_res_mul"],
        "pallas_avg_res_sq": pallas["avg_res_sq"],
        "pallas_avg_res_total": pallas["avg_res_total"],
        "pallas_min_res_total": pallas["min_res_total"],
        "pallas_max_res_total": pallas["max_res_total"],
        "pallas_avg_nonres_total": pallas["avg_nonres_total"],
        "ratio_c25519_vs_secp": ratio_c25519_vs_secp,
        "ratio_pallas_vs_secp": ratio_pallas_vs_secp,
        "ratio_pallas_max_vs_secp": ratio_pallas_max_vs_secp,
        "all_checks_passed": all_ok,
    }

    print(f"Completed T-8595 verification in {elapsed:.2f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
