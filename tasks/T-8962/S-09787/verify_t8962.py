#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier and benchmark for T-8962:
RFC 7748 Curve25519 Montgomery ladder vs. RFC 8032 Ed25519 extended twisted
Edwards (dbl-2008-hwcd + add-2008-hwcd-3) equivalence and timing over
p = 2^255 - 19.

Verifies:
  - p = 2^255 - 19 prime, subgroup order L prime, strictly unreduced
    [L]B = (0, 1) and [L-1]B = (-u_G, v_G) on Ed25519;
  - RFC 7748 X25519 test vector 1 and RFC 8032 base point (u_G, v_G = 4/5);
  - 100/100 exact birational equality
      x(k * G_Mont) == (1 + v(k * G_Ed)) * (1 - v(k * G_Ed))^{-1} (mod p)
    across 100 seeded random 255-bit scalars k in [2^254, 2^255 - 1];
  - exact field multiplication, squaring, and small-constant multiplication
    counts per scalar mul;
  - clean uninstrumented interleaved wall-clock timings and speedup ratio.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
summary table + timings on stderr.
"""
import json
import random
import sys
import time

SEED = 8962
N_SCALARS = 100

P = (1 << 255) - 19
L_ORD = (1 << 252) + 27742317777372353535851937790883648493
A24 = 121665  # (486662 - 2) // 4
MONT_A = 486662
X_G = 9

D_ED = (-121665 * pow(121666, -1, P)) % P
K2D_ED = (2 * D_ED) % P
V_G = (4 * pow(5, -1, P)) % P
EXPECTED_U_G = 0x216936D3CD6E53FEC0A4E231FDD6DC5C692CC7609525A7B2C9562D608F25D51A

# RFC 7748 Section 6.1 Test Vector 1 (hex scalar -> expected u-coordinate)
RFC7748_TV1_SCALAR_HEX = "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4"
RFC7748_TV1_U_HEX = "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"
RFC7748_TV1_OUT_HEX = "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"


def is_probable_prime(n):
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


def recover_ed25519_u(v):
    """Recover even u >= 0 with -u^2 + v^2 = 1 + d*u^2*v^2 mod p (p = 5 mod 8)."""
    num = (v * v - 1) % P
    den = (D_ED * v * v + 1) % P
    u2 = (num * pow(den, -1, P)) % P
    u = pow(u2, (P + 3) // 8, P)
    if (u * u) % P != u2:
        sqrt_m1 = pow(2, (P - 1) // 4, P)
        u = (u * sqrt_m1) % P
    if (u * u) % P != u2:
        raise RuntimeError("no square root for Ed25519 u")
    if u & 1:
        u = P - u
    return u


def ed_on_curve(u, v):
    u2 = (u * u) % P
    v2 = (v * v) % P
    return ((-u2 + v2) - (1 + D_ED * u2 * v2)) % P == 0


def mont_birational_x(v):
    """Map Ed25519 v-coordinate to Curve25519 Montgomery x = (1 + v)/(1 - v) mod p."""
    return ((1 + v) * pow((1 - v) % P, -1, P)) % P


# ---------------------------------------------------------------------------
# Clean uninstrumented RFC 7748 Montgomery ladder (for fair wall-clock timing)
# ---------------------------------------------------------------------------
def mont_ladder_x25519(k, u_in, bits=255):
    """RFC 7748 Section 5 constant-time Montgomery ladder (5M + 1C + 4S / bit)."""
    p = P
    a24 = A24
    x_1 = u_in % p
    x_2 = 1
    z_2 = 0
    x_3 = x_1
    z_3 = 1
    swap = 0
    for t in range(bits - 1, -1, -1):
        k_t = (k >> t) & 1
        swap ^= k_t
        if swap:
            x_2, x_3 = x_3, x_2
            z_2, z_3 = z_3, z_2
        swap = k_t

        A = (x_2 + z_2) % p
        AA = (A * A) % p
        B = (x_2 - z_2) % p
        BB = (B * B) % p
        E = (AA - BB) % p
        C = (x_3 + z_3) % p
        D = (x_3 - z_3) % p
        DA = (D * A) % p
        CB = (C * B) % p
        s1 = DA + CB
        s2 = DA - CB
        x_3 = (s1 * s1) % p
        z_3 = (x_1 * ((s2 * s2) % p)) % p
        x_2 = (AA * BB) % p
        z_2 = (E * (AA + a24 * E)) % p

    if swap:
        x_2, x_3 = x_3, x_2
        z_2, z_3 = z_3, z_2
    return (x_2 * pow(z_2, -1, p)) % p if z_2 != 0 else 0


# ---------------------------------------------------------------------------
# Clean uninstrumented RFC 8032 Ed25519 extended coords (for fair timing)
# Using EFD dbl-2008-hwcd (4M + 4S) and add-2008-hwcd-3 (8M, pre-scaled k2d*T2)
# ---------------------------------------------------------------------------
def ed_dbl_hwcd(X1, Y1, Z1, T1):
    """EFD dbl-2008-hwcd for a = -1: 4M + 4S."""
    p = P
    A = (X1 * X1) % p
    B = (Y1 * Y1) % p
    C = ((Z1 * Z1) << 1) % p
    xy = X1 + Y1
    E = (xy * xy - A - B) % p
    G = (B - A) % p
    F = (G - C) % p
    H = (-A - B) % p
    X3 = (E * F) % p
    Y3 = (G * H) % p
    T3 = (E * H) % p
    Z3 = (F * G) % p
    return (X3, Y3, Z3, T3)


def ed_add_hwcd3(X1, Y1, Z1, T1, YmX2, YpX2, Z2_2, k2d_T2):
    """EFD add-2008-hwcd-3 for a = -1 with precomputed (Y2-X2, Y2+X2, 2*Z2, 2d*T2): 8M."""
    p = P
    A = ((Y1 - X1) * YmX2) % p
    B = ((Y1 + X1) * YpX2) % p
    C = (T1 * k2d_T2) % p
    D = (Z1 * Z2_2) % p
    E = (B - A) % p
    F = (D - C) % p
    G = (D + C) % p
    H = (B + A) % p
    X3 = (E * F) % p
    Y3 = (G * H) % p
    T3 = (E * H) % p
    Z3 = (F * G) % p
    return (X3, Y3, Z3, T3)


def ed_prepare_base(u, v):
    """Precompute static extended representation (Y-X, Y+X, 2*Z, 2d*T) for base point."""
    t = (u * v) % P
    return ((v - u) % P, (v + u) % P, 2, (K2D_ED * t) % P)


def ed_mul_binary_unreduced(k, base_aff, base_precomp):
    """Strictly unreduced MSB-first binary double-and-add on Ed25519 extended coords."""
    if k == 0:
        return (0, 1)
    u, v = base_aff
    YmX2, YpX2, Z2_2, k2d_T2 = base_precomp
    X = Y = Z = T = None
    for i in range(k.bit_length() - 1, -1, -1):
        if X is not None:
            X, Y, Z, T = ed_dbl_hwcd(X, Y, Z, T)
        if (k >> i) & 1:
            if X is None:
                X, Y, Z, T = u, v, 1, (u * v) % P
            else:
                X, Y, Z, T = ed_add_hwcd3(X, Y, Z, T, YmX2, YpX2, Z2_2, k2d_T2)
    if X is None:
        return (0, 1)
    zi = pow(Z, -1, P)
    return ((X * zi) % P, (Y * zi) % P)


# ---------------------------------------------------------------------------
# Exact field-operation counters (separate from wall-clock timing path)
# ---------------------------------------------------------------------------
def count_mont_ops(k, bits=255):
    """Per RFC 7748 step: 5 general M + 1 small-const C (a24*E) + 4 S; + 1 final M + 1 inv."""
    muls = 5 * bits + 1
    cmuls = 1 * bits
    sqrs = 4 * bits
    return muls, cmuls, sqrs, 1


def count_ed_binary_ops(k):
    """Exact field-op counts for binary double-and-add (dbl-2008-hwcd 4M+4S, add-2008-hwcd-3 8M)."""
    if k == 0:
        return 0, 0, 0, 0, 0, 0
    nbits = k.bit_length()
    dbls = nbits - 1
    adds = k.bit_count() - 1  # MSB initializes accumulator without an add
    muls = 4 * dbls + 8 * adds + 2  # +2 for final X*zi, Y*zi
    sqrs = 4 * dbls
    return dbls, adds, muls, sqrs, 1


def decode_le_hex(h):
    return int.from_bytes(bytes.fromhex(h), "little")


def clamp_x25519(k):
    b = bytearray(k.to_bytes(32, "little"))
    b[0] &= 248
    b[31] &= 127
    b[31] |= 64
    return int.from_bytes(b, "little")


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify Curve25519 / Ed25519 parameters, base points, order, and RFC 7748 TV1
    p_prime = is_probable_prime(P)
    l_prime = is_probable_prime(L_ORD)
    u_g = recover_ed25519_u(V_G)
    u_g_matches_rfc = (u_g == EXPECTED_U_G)
    base_on_ed = ed_on_curve(u_g, V_G)
    base_birational_ok = (mont_birational_x(V_G) == X_G)
    # Check Montgomery curve equation at x_G = 9: 9^3 + 486662*9^2 + 9 is a QR mod p
    rhs_mont_g = (pow(X_G, 3, P) + MONT_A * X_G * X_G + X_G) % P
    mont_base_qr_ok = (pow(rhs_mont_g, (P - 1) // 2, P) == 1)

    base_aff = (u_g, V_G)
    base_precomp = ed_prepare_base(u_g, V_G)

    # Strictly unreduced order checks: [L]B = (0, 1) and [L-1]B = (-u_g, v_g)
    lB = ed_mul_binary_unreduced(L_ORD, base_aff, base_precomp)
    lm1B = ed_mul_binary_unreduced(L_ORD - 1, base_aff, base_precomp)
    unreduced_lB_id = (lB == (0, 1))
    unreduced_lm1B_neg = (lm1B == ((-u_g) % P, V_G))

    # RFC 7748 Section 6.1 Test Vector 1
    tv1_k = clamp_x25519(decode_le_hex(RFC7748_TV1_SCALAR_HEX))
    tv1_u = decode_le_hex(RFC7748_TV1_U_HEX) & ((1 << 255) - 1)
    tv1_expected = decode_le_hex(RFC7748_TV1_OUT_HEX)
    tv1_got = mont_ladder_x25519(tv1_k, tv1_u, bits=255)
    rfc7748_tv1_ok = (tv1_got == tv1_expected)

    setup_ok = (
        p_prime and l_prime and u_g_matches_rfc and base_on_ed
        and base_birational_ok and mont_base_qr_ok
        and unreduced_lB_id and unreduced_lm1B_neg and rfc7748_tv1_ok
    )
    if not setup_ok:
        violations += 1

    # 2. Generate 100 seeded random 255-bit scalars in [2^254, 2^255 - 1]
    rng = random.Random(SEED)
    scalars = []
    seen = set()
    while len(scalars) < N_SCALARS:
        k = rng.randrange(1 << 254, 1 << 255)
        if k in seen or (k % L_ORD) == 0:
            continue
        seen.add(k)
        scalars.append(k)

    # Warm up both clean paths outside timing
    mont_ladder_x25519(scalars[0], X_G, bits=255)
    ed_mul_binary_unreduced(scalars[0], base_aff, base_precomp)

    # 3. Verify 100/100 birational equivalence & collect clean interleaved timings
    birational_matches = 0
    ed_on_curve_ok = 0

    mont_muls_tot = mont_cmuls_tot = mont_sqrs_tot = 0
    ed_dbls_tot = ed_adds_tot = ed_muls_tot = ed_sqrs_tot = 0

    wall_mont = 0.0
    wall_ed = 0.0

    for idx, k in enumerate(scalars):
        if idx % 2 == 0:
            ts = time.perf_counter()
            x_mont = mont_ladder_x25519(k, X_G, bits=255)
            tm = time.perf_counter()
            u_ed, v_ed = ed_mul_binary_unreduced(k, base_aff, base_precomp)
            te = time.perf_counter()
            wall_mont += (tm - ts)
            wall_ed += (te - tm)
        else:
            ts = time.perf_counter()
            u_ed, v_ed = ed_mul_binary_unreduced(k, base_aff, base_precomp)
            te = time.perf_counter()
            x_mont = mont_ladder_x25519(k, X_G, bits=255)
            tm = time.perf_counter()
            wall_ed += (te - ts)
            wall_mont += (tm - te)

        if ed_on_curve(u_ed, v_ed):
            ed_on_curve_ok += 1
        else:
            violations += 1

        x_from_ed = mont_birational_x(v_ed)
        if x_mont == x_from_ed:
            birational_matches += 1
        else:
            violations += 1

        mm, mc, ms, _ = count_mont_ops(k, bits=255)
        mont_muls_tot += mm
        mont_cmuls_tot += mc
        mont_sqrs_tot += ms

        ed_d, ed_a, em, es, _ = count_ed_binary_ops(k)
        ed_dbls_tot += ed_d
        ed_adds_tot += ed_a
        ed_muls_tot += em
        ed_sqrs_tot += es

    mean_mont_muls = mont_muls_tot / N_SCALARS
    mean_mont_cmuls = mont_cmuls_tot / N_SCALARS
    mean_mont_sqrs = mont_sqrs_tot / N_SCALARS
    mean_mont_total_ms = mean_mont_muls + mean_mont_cmuls + mean_mont_sqrs
    mean_mont_no_const = mean_mont_muls + mean_mont_sqrs

    mean_ed_dbls = ed_dbls_tot / N_SCALARS
    mean_ed_adds = ed_adds_tot / N_SCALARS
    mean_ed_muls = ed_muls_tot / N_SCALARS
    mean_ed_sqrs = ed_sqrs_tot / N_SCALARS
    mean_ed_total_ms = mean_ed_muls + mean_ed_sqrs

    wall_speedup = wall_ed / wall_mont if wall_mont > 0 else 0.0
    mont_faster_ok = (wall_speedup > 1.0)
    birational_all_ok = (birational_matches == N_SCALARS and ed_on_curve_ok == N_SCALARS)

    ok = (
        violations == 0
        and setup_ok
        and birational_all_ok
        and mont_faster_ok
    )

    out = {
        "task": "T-8962",
        "seed": SEED,
        "p_hex": hex(P),
        "L_hex": hex(L_ORD),
        "p_prime_ok": p_prime,
        "L_prime_ok": l_prime,
        "base_u_matches_rfc8032_ok": u_g_matches_rfc,
        "base_on_ed25519_ok": base_on_ed,
        "base_birational_eq_9_ok": base_birational_ok,
        "mont_base_qr_ok": mont_base_qr_ok,
        "unreduced_LB_id_ok": unreduced_lB_id,
        "unreduced_Lm1B_neg_ok": unreduced_lm1B_neg,
        "rfc7748_tv1_ok": rfc7748_tv1_ok,
        "setup_ok": setup_ok,
        "scalars_tested": N_SCALARS,
        "birational_matches": birational_matches,
        "ed_on_curve_matches": ed_on_curve_ok,
        "birational_100_of_100_ok": birational_all_ok,
        "mont_steps_per_scalar": 255,
        "mont_mean_muls": round(mean_mont_muls, 4),
        "mont_mean_const_muls": round(mean_mont_cmuls, 4),
        "mont_mean_sqrs": round(mean_mont_sqrs, 4),
        "mont_mean_total_fops_with_const": round(mean_mont_total_ms, 4),
        "mont_mean_total_fops_no_const": round(mean_mont_no_const, 4),
        "ed_mean_doublings": round(mean_ed_dbls, 4),
        "ed_mean_additions": round(mean_ed_adds, 4),
        "ed_mean_muls": round(mean_ed_muls, 4),
        "ed_mean_sqrs": round(mean_ed_sqrs, 4),
        "ed_mean_total_fops": round(mean_ed_total_ms, 4),
        "algebraic_fop_ratio_with_const": round(mean_ed_total_ms / mean_mont_total_ms, 4),
        "algebraic_fop_ratio_no_const": round(mean_ed_total_ms / mean_mont_no_const, 4),
        "mont_faster_than_ed_binary_ok": mont_faster_ok,
        "hypothesis_verdict": "verified" if ok else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print(
        "| Method | Field M | Small-const C | Field S | Total M+S (+C) | Wall (100 scalars) | Speedup vs Ed25519 | Birational match |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )
    print(
        f"| Curve25519 Montgomery ladder (RFC 7748) | {mean_mont_muls:.1f} | {mean_mont_cmuls:.1f} | {mean_mont_sqrs:.1f} | "
        f"{mean_mont_no_const:.1f} ({mean_mont_total_ms:.1f}) | {wall_mont*1000:.2f} ms | {wall_speedup:.3f}x | {birational_matches}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"| Ed25519 extended binary (hwcd + hwcd-3) | {mean_ed_muls:.2f} | 0.0 | {mean_ed_sqrs:.1f} | "
        f"{mean_ed_total_ms:.2f} | {wall_ed*1000:.2f} ms | 1.000x | {birational_matches}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"Completed T-8962 in {elapsed:.3f}s; birational={birational_matches}/{N_SCALARS}, "
        f"wall_speedup={wall_speedup:.3f}x, algebraic_ratio={mean_ed_total_ms/mean_mont_total_ms:.3f}x "
        f"({mean_ed_total_ms/mean_mont_no_const:.3f}x excl a24), verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
