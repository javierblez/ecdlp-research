#!/usr/bin/env python3
"""
Self-contained pure-Python (stdlib-only) verifier for coordinate-level
pseudorandomness of [k]G on three certified prime-order elliptic curves:
  (a) secp256k1 (256-bit, j = 0)
  (b) NIST P-256 (256-bit, a = -3)
  (c) P32-Prime31 (32-bit, a = -3, b = 31, certified prime order h = 1)

Tests for N = 2,000 deterministic scalars per curve (6,000 total):
  - Exact 2x2 balanced stratification: 1,000 even / 1,000 odd AND
    1,000 low-half (k < r/2) / 1,000 high-half (k > r/2), with no negation pairs.
  - Every point Q_i = [k_i]G and Q_i^+ = [k_i + 1]G is verified to lie on E(F_p),
    and fixed-base Jacobian multiplication is cross-checked against affine
    double-and-add on deterministic audit indices.
  - Evaluates Legendre symbol chi_i = (x(Q_i) / p) and affine parity p_i = y(Q_i) mod 2.
  - Computes conditional means, biases, and two-sample Welch z-scores (plus
    one-sample z-scores and chi-square for k mod 3) conditioned on:
      (1) k mod 2
      (2) k mod 3 (all pairwise and one-vs-rest z-scores + 3-group chi^2)
      (3) k < r/2 (half-range / MSB split)
  - Computes lag-1 serial autocorrelation corr(x([k]G)/p, x([k+1]G)/p) on both:
      (A) the 2,000 sampled scalar pairs (k_i, k_i + 1), and
      (B) a 2,000-step consecutive orbit ([k_0 + j]G, [k_0 + j + 1]G).
  - Also records exact automorphism-orbit invariants (negation on all curves;
    GLV cube-root endomorphism on secp256k1) as structural sanity controls.

Emits a single structured JSON summary line prefixed with ECDLP_RESULT_JSON:.
"""

import hashlib
import json
import math
import time

SEED_DOMAIN = "T-7587-ecdlp-pseudorandomness-v1"
N_PER_CURVE = 2000
Z_THRESHOLD = 3.5
AUTOCORR_THRESHOLD = 3.0 / math.sqrt(N_PER_CURVE)


# ---------------------------------------------------------------------------
# Inline canonical prime-order curves
# ---------------------------------------------------------------------------
CURVES = [
    {
        "name": "secp256k1",
        "bits": 256,
        "family": "j=0 (CM D=-3)",
        "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
        "a": 0,
        "b": 7,
        "Gx": 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        "Gy": 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
        "r": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
        "glv_beta": 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE,
        "glv_lambda": 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72,
    },
    {
        "name": "NIST_P256",
        "bits": 256,
        "family": "a=-3 general j",
        "p": 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF,
        "a": 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFC,
        "b": 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
        "Gx": 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
        "Gy": 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
        "r": 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551,
    },
    {
        "name": "P32_Prime31",
        "bits": 32,
        "family": "a=-3 general j (32-bit)",
        "p": 4294967291,  # 2^32 - 5 (prime, p = 3 mod 4)
        "a": 4294967288,  # -3 mod p
        "b": 31,
        "Gx": 2,
        "Gy": 2174915433,
        "r": 4294959973,  # certified prime order (h = 1, t = 7319, non-anomalous)
    },
]


# ---------------------------------------------------------------------------
# Number theory and elliptic curve arithmetic (pure Python stdlib)
# ---------------------------------------------------------------------------
def is_probable_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for 32-bit integers, 20-base MR for 256-bit."""
    if n < 2:
        return False
    small_primes = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
        31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    )
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small_primes:
        if a >= n:
            continue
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


def on_curve(pt, a: int, b: int, p: int) -> bool:
    if pt is None:
        return False
    x, y = pt
    return (
        0 <= x < p
        and 0 <= y < p
        and (y * y - (x * x * x + a * x + b)) % p == 0
    )


def affine_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def affine_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = affine_add(R, Q, a, p)
        Q = affine_add(Q, Q, a, p)
        k >>= 1
    return R


def batch_invert(vals, p: int):
    """Montgomery's trick: invert len(vals) nonzero field elements with 1 pow()."""
    n = len(vals)
    if n == 0:
        return []
    prefix = [0] * n
    acc = 1
    for i, v in enumerate(vals):
        acc = (acc * v) % p
        prefix[i] = acc
    inv_acc = pow(acc, -1, p)
    res = [0] * n
    for i in range(n - 1, 0, -1):
        res[i] = (inv_acc * prefix[i - 1]) % p
        inv_acc = (inv_acc * vals[i]) % p
    res[0] = inv_acc
    return res


def jac_double(P, a: int, p: int):
    if P is None:
        return None
    X1, Y1, Z1 = P
    if Y1 == 0:
        return None
    Y1_sq = (Y1 * Y1) % p
    S = (4 * X1 * Y1_sq) % p
    if a == 0:
        M = (3 * X1 * X1) % p
    elif a == p - 3:
        Z1_sq = (Z1 * Z1) % p
        M = (3 * (X1 - Z1_sq) * (X1 + Z1_sq)) % p
    else:
        Z1_sq = (Z1 * Z1) % p
        M = (3 * X1 * X1 + a * Z1_sq * Z1_sq) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y1_sq * Y1_sq) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)


def jac_add_mixed(P, Q_aff, a: int, p: int):
    """Add Jacobian point P = (X1, Y1, Z1) and affine point Q_aff = (x2, y2)."""
    if Q_aff is None:
        return P
    x2, y2 = Q_aff
    if P is None:
        return (x2, y2, 1)
    X1, Y1, Z1 = P
    Z1_sq = (Z1 * Z1) % p
    U2 = (x2 * Z1_sq) % p
    S2 = (y2 * Z1_sq * Z1) % p
    if U2 == X1:
        if S2 == Y1:
            return jac_double(P, a, p)
        return None
    H = (U2 - X1) % p
    R = (S2 - Y1) % p
    H_sq = (H * H) % p
    H_cu = (H * H_sq) % p
    U1_H_sq = (X1 * H_sq) % p
    X3 = (R * R - H_cu - 2 * U1_H_sq) % p
    Y3 = (R * (U1_H_sq - X3) - Y1 * H_cu) % p
    Z3 = (Z1 * H) % p
    return (X3, Y3, Z3)


def build_radix16_table(G, a: int, p: int, bits: int):
    """Precompute table[w][d] = [d * 16^w]G in affine coords for 1 <= d <= 15."""
    n_windows = (bits + 3) // 4
    table = []
    base = G
    for _ in range(n_windows):
        row = [None] * 16
        row[1] = base
        cur = base
        for d in range(2, 16):
            cur = affine_add(cur, base, a, p)
            row[d] = cur
        table.append(row)
        # Advance base to 16 * base via 4 doublings
        nxt = base
        for _ in range(4):
            nxt = affine_add(nxt, nxt, a, p)
        base = nxt
    return table


def fixed_base_mul_jac(k: int, table, a: int, p: int):
    """Compute [k]G in Jacobian coordinates using radix-16 fixed-base table."""
    acc = None
    w = 0
    while k > 0:
        d = k & 0xF
        if d:
            acc = jac_add_mixed(acc, table[w][d], a, p)
        k >>= 4
        w += 1
    return acc


def jac_list_to_affine(jpts, p: int):
    """Convert a list of non-infinity Jacobian points to affine with 1 inversion."""
    assert all(pt is not None and (pt[2] % p) != 0 for pt in jpts)
    zs = [pt[2] for pt in jpts]
    invs = batch_invert(zs, p)
    out = []
    for (X, Y, _), zi in zip(jpts, invs):
        zi2 = (zi * zi) % p
        x = (X * zi2) % p
        y = (Y * zi2 * zi) % p
        out.append((x, y))
    return out


def legendre_symbol(x: int, p: int) -> int:
    x %= p
    if x == 0:
        return 0
    r = pow(x, (p - 1) >> 1, p)
    return 1 if r == 1 else -1


# ---------------------------------------------------------------------------
# Deterministic stratified scalar generation
# ---------------------------------------------------------------------------
def generate_stratified_scalars(curve_name: str, r: int, n_total: int = N_PER_CURVE):
    """
    Generate n_total = 2,000 deterministic distinct scalars in [1, r - 2]
    balanced into 4 equal cells of 500 each:
      - (low_half: k < r/2,  even: k % 2 == 0)
      - (low_half: k < r/2,  odd:  k % 2 == 1)
      - (high_half: k > r/2, even: k % 2 == 0)
      - (high_half: k > r/2, odd:  k % 2 == 1)
    Also forbids negation pairs (k + k' == r) so all 2,000 points are
    statistically independent without forced (x, +/-y) symmetry pairing,
    and avoids k == r - 1 so [k + 1]G != O for paired lag-1 autocorrelation.
    """
    assert n_total % 4 == 0
    per_cell = n_total // 4
    half = r // 2  # r is odd, so k <= half <=> k < r/2, and k > half <=> k > r/2
    n_bytes = (r.bit_length() + 7) // 8

    used = set()
    scalars = []
    cells = [
        ("low_even", 1, half, 0),
        ("low_odd", 1, half, 1),
        ("high_even", half + 1, r - 2, 0),
        ("high_odd", half + 1, r - 2, 1),
    ]
    for label, lo, hi, parity in cells:
        # Adjust endpoints to match desired parity
        lo_p = lo if (lo & 1) == parity else lo + 1
        hi_p = hi if (hi & 1) == parity else hi - 1
        count_avail = ((hi_p - lo_p) // 2) + 1
        assert count_avail >= per_cell

        collected = []
        counter = 0
        while len(collected) < per_cell:
            msg = f"{SEED_DOMAIN}|{curve_name}|{label}|{counter}".encode("ascii")
            digest = hashlib.sha256(msg).digest()
            raw = int.from_bytes(digest[:n_bytes], "big")
            # Rejection-free modulo bias check: reject if raw >= floor(2^(8*n_bytes)/count_avail)*count_avail
            limit = (1 << (8 * n_bytes)) - ((1 << (8 * n_bytes)) % count_avail)
            counter += 1
            if raw >= limit:
                continue
            idx = raw % count_avail
            k = lo_p + 2 * idx
            if k in used or (r - k) in used:
                continue
            used.add(k)
            collected.append(k)
        scalars.extend(collected)

    # Deterministic permutation of ordering (independent of cell order)
    scalars.sort(key=lambda k: hashlib.sha256(f"{SEED_DOMAIN}|order|{curve_name}|{k}".encode("ascii")).digest())
    return scalars


def deterministic_orbit_start(curve_name: str, r: int, length: int) -> int:
    """Deterministic starting scalar k0 in [1, r - length - 2] for consecutive orbit."""
    n_bytes = (r.bit_length() + 7) // 8
    span = r - length - 3
    counter = 0
    while True:
        digest = hashlib.sha256(f"{SEED_DOMAIN}|orbit|{curve_name}|{counter}".encode("ascii")).digest()
        raw = int.from_bytes(digest[:n_bytes], "big")
        limit = (1 << (8 * n_bytes)) - ((1 << (8 * n_bytes)) % span)
        counter += 1
        if raw < limit:
            return 1 + (raw % span)


# ---------------------------------------------------------------------------
# Statistical helpers
# ---------------------------------------------------------------------------
def mean_and_var(xs):
    n = len(xs)
    m = sum(xs) / n
    var = sum((v - m) ** 2 for v in xs) / (n - 1)
    return m, var


def two_sample_z(a_vals, b_vals):
    ma, va = mean_and_var(a_vals)
    mb, vb = mean_and_var(b_vals)
    se = math.sqrt(va / len(a_vals) + vb / len(b_vals))
    z = (ma - mb) / se if se > 0 else 0.0
    return {
        "n_a": len(a_vals),
        "n_b": len(b_vals),
        "mean_a": round(ma, 6),
        "mean_b": round(mb, 6),
        "diff": round(ma - mb, 6),
        "se": round(se, 6),
        "z": round(z, 6),
        "abs_z": round(abs(z), 6),
        "within_3_5": abs(z) < Z_THRESHOLD,
    }


def one_sample_z(vals, null_mean: float, null_var: float):
    n = len(vals)
    m = sum(vals) / n
    se_null = math.sqrt(null_var / n)
    z = (m - null_mean) / se_null
    return {
        "n": n,
        "mean": round(m, 6),
        "bias": round(m - null_mean, 6),
        "se_null": round(se_null, 6),
        "z": round(z, 6),
        "abs_z": round(abs(z), 6),
        "within_3_5": abs(z) < Z_THRESHOLD,
    }


def pearson_corr(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (dx * dy) if dx > 0 and dy > 0 else 0.0


def chi2_three_strata(groups, possible_vals):
    """3 x 2 Pearson chi-square test (df = 2); exact p-value = exp(-chi2 / 2)."""
    counts = []
    for g in groups:
        counts.append([sum(1 for v in g if v == pv) for pv in possible_vals])
    row_totals = [sum(row) for row in counts]
    col_totals = [sum(counts[i][j] for i in range(3)) for j in range(len(possible_vals))]
    total = sum(row_totals)
    chi2 = 0.0
    for i in range(3):
        for j in range(len(possible_vals)):
            exp = row_totals[i] * col_totals[j] / total
            if exp > 0:
                chi2 += (counts[i][j] - exp) ** 2 / exp
    p_val = math.exp(-0.5 * chi2)  # exact for df = 2
    return {"chi2_df2": round(chi2, 6), "p_value": round(p_val, 6)}


def analyze_observable(name: str, vals, scalars, r: int, null_mean: float, null_var: float, possible_vals):
    half = r // 2
    even_vals = [v for k, v in zip(scalars, vals) if (k & 1) == 0]
    odd_vals = [v for k, v in zip(scalars, vals) if (k & 1) == 1]
    low_vals = [v for k, v in zip(scalars, vals) if k <= half]
    high_vals = [v for k, v in zip(scalars, vals) if k > half]
    mod3_groups = [[v for k, v in zip(scalars, vals) if (k % 3) == rem] for rem in (0, 1, 2)]

    # Exact bit-MSB split (bit_{r.bit_length()-1}(k)) as secondary diagnostic
    msb_mask = 1 << (r.bit_length() - 1)
    msb0_vals = [v for k, v in zip(scalars, vals) if (k & msb_mask) == 0]
    msb1_vals = [v for k, v in zip(scalars, vals) if (k & msb_mask) != 0]

    res_mod2 = two_sample_z(even_vals, odd_vals)
    res_half = two_sample_z(low_vals, high_vals)
    res_msb = two_sample_z(msb0_vals, msb1_vals)

    mod3_pairwise = {
        "0_vs_1": two_sample_z(mod3_groups[0], mod3_groups[1]),
        "0_vs_2": two_sample_z(mod3_groups[0], mod3_groups[2]),
        "1_vs_2": two_sample_z(mod3_groups[1], mod3_groups[2]),
    }
    mod3_one_vs_rest = {
        "0_vs_12": two_sample_z(mod3_groups[0], mod3_groups[1] + mod3_groups[2]),
        "1_vs_02": two_sample_z(mod3_groups[1], mod3_groups[0] + mod3_groups[2]),
        "2_vs_01": two_sample_z(mod3_groups[2], mod3_groups[0] + mod3_groups[1]),
    }
    mod3_means = {
        str(rem): {
            "n": len(mod3_groups[rem]),
            "mean": round(sum(mod3_groups[rem]) / len(mod3_groups[rem]), 6),
        }
        for rem in (0, 1, 2)
    }

    all_z_entries = [
        res_mod2["abs_z"],
        res_half["abs_z"],
        res_msb["abs_z"],
        *[d["abs_z"] for d in mod3_pairwise.values()],
        *[d["abs_z"] for d in mod3_one_vs_rest.values()],
    ]
    global_z = one_sample_z(vals, null_mean, null_var)
    all_z_entries.append(global_z["abs_z"])

    return {
        "observable": name,
        "global": global_z,
        "cond_k_mod_2": res_mod2,
        "cond_k_lt_r_half": res_half,
        "cond_k_bit_msb": res_msb,
        "cond_k_mod_3": {
            "strata": mod3_means,
            "pairwise_z": mod3_pairwise,
            "one_vs_rest_z": mod3_one_vs_rest,
            "chi2_test": chi2_three_strata(mod3_groups, possible_vals),
        },
        "max_abs_z": round(max(all_z_entries), 6),
        "all_abs_z_below_3_5": max(all_z_entries) < Z_THRESHOLD,
    }


# ---------------------------------------------------------------------------
# Curve certification and full evaluation
# ---------------------------------------------------------------------------
def certify_curve(cfg):
    p, a, b, r = cfg["p"], cfg["a"], cfg["b"], cfg["r"]
    G = (cfg["Gx"], cfg["Gy"])

    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    disc_nonzero = (4 * pow(a, 3, p) + 27 * b * b) % p != 0
    G_on_curve = on_curve(G, a, b, p)
    t = p + 1 - r
    # Hasse bound: |t| <= 2*sqrt(p) <=> t^2 <= 4*p
    in_hasse = (t * t) <= (4 * p)
    # Since p > 37, a prime r in the Hasse interval with [r]G = O proves #E(F_p) = r (h = 1)
    rG_is_O = affine_mul(r, G, a, p) is None
    non_anomalous = (r != p)
    # Compute j-invariant
    disc = (4 * pow(a, 3, p) + 27 * b * b) % p
    j_inv = (1728 * 4 * pow(a, 3, p) * pow(disc, -1, p)) % p

    ok = all([p_prime, r_prime, disc_nonzero, G_on_curve, in_hasse, rG_is_O, non_anomalous])
    assert ok, f"Curve certification failed for {cfg['name']}"
    return {
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "p_mod_4": p % 4,
        "p_prime": p_prime,
        "r_prime": r_prime,
        "non_singular": disc_nonzero,
        "G_on_curve": G_on_curve,
        "in_hasse_interval": in_hasse,
        "rG_equals_O": rG_is_O,
        "cofactor_h_certified_1": ok,
        "non_anomalous": non_anomalous,
        "frobenius_trace_t": t if abs(t) < 10**12 else f"{t.bit_length()}-bit",
        "j_invariant": j_inv if j_inv < 10**12 else f"{j_inv.bit_length()}-bit",
        "b_is_qr_mod_p": legendre_symbol(b, p) == 1,
    }


def run_curve(cfg):
    t0 = time.perf_counter()
    p, a, b, r = cfg["p"], cfg["a"], cfg["b"], cfg["r"]
    G = (cfg["Gx"], cfg["Gy"])
    cert = certify_curve(cfg)

    # Precompute radix-16 fixed-base table for G
    table = build_radix16_table(G, a, p, r.bit_length())

    # Generate 2,000 deterministic stratified scalars
    scalars = generate_stratified_scalars(cfg["name"], r, N_PER_CURVE)
    n_even = sum(1 for k in scalars if (k & 1) == 0)
    n_odd = sum(1 for k in scalars if (k & 1) == 1)
    half = r // 2
    n_low = sum(1 for k in scalars if k <= half)
    n_high = sum(1 for k in scalars if k > half)
    assert len(scalars) == N_PER_CURVE
    assert n_even == 1000 and n_odd == 1000
    assert n_low == 1000 and n_high == 1000
    assert len(set(scalars)) == N_PER_CURVE

    # Compute Q_i = [k_i]G and Q_i^+ = [k_i + 1]G in Jacobian coords, batch-invert
    jpts = [fixed_base_mul_jac(k, table, a, p) for k in scalars]
    jpts_plus1 = [jac_add_mixed(jp, G, a, p) for jp in jpts]
    pts = jac_list_to_affine(jpts, p)
    pts_plus1 = jac_list_to_affine(jpts_plus1, p)

    # Verify every single Q_i and Q_i^+ lies on E(F_p)
    on_curve_count = sum(1 for pt in pts if on_curve(pt, a, b, p))
    on_curve_plus1_count = sum(1 for pt in pts_plus1 if on_curve(pt, a, b, p))
    assert on_curve_count == N_PER_CURVE
    assert on_curve_plus1_count == N_PER_CURVE

    # Cross-check 16 deterministic points against independent affine_mul
    audit_indices = [i * (N_PER_CURVE // 16) for i in range(16)]
    audit_matches = 0
    for idx in audit_indices:
        ref = affine_mul(scalars[idx], G, a, p)
        ref_p1 = affine_add(ref, G, a, p)
        assert ref == pts[idx] and ref_p1 == pts_plus1[idx]
        audit_matches += 1

    # Compute observables chi_i = (x(Q_i) / p) and p_i = y(Q_i) mod 2
    chis = [legendre_symbol(x, p) for (x, _) in pts]
    parities = [y & 1 for (_, y) in pts]
    x_zero_count = sum(1 for c in chis if c == 0)

    chi_stats = analyze_observable("legendre_chi", chis, scalars, r, 0.0, 1.0, [-1, 1])
    par_stats = analyze_observable("y_parity", parities, scalars, r, 0.5, 0.25, [0, 1])

    # Serial autocorrelation (A): paired (x([k_i]G)/p, x([k_i+1]G)/p) over the 2,000 scalars
    inv_p = 1.0 / float(p)
    xs_norm = [x * inv_p for (x, _) in pts]
    xs_p1_norm = [x * inv_p for (x, _) in pts_plus1]
    corr_x_paired = pearson_corr(xs_norm, xs_p1_norm)
    chis_p1 = [legendre_symbol(x, p) for (x, _) in pts_plus1]
    par_p1 = [y & 1 for (_, y) in pts_plus1]
    corr_chi_paired = pearson_corr(chis, chis_p1)
    corr_par_paired = pearson_corr(parities, par_p1)

    # Serial autocorrelation (B): 2,000-step consecutive orbit [k0 + j]G for j = 0..2000
    k0 = deterministic_orbit_start(cfg["name"], r, N_PER_CURVE)
    orb_jac = [fixed_base_mul_jac(k0, table, a, p)]
    for _ in range(N_PER_CURVE):
        orb_jac.append(jac_add_mixed(orb_jac[-1], G, a, p))
    orb_pts = jac_list_to_affine(orb_jac, p)
    orb_on_curve = sum(1 for pt in orb_pts if on_curve(pt, a, b, p))
    assert orb_on_curve == N_PER_CURVE + 1
    assert orb_pts[-1] == affine_mul(k0 + N_PER_CURVE, G, a, p)
    orb_xs = [x * inv_p for (x, _) in orb_pts]
    corr_x_orbit = pearson_corr(orb_xs[:-1], orb_xs[1:])
    orb_chis = [legendre_symbol(x, p) for (x, _) in orb_pts]
    orb_pars = [y & 1 for (_, y) in orb_pts]
    corr_chi_orbit = pearson_corr(orb_chis[:-1], orb_chis[1:])
    corr_par_orbit = pearson_corr(orb_pars[:-1], orb_pars[1:])

    # Automorphism sanity controls (exact structural invariants verified via [r - k]G and [lambda * k]G)
    neg_jpts = [fixed_base_mul_jac(r - scalars[idx], table, a, p) for idx in range(20)]
    neg_pts = jac_list_to_affine(neg_jpts, p)
    neg_chi_equal = 0
    neg_par_flipped = 0
    for idx in range(20):
        x_i, y_i = pts[idx]
        x_n, y_n = neg_pts[idx]
        assert x_n == x_i and y_n == (p - y_i) % p
        if legendre_symbol(x_n, p) == chis[idx]:
            neg_chi_equal += 1
        if (y_n & 1) == (1 - parities[idx]):
            neg_par_flipped += 1
    assert neg_chi_equal == 20 and neg_par_flipped == 20
    automorphism_control = {
        "negation_chi_preserved_20": neg_chi_equal,
        "negation_y_parity_flipped_20": neg_par_flipped,
    }
    if "glv_beta" in cfg:
        beta = cfg["glv_beta"]
        lam = cfg["glv_lambda"]
        assert pow(beta, 3, p) == 1 and beta != 1
        assert pow(lam, 3, r) == 1 and lam != 1
        beta_qr = legendre_symbol(beta, p)
        assert beta_qr == 1
        # Verify [lam * k]G == (beta * x, y) on 10 audit scalars -> exact +1 correlation
        glv_chi_eq = 0
        glv_par_eq = 0
        for idx in range(10):
            k_i = scalars[idx]
            x_i, y_i = pts[idx]
            lk = (lam * k_i) % r
            x_l, y_l = jac_list_to_affine([fixed_base_mul_jac(lk, table, a, p)], p)[0]
            assert x_l == (beta * x_i) % p and y_l == y_i
            if legendre_symbol(x_l, p) == chis[idx]:
                glv_chi_eq += 1
            if (y_l & 1) == parities[idx]:
                glv_par_eq += 1
        automorphism_control["glv_beta_legendre"] = beta_qr
        automorphism_control["glv_exact_chi_invariance_10"] = glv_chi_eq
        automorphism_control["glv_exact_parity_invariance_10"] = glv_par_eq

    elapsed = time.perf_counter() - t0
    max_curve_z = max(chi_stats["max_abs_z"], par_stats["max_abs_z"])
    autocorr_ok = (
        abs(corr_x_paired) < AUTOCORR_THRESHOLD
        and abs(corr_x_orbit) < AUTOCORR_THRESHOLD
    )

    return {
        "name": cfg["name"],
        "family": cfg["family"],
        "certification": cert,
        "n_scalars": N_PER_CURVE,
        "strata_counts": {
            "even": n_even,
            "odd": n_odd,
            "low_half": n_low,
            "high_half": n_high,
        },
        "points_verified_on_curve": on_curve_count,
        "plus1_points_verified_on_curve": on_curve_plus1_count,
        "orbit_points_verified_on_curve": orb_on_curve,
        "affine_reference_audit_matches": audit_matches,
        "x_zero_count": x_zero_count,
        "legendre_chi": chi_stats,
        "y_parity": par_stats,
        "serial_autocorrelation": {
            "threshold_3_over_sqrt_N": round(AUTOCORR_THRESHOLD, 6),
            "paired_sampled_x_corr": round(corr_x_paired, 6),
            "paired_sampled_x_abs_below_threshold": abs(corr_x_paired) < AUTOCORR_THRESHOLD,
            "consecutive_orbit_x_corr": round(corr_x_orbit, 6),
            "consecutive_orbit_x_abs_below_threshold": abs(corr_x_orbit) < AUTOCORR_THRESHOLD,
            "paired_chi_corr": round(corr_chi_paired, 6),
            "paired_y_parity_corr": round(corr_par_paired, 6),
            "consecutive_orbit_chi_corr": round(corr_chi_orbit, 6),
            "consecutive_orbit_y_parity_corr": round(corr_par_orbit, 6),
        },
        "automorphism_control": automorphism_control,
        "max_abs_z": round(max_curve_z, 6),
        "all_abs_z_below_3_5": max_curve_z < Z_THRESHOLD,
        "autocorr_ok": autocorr_ok,
        "elapsed_s": round(elapsed, 4),
    }


def main():
    t_start = time.perf_counter()
    curve_results = [run_curve(cfg) for cfg in CURVES]
    total_elapsed = time.perf_counter() - t_start

    total_scalars = sum(c["n_scalars"] for c in curve_results)
    total_on_curve = sum(c["points_verified_on_curve"] for c in curve_results)
    global_max_abs_z = max(c["max_abs_z"] for c in curve_results)
    max_abs_x_autocorr = max(
        max(
            abs(c["serial_autocorrelation"]["paired_sampled_x_corr"]),
            abs(c["serial_autocorrelation"]["consecutive_orbit_x_corr"]),
        )
        for c in curve_results
    )

    all_curves_certified = all(c["certification"]["cofactor_h_certified_1"] for c in curve_results)
    all_points_valid = (total_on_curve == total_scalars == 6000)
    all_z_below_3_5 = all(c["all_abs_z_below_3_5"] for c in curve_results)
    all_autocorr_below_threshold = all(c["autocorr_ok"] for c in curve_results)
    under_30s = total_elapsed < 30.0

    ok = all([
        all_curves_certified,
        all_points_valid,
        all_z_below_3_5,
        all_autocorr_below_threshold,
        under_30s,
    ])

    summary = {
        "ok": ok,
        "seed_domain": SEED_DOMAIN,
        "curves_tested": len(curve_results),
        "total_scalars_evaluated": total_scalars,
        "total_points_verified_on_curve": total_on_curve,
        "all_curves_certified_prime_order": all_curves_certified,
        "z_threshold": Z_THRESHOLD,
        "global_max_abs_z": round(global_max_abs_z, 6),
        "all_abs_z_below_3_5": all_z_below_3_5,
        "autocorr_threshold": round(AUTOCORR_THRESHOLD, 6),
        "max_abs_x_autocorr": round(max_abs_x_autocorr, 6),
        "all_autocorr_below_threshold": all_autocorr_below_threshold,
        "elapsed_s": round(total_elapsed, 4),
        "under_30s": under_30s,
        "curves": curve_results,
    }

    print(f"=== ECDLP Coordinate Pseudorandomness Verifier ({SEED_DOMAIN}) ===")
    for c in curve_results:
        ac = c["serial_autocorrelation"]
        print(
            f"[{c['name']}] N={c['n_scalars']} on_curve={c['points_verified_on_curve']} "
            f"max|z|={c['max_abs_z']:.4f} (<3.5: {c['all_abs_z_below_3_5']}) "
            f"corr_x(paired)={ac['paired_sampled_x_corr']:+.4f} "
            f"corr_x(orbit)={ac['consecutive_orbit_x_corr']:+.4f} "
            f"time={c['elapsed_s']:.3f}s"
        )
    print(f"TOTAL: {total_scalars} scalar multiples in {total_elapsed:.3f}s | ok={ok}")
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
