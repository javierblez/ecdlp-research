#!/usr/bin/env python3
"""Self-contained pure-stdlib verifier for T-8003 (Cheon-AuxDLP.3).

Part 1: Audits r - 1 and r + 1 Cheon smoothness (all prime factors < 2^20)
        and exact 2-adic valuations v_2(r - 1), v_2(r + 1) across all 5
        canonical curves (secp256k1, NIST P-256, Ed25519, BLS12-381, BN254),
        computing exact maximum smooth divisors d <= 2^30 and worst-case
        Cheon bit-loss (1/2) * log2(d) (plus BLS12-381's d = 2^32 KZG SRS
        16-bit loss).

Part 2: Constructs a certified 20-bit prime-order elliptic curve E/F_p with
        64 | (r + 1) and 1024 | (r + 1), verifies the norm-1 torus Cayley
        embedding gamma(alpha) = (alpha + w)/(alpha - w) in T_2(F_r) subset
        F_{r^2}^* has gamma^(r+1) = 1, and executes an exact two-stage
        d | (r + 1) quadratic-extension Cheon BSGS solver using ONLY the
        d-SDH / KZG SRS (G, [alpha]G, ..., [alpha^d]G) across 20 deterministic
        instances for d = 64 and 20 deterministic instances for d = 1024.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json
import math
import time

# --- Part 1: Canonical curve subgroup prime orders (inline) ---
CANONICAL_CURVES = (
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
    ("p256",      0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551),
    ("ed25519",   (1 << 252) + 27742317777372353535851937790883648493),
    ("bls12_381", 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001),
    ("bn254",     0x30644E72E131A029B85045B68181585D2833E84879B9709143E1F593F0000001),
)

SMOOTH_BOUND = 1 << 20   # Factor all prime divisors < 2^20
SRS_CAP = 1 << 30        # Practical SRS cap d <= 2^30

# --- Part 2: Certified 20-bit prime-order curve with 64 | (r + 1) and 1024 | (r + 1) ---
# E/F_p: y^2 = x^3 - 3*x + 397
P20 = 1047491
A20 = P20 - 3
B20 = 397
R20 = 1047551            # 20-bit prime; R20 + 1 = 1047552 = 2^10 * 3 * 11 * 31
G20 = (1, 19392)         # Generator of exact prime order R20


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


def sieve_primes(limit: int) -> list:
    sieve = bytearray(b"\x01") * limit
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i:limit:i] = bytearray(len(sieve[i * i:limit:i]))
    return [i for i, v in enumerate(sieve) if v]


def factor_smooth(n: int, primes: list):
    facs = {}
    rem = n
    for p in primes:
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            facs[p] = e
    if 1 < rem < SMOOTH_BOUND:
        facs[rem] = facs.get(rem, 0) + 1
        rem = 1
    return facs, rem


def best_divisor_leq(facs: dict, cap: int) -> int:
    """Exact maximum divisor <= cap formed from prime-power factorization `facs`."""
    items = sorted(facs.items(), reverse=True)
    suf = [1] * (len(items) + 1)
    for i in range(len(items) - 1, -1, -1):
        p, e = items[i]
        suf[i] = min(cap, suf[i + 1] * (p ** e))
    best = 1

    def dfs(idx: int, cur: int):
        nonlocal best
        if cur > best:
            best = cur
        if idx == len(items) or cur * suf[idx] <= best:
            return
        p, e = items[idx]
        pe = p ** e
        for _ in range(e, -1, -1):
            if cur * pe <= cap:
                dfs(idx + 1, cur * pe)
            pe //= p

    dfs(0, 1)
    return best


def format_facs(facs: dict) -> str:
    parts = []
    for p in sorted(facs):
        e = facs[p]
        parts.append(f"{p}^{e}" if e > 1 else str(p))
    return "*".join(parts) if parts else "1"


# --- Part 2: 20-bit curve arithmetic (affine + fast Jacobian a = -3) ---

def ec20_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A20 * x + B20)) % P20 == 0


def ec20_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P20 == 0:
            return None
        lam = ((3 * x1 * x1 + A20) * pow((2 * y1) % P20, -1, P20)) % P20
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P20, -1, P20)) % P20
    x3 = (lam * lam - x1 - x2) % P20
    y3 = (lam * (x1 - x3) - y1) % P20
    return (x3, y3)


def ec20_neg(pt):
    return None if pt is None else (pt[0], (-pt[1]) % P20)


def ec20_mul_raw(k: int, pt):
    """Exact affine scalar multiplication without modular reduction of k."""
    if k < 0:
        return ec20_mul_raw(-k, ec20_neg(pt))
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec20_add(res, cur)
        cur = ec20_add(cur, cur)
        k >>= 1
    return res


def ec20_mul(k: int, pt):
    return ec20_mul_raw(k % R20, pt)


# --- F_{r^2} = F_r[w] / (w^2 - delta) arithmetic for norm-1 torus T_2(F_r) ---

def find_non_square(r: int) -> int:
    for delta in range(2, r):
        if pow(delta, (r - 1) // 2, r) == r - 1:
            return delta
    raise RuntimeError("No non-square found")


def fq2_mul(z1, z2, delta: int, r: int):
    a, b = z1
    c, d = z2
    return ((a * c + delta * b * d) % r, (a * d + b * c) % r)


def fq2_conj(z, r: int):
    return (z[0] % r, (-z[1]) % r)


def fq2_norm(z, delta: int, r: int) -> int:
    return (z[0] * z[0] - delta * z[1] * z[1]) % r


def fq2_pow(z, e: int, delta: int, r: int):
    res = (1, 0)
    cur = (z[0] % r, z[1] % r)
    while e > 0:
        if e & 1:
            res = fq2_mul(res, cur, delta, r)
        cur = fq2_mul(cur, cur, delta, r)
        e >>= 1
    return res


def fq2_cayley(alpha: int, delta: int, r: int):
    """Embed alpha in F_r into T_2(F_r) via (alpha + w)/(alpha - w)."""
    denom = (alpha * alpha - delta) % r
    inv_den = pow(denom, -1, r)
    c0 = ((alpha * alpha + delta) * inv_den) % r
    c1 = ((2 * alpha) * inv_den) % r
    return (c0, c1)


def find_torus_generator(r: int, delta: int):
    """Find a generator zeta of the cyclic norm-1 torus T_2(F_r) of order r + 1."""
    order = r + 1
    # Prime factors of r + 1
    facs = []
    n = order
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    for alpha in range(1, r):
        z = fq2_cayley(alpha, delta, r)
        if fq2_pow(z, order, delta, r) != (1, 0):
            continue
        if all(fq2_pow(z, order // pf, delta, r) != (1, 0) for pf in facs):
            return z
    raise RuntimeError("No torus generator found")


def binomial_f0_f1_coeffs(d: int, delta: int, r: int):
    """Compute polynomial coefficients of f0(X), f1(X) where (X + w)^d = f0(X) + f1(X)*w."""
    f0 = [0] * (d + 1)
    f1 = [0] * (d + 1)
    comb = 1
    for j in range(d + 1):
        # term C(d, j) * X^(d - j) * w^j
        deg = d - j
        half = j // 2
        coeff = (comb * pow(delta, half, r)) % r
        if j % 2 == 0:
            f0[deg] = (f0[deg] + coeff) % r
        else:
            f1[deg] = (f1[deg] + coeff) % r
        comb = comb * (d - j) // (j + 1)
    return f0, f1


def ec20_linear_comb(coeffs: list, srs_pts: list):
    """Evaluate [sum coeffs[k] * alpha^k] G directly from the SRS [alpha^k] G."""
    acc = None
    for c, pt in zip(coeffs, srs_pts):
        if c:
            acc = ec20_add(acc, ec20_mul(c, pt))
    return acc


def bsgs_torus_stage(f0_pt, f1_pt, base_z, shift_z, sub_order: int, delta: int, r: int):
    """Solve shift_z * base_z^x * (f0 - f1*w) = (f0 + f1*w) for x in [0, sub_order)
    using ONLY elliptic-curve operations on (f0_pt = [f0]G, f1_pt = [f1]G).

    Equivalently: (shift_z * base_z^(i*m)) * (f0 - f1*w) = base_z^(-j) * (f0 + f1*w).
    Returns (x, bsgs_steps).
    """
    m = math.isqrt(sub_order - 1) + 1

    # Baby steps: j = 0 .. m - 1, base_z^(-j) = (u_j, -v_j) where base_z^j = (u_j, v_j)
    # R_re(j) = [u_j] F0 - [delta * v_j] F1
    # R_im(j) = [-v_j] F0 + [u_j] F1
    baby_map = {}
    cur_z = (1, 0)
    for j in range(m):
        uj, vj = cur_z
        r_re = ec20_add(ec20_mul(uj, f0_pt), ec20_mul((-delta * vj) % r, f1_pt))
        r_im = ec20_add(ec20_mul((-vj) % r, f0_pt), ec20_mul(uj, f1_pt))
        key = (r_re, r_im)
        if key not in baby_map:
            baby_map[key] = j
        cur_z = fq2_mul(cur_z, base_z, delta, r)

    # Giant steps: i = 0 .. ceil(sub_order / m) - 1, Z_i = shift_z * base_z^(i * m) = (a_i, b_i)
    # L_re(i) = [a_i] F0 - [delta * b_i] F1
    # L_im(i) = [b_i] F0 - [a_i] F1
    step_z = fq2_pow(base_z, m, delta, r)
    cur_g = shift_z
    num_giants = (sub_order + m - 1) // m
    for i in range(num_giants):
        ai, bi = cur_g
        l_re = ec20_add(ec20_mul(ai, f0_pt), ec20_mul((-delta * bi) % r, f1_pt))
        l_im = ec20_add(ec20_mul(bi, f0_pt), ec20_mul((-ai) % r, f1_pt))
        key = (l_re, l_im)
        if key in baby_map:
            j = baby_map[key]
            x = i * m + j
            if x < sub_order:
                return x, m + i + 1
        cur_g = fq2_mul(cur_g, step_z, delta, r)

    raise RuntimeError("Torus BSGS failed to recover exponent")


def solve_cheon_r_plus_1(d: int, srs_pts: list, zeta, delta: int, r: int):
    """Exact two-stage Cheon d | (r + 1) attack given ONLY SRS = ([alpha^k]G)_{k=0..d}."""
    q = (r + 1) // d
    zeta_q = fq2_pow(zeta, d, delta, r)   # order q in T_2(F_r)
    omega_d = fq2_pow(zeta, q, delta, r)  # order d in T_2(F_r)

    # Compute F0 = [f0(alpha)]G and F1 = [f1(alpha)]G directly from the d-SDH SRS
    f0_coeffs, f1_coeffs = binomial_f0_f1_coeffs(d, delta, r)
    f0_pt = ec20_linear_comb(f0_coeffs, srs_pts)
    f1_pt = ec20_linear_comb(f1_coeffs, srs_pts)

    # Stage 1: recover k0 in [0, q) from zeta_q^k0 * (f0 - f1*w) = (f0 + f1*w)
    k0, steps1 = bsgs_torus_stage(f0_pt, f1_pt, zeta_q, (1, 0), q, delta, r)

    # Stage 2: recover k1 in [0, d) from (zeta^k0 * omega_d^k1) * (alpha - w) = (alpha + w)
    # using ONLY F0 = P1 = [alpha]G and F1 = G!
    shift_z = fq2_pow(zeta, k0, delta, r)
    k1, steps2 = bsgs_torus_stage(srs_pts[1], srs_pts[0], omega_d, shift_z, d, delta, r)

    k = k0 + q * k1
    gamma = fq2_pow(zeta, k, delta, r)
    c0, c1 = gamma
    if c1 == 0:
        alpha = 0
    else:
        alpha = ((c0 + 1) * pow(c1, -1, r)) % r
    return alpha, k0, k1, steps1 + steps2


def main():
    t0 = time.monotonic()
    violations = 0
    primes = sieve_primes(SMOOTH_BOUND)

    out = {
        "task": "T-8003",
        "smooth_prime_bound": SMOOTH_BOUND,
        "srs_cap_d": SRS_CAP,
        "canonical_curves_audited": len(CANONICAL_CURVES),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    print("=== Part 1: Canonical Curve r +- 1 Smoothness Audit (primes < 2^20, SRS cap d <= 2^30) ===")
    for name, r in CANONICAL_CURVES:
        if not is_prime(r):
            violations += 1
        facs_m, rem_m = factor_smooth(r - 1, primes)
        facs_p, rem_p = factor_smooth(r + 1, primes)

        # Verify exact product reconstruction
        prod_m = 1
        for p, e in facs_m.items():
            prod_m *= p ** e
        if prod_m * rem_m != r - 1:
            violations += 1
        prod_p = 1
        for p, e in facs_p.items():
            prod_p *= p ** e
        if prod_p * rem_p != r + 1:
            violations += 1

        v2_m = facs_m.get(2, 0)
        v2_p = facs_p.get(2, 0)
        d_max_m = best_divisor_leq(facs_m, SRS_CAP)
        d_max_p = best_divisor_leq(facs_p, SRS_CAP)
        if (r - 1) % d_max_m != 0 or (r + 1) % d_max_p != 0:
            violations += 1

        loss_m = 0.5 * math.log2(d_max_m)
        loss_p = 0.5 * math.log2(d_max_p)
        worst_loss = max(loss_m, loss_p)
        worst_sign = "r-1" if loss_m >= loss_p else "r+1"

        print(
            f"  {name:10s}: v2(r-1)={v2_m:2d}, v2(r+1)={v2_p:2d} | "
            f"r-1 max d<=2^30={d_max_m:>10d} ({loss_m:6.4f}b) [{format_facs(facs_m)}] | "
            f"r+1 max d<=2^30={d_max_p:>10d} ({loss_p:6.4f}b) [{format_facs(facs_p)}]"
        )

        out[f"{name}_r_bits"] = r.bit_length()
        out[f"{name}_v2_r_minus_1"] = v2_m
        out[f"{name}_v2_r_plus_1"] = v2_p
        out[f"{name}_r_minus_1_smooth_factors"] = format_facs(facs_m)
        out[f"{name}_r_plus_1_smooth_factors"] = format_facs(facs_p)
        out[f"{name}_r_minus_1_max_d_leq_2p30"] = d_max_m
        out[f"{name}_r_plus_1_max_d_leq_2p30"] = d_max_p
        out[f"{name}_r_minus_1_bit_loss_leq_2p30"] = round(loss_m, 4)
        out[f"{name}_r_plus_1_bit_loss_leq_2p30"] = round(loss_p, 4)
        out[f"{name}_worst_bit_loss_leq_2p30"] = round(worst_loss, 4)
        out[f"{name}_worst_channel_leq_2p30"] = worst_sign

    # Highlight BLS12-381 FFT-friendly 2^32 | (r - 1) KZG SRS loss
    bls_r = dict(CANONICAL_CURVES)["bls12_381"]
    bls_2p32_div = ((bls_r - 1) % (1 << 32) == 0)
    if not bls_2p32_div:
        violations += 1
    out["bls12_381_fft_2p32_divides_r_minus_1"] = bls_2p32_div
    out["bls12_381_kzg_d_2p32_bit_loss"] = 16.0

    # --- Part 2: Exact d | (r + 1) quadratic-extension F_{r^2}^* attack on 20-bit curve ---
    if not (is_prime(P20) and P20.bit_length() == 20):
        violations += 1
    if not (is_prime(R20) and R20.bit_length() == 20):
        violations += 1
    if not ec20_on_curve(G20):
        violations += 1
    if abs(P20 + 1 - R20) > 2 * math.isqrt(P20) or R20 <= 4 * math.isqrt(P20):
        violations += 1
    if ec20_mul_raw(R20, G20) is not None or ec20_mul_raw(R20 - 1, G20) is None:
        violations += 1
    if (R20 + 1) % 64 != 0 or (R20 + 1) % 1024 != 0:
        violations += 1

    delta = find_non_square(R20)
    zeta = find_torus_generator(R20, delta)
    if fq2_norm(zeta, delta, R20) != 1 or fq2_pow(zeta, R20 + 1, delta, R20) != (1, 0):
        violations += 1

    # Verify Cayley norm-1 and gamma^(r+1) = 1 across 50 deterministic scalars
    torus_order_checks = 50
    torus_order_ok = 0
    for idx in range(torus_order_checks):
        h = int.from_bytes(hashlib.sha256(f"T-8003-torus-{idx}".encode("ascii")).digest(), "big")
        alpha = 1 + (h % (R20 - 2))
        gam = fq2_cayley(alpha, delta, R20)
        if (fq2_norm(gam, delta, R20) == 1
                and fq2_pow(gam, R20 + 1, delta, R20) == (1, 0)
                and fq2_pow(gam, R20, delta, R20) == fq2_conj(gam, R20)):
            torus_order_ok += 1
        else:
            violations += 1

    # Run exact two-stage d | (r + 1) Cheon attack for d = 64 and d = 1024 (~sqrt(r))
    print("\n=== Part 2: Exact d | (r + 1) Quadratic-Extension F_{r^2}^* Attack (20-bit curve) ===")
    for d in (64, 1024):
        trials = 20
        recovered = 0
        steps_list = []
        for idx in range(trials):
            h = int.from_bytes(hashlib.sha256(f"T-8003-rplus1-d={d}-idx={idx}".encode("ascii")).digest(), "big")
            alpha_true = 2 + (h % (R20 - 3))
            # Build d-SDH / KZG SRS: ([alpha^k]G for k = 0 .. d)
            srs = []
            cur_pow = 1
            for _ in range(d + 1):
                srs.append(ec20_mul(cur_pow, G20))
                cur_pow = (cur_pow * alpha_true) % R20
            alpha_rec, k0, k1, steps = solve_cheon_r_plus_1(d, srs, zeta, delta, R20)
            ok_rec = (alpha_rec == alpha_true
                      and ec20_mul(alpha_rec, G20) == srs[1]
                      and 0 <= k0 < (R20 + 1) // d
                      and 0 <= k1 < d)
            if ok_rec:
                recovered += 1
            else:
                violations += 1
            steps_list.append(steps)

        theory = math.sqrt((R20 + 1) / d) + math.sqrt(d)
        mean_steps = sum(steps_list) / len(steps_list)
        print(
            f"  d={d:4d}, q={(R20+1)//d:5d}: recovered={recovered}/{trials}, "
            f"mean_bsgs_steps={mean_steps:.2f}, sqrt((r+1)/d)+sqrt(d)={theory:.2f} "
            f"(ratio={mean_steps/theory:.4f})"
        )
        out[f"rplus1_d{d}_trials"] = trials
        out[f"rplus1_d{d}_recovered"] = recovered
        out[f"rplus1_d{d}_mean_bsgs_steps"] = round(mean_steps, 4)
        out[f"rplus1_d{d}_theory_bound"] = round(theory, 4)
        out[f"rplus1_d{d}_steps_over_theory"] = round(mean_steps / theory, 4)

    out["curve20_p"] = P20
    out["curve20_r"] = R20
    out["curve20_r_bits"] = R20.bit_length()
    out["curve20_r_plus_1_div_64"] = (R20 + 1) // 64
    out["curve20_r_plus_1_div_1024"] = (R20 + 1) // 1024
    out["curve20_fq2_non_square_delta"] = delta
    out["torus_gamma_r_plus_1_checks"] = torus_order_checks
    out["torus_gamma_r_plus_1_ok"] = torus_order_ok
    out["violations"] = violations
    out["ok"] = (violations == 0)

    elapsed = time.monotonic() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
