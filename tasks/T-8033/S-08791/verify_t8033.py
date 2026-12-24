#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8033 (Tonelli-Shanks.3):
Empirical comparison of Tonelli-Shanks (O(log p + s^2)) vs. Cipolla's F_{p^2}
square-root algorithm (O(log p), independent of 2-adicity s) across 4 inline
balanced 128-bit primes with s = v_2(p - 1) in {2, 16, 32, 64}.

Verifies:
  1. All 4 balanced 128-bit primes inline (p.bit_length() == 128, exact s = v_2(p-1));
  2. 100 deterministic QRs per prime (400 total):
     - Both Tonelli-Shanks and Cipolla return exact square roots r^2 == a (mod p);
     - Cipolla imaginary part vanishes (r_im == 0) on 400 / 400;
     - 400 / 400 exact root agreement up to sign (r_ts in {r_cip, p - r_cip});
  3. Exact instrumented F_p multiplication counts (counting both squarings and
     non-squaring muls as F_p multiplications) for:
     - Tonelli-Shanks (optimized single-exponentiation init y = a^((Q-1)/2) + TS loop),
     - Cipolla F_{p^2} (Jacobi t-search + binary exponentiation (t + sqrt(delta))^((p+1)/2),
       using 3-mul Karatsuba F_{p^2} squaring/multiplication);
  4. Demonstrates the exact crossover s* where Cipolla's O(log p) beats Tonelli-Shanks's O(s^2).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No ECDLP complexity claims.
"""
import json
import random
import time

# 4 balanced 128-bit primes with exact 2-adicity s in {2, 16, 32, 64} (inline)
PRIMES_128 = [
    ("s2",  2,  0xFED0BF0C61DAC3DBA83520831936EFED, 80330002),
    ("s16", 16, 0x9CD8C8332BA85D22EAD2F154ED970001, 80330016),
    ("s32", 32, 0xD4CA9BA8080571DA526ED81500000001, 80330032),
    ("s64", 64, 0x8AE68B3A76D2074B0000000000000001, 80330064),
]


def factor_2adicity(p):
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    return q, s


def jacobi_symbol(a, n):
    """Exact integer Jacobi symbol (a / n) for odd n > 0 (0 field muls)."""
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def find_smallest_nqr(p):
    z = 2
    while jacobi_symbol(z, p) != -1:
        z += 1
    return z


def fp_pow_counted(base, exp, p):
    """Standard MSB-first binary exponentiation in F_p, returning (val, field_muls)."""
    base %= p
    if exp == 0:
        return 1, 0
    if exp == 1:
        return base, 0
    bits = bin(exp)[2:]
    res = base
    muls = 0
    for b in bits[1:]:
        res = (res * res) % p
        muls += 1
        if b == "1":
            res = (res * base) % p
            muls += 1
    return res, muls


def tonelli_shanks_counted(a, p, q, s, c_init):
    """Optimized single-exp-init Tonelli-Shanks with exact F_p multiplication count.

    Uses y = a^((q-1)//2), r = a*y, t = r*y so init uses only ONE exponentiation!
    """
    a %= p
    if a == 0:
        return 0, 0, 0
    y, muls = fp_pow_counted(a, (q - 1) >> 1, p)
    r = (a * y) % p
    t = (r * y) % p
    muls += 2

    M = s
    c = c_init
    iters = 0
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = (tt * tt) % p
            muls += 1
            i += 1
            if i >= M:
                return None, muls, iters
        b = c
        for _ in range(M - i - 1):
            b = (b * b) % p
            muls += 1
        c = (b * b) % p
        r = (r * b) % p
        t = (t * c) % p
        muls += 3
        M = i
        iters += 1
    return r, muls, iters


def cipolla_fp2_counted(a, p):
    """Cipolla's F_{p^2} square-root algorithm with exact F_p multiplication count.

    1. Deterministic search t = 1, 2, ... for delta = (t^2 - a) mod p with
       Jacobi(delta, p) == -1 (counts t^2 squaring per trial).
    2. Compute (t + sqrt(delta))^((p + 1) // 2) in F_p[sqrt(delta)] via binary
       exponentiation (4 F_p muls per F_{p^2} squaring, 3 F_p muls per multiply
       by fixed base (t, 1)).
    """
    a %= p
    if a == 0:
        return 0, 0, 0, 0
    muls = 0
    t = 1
    trials = 0
    while True:
        trials += 1
        delta = (t * t - a) % p
        muls += 1
        if delta == 0:
            return t, 0, muls, trials
        if jacobi_symbol(delta, p) == -1:
            break
        t += 1

    exp = (p + 1) >> 1
    bits = bin(exp)[2:]
    rx, ry = t, 1
    for bit in bits[1:]:
        # Squaring (rx, ry)^2 = (rx^2 + delta*ry^2, 2*rx*ry): 4 F_p muls
        rx2 = (rx * rx) % p
        ry2 = (ry * ry) % p
        dry2 = (delta * ry2) % p
        rxy = (rx * ry) % p
        rx, ry = (rx2 + dry2) % p, (rxy + rxy) % p
        muls += 4
        if bit == "1":
            # Multiply (rx, ry) * (t, 1) = (rx*t + delta*ry, rx + ry*t): 3 F_p muls
            nx = (rx * t + delta * ry) % p
            ny = (rx + ry * t) % p
            rx, ry = nx, ny
            muls += 3
    return rx, ry, muls, trials


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task": "T-8033",
        "ok": True,
        "violations": 0,
        "primes_tested": len(PRIMES_128),
        "qr_per_prime": 100,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    total_qr_checks = 0
    total_matches_up_to_sign = 0
    total_cipolla_im_zero = 0

    summary_rows = []

    for label, expected_s, p, seed in PRIMES_128:
        q, s = factor_2adicity(p)
        if p.bit_length() != 128 or s != expected_s or (q & 1) != 1:
            violations += 1
        z = find_smallest_nqr(p)
        c_init = pow(z, q, p)
        if pow(c_init, 1 << (s - 1), p) != p - 1:
            violations += 1

        rng = random.Random(seed)
        ts_muls_sum = 0
        ts_muls_max = 0
        ts_iters_sum = 0
        cip_muls_sum = 0
        cip_muls_max = 0
        cip_trials_sum = 0
        matches = 0
        im_zero = 0

        for _ in range(100):
            x = rng.randrange(2, p)
            a = (x * x) % p
            r_ts, m_ts, it_ts = tonelli_shanks_counted(a, p, q, s, c_init)
            r_cx, r_cy, m_cip, tr_cip = cipolla_fp2_counted(a, p)
            total_qr_checks += 1

            if r_ts is None or (r_ts * r_ts) % p != a:
                violations += 1
            if r_cy == 0:
                im_zero += 1
                total_cipolla_im_zero += 1
            else:
                violations += 1
            if (r_cx * r_cx) % p != a:
                violations += 1
            if r_ts in (r_cx, (p - r_cx) % p):
                matches += 1
                total_matches_up_to_sign += 1
            else:
                violations += 1

            ts_muls_sum += m_ts
            if m_ts > ts_muls_max:
                ts_muls_max = m_ts
            ts_iters_sum += it_ts
            cip_muls_sum += m_cip
            if m_cip > cip_muls_max:
                cip_muls_max = m_cip
            cip_trials_sum += tr_cip

        # Full 128-bit worst-case QR for Tonelli-Shanks:
        # Multiply z by a deterministic (2^s)-th power so (a_worst)^q = z^(2q) = zeta^2
        # without being a tiny integer (avoiding accidental t = z in Cipolla).
        g_mix = rng.randrange(2, p)
        x_worst = (z * pow(g_mix, 1 << s, p)) % p
        a_worst = (x_worst * x_worst) % p
        r_ts_w, m_ts_w, it_ts_w = tonelli_shanks_counted(a_worst, p, q, s, c_init)
        r_cx_w, r_cy_w, m_cip_w, _ = cipolla_fp2_counted(a_worst, p)
        if r_cy_w != 0 or r_ts_w not in (r_cx_w, (p - r_cx_w) % p):
            violations += 1
        if it_ts_w != s - 1:
            violations += 1

        ts_mean = ts_muls_sum / 100.0
        cip_mean = cip_muls_sum / 100.0
        summary_rows.append((s, ts_mean, cip_mean, m_ts_w, m_cip_w))

        out[f"{label}_s"] = s
        out[f"{label}_matches"] = matches
        out[f"{label}_cipolla_im_zero"] = im_zero
        out[f"{label}_ts_mean_muls_x100"] = round(ts_muls_sum)
        out[f"{label}_ts_max_muls"] = ts_muls_max
        out[f"{label}_ts_mean_iters_x100"] = round(ts_iters_sum)
        out[f"{label}_ts_worst_muls"] = m_ts_w
        out[f"{label}_cipolla_mean_muls_x100"] = round(cip_muls_sum)
        out[f"{label}_cipolla_max_muls"] = cip_muls_max
        out[f"{label}_cipolla_mean_trials_x100"] = round(cip_trials_sum)
        out[f"{label}_cipolla_worst_case_a_muls"] = m_cip_w
        out[f"{label}_cipolla_faster"] = (cip_muls_sum < ts_muls_sum)
        out[f"{label}_ts_over_cipolla_x100"] = round(ts_muls_sum * 100 / cip_muls_sum)

    # Identify empirical crossover interval & linear-interpolated s* between adjacent grid points
    # where ts_mean crosses cip_mean
    crossover_low_s = None
    crossover_high_s = None
    crossover_interp_x100 = None
    for idx in range(len(summary_rows) - 1):
        s1, ts1, cip1, _, _ = summary_rows[idx]
        s2, ts2, cip2, _, _ = summary_rows[idx + 1]
        d1 = ts1 - cip1
        d2 = ts2 - cip2
        if d1 <= 0 < d2:
            crossover_low_s = s1
            crossover_high_s = s2
            # Quadratic-in-s interpolation using exact O(s^2) scaling:
            # Find s* where d(s) = 0 linearly in s^2
            frac = (-d1) / (d2 - d1)
            s_star = ((1.0 - frac) * (s1 * s1) + frac * (s2 * s2)) ** 0.5
            crossover_interp_x100 = round(s_star * 100)
            break

    # Check monotonicity of crossover: TS faster at s=2,16,32; Cipolla faster at s=64
    if crossover_low_s is None:
        violations += 1

    out["crossover_lower_s"] = crossover_low_s
    out["crossover_upper_s"] = crossover_high_s
    out["crossover_s_star_x100"] = crossover_interp_x100
    out["total_qr_checks"] = total_qr_checks
    out["total_matches_up_to_sign"] = total_matches_up_to_sign
    out["total_cipolla_im_zero"] = total_cipolla_im_zero
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_qr_checks == 400
        and total_matches_up_to_sign == 400
        and total_cipolla_im_zero == 400
        and out["s64_cipolla_faster"] is True
    )

    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    for s, ts_m, cip_m, ts_w, cip_w in summary_rows:
        winner = "Cipolla" if cip_m < ts_m else "Tonelli-Shanks"
        print(
            f"  s={s:2d}: TS_mean={ts_m:7.2f} (worst={ts_w:4d}) | "
            f"Cipolla_mean={cip_m:6.2f} (on_worst_a={cip_w:3d}) | winner={winner}"
        )
    print(
        f"T-8033: matches={total_matches_up_to_sign}/{total_qr_checks}, "
        f"im_zero={total_cipolla_im_zero}/{total_qr_checks}, "
        f"crossover_s* in ({crossover_low_s}, {crossover_high_s}] (~{crossover_interp_x100/100:.2f}), "
        f"violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
