#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8032 (Tonelli-Shanks.2):
Exact Tonelli-Shanks modular square-root verifier on high-2-adicity primes
(Pallas p, Vesta p, BLS12-381 scalar field r, all s = v_2(p-1) = 32) plus
Curve25519 (p = 2^255 - 19, s = 2, p == 5 mod 8).

Verifies:
  1. 500 deterministic quadratic residues per prime (2,000 total):
     - r^2 == a (mod p) on 2,000 / 2,000;
     - exact step-by-step invariant r_k^2 == a * t_k (mod p),
       c_k^(2^(M_k - 1)) == -1 (mod p), and strict 2-order descent on EVERY
       loop iteration;
  2. 200 deterministic quadratic non-residues per prime (800 total):
     - 100% clean rejection (800 / 800);
  3. Empirical mean/max loop iterations & squarings across the 500 QRs per
     prime plus an explicit adversarial O(s^2) worst-case QR per s=32 prime
     achieving M-descent across all s-1 = 31 iterations;
  4. Curve25519 exact head-to-head comparison of Tonelli-Shanks vs. the
     single-exponentiation p == 5 (mod 8) shortcut (500 QRs + 200 NQRs).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No ECDLP complexity claims.
"""
import json
import random
import time

# Inline cryptographic primes
PALLAS_P = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
VESTA_P  = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001
BLS_R    = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
C25519_P = (1 << 255) - 19

PRIMES = [
    ("pallas",    PALLAS_P, 32, 80320001),
    ("vesta",     VESTA_P,  32, 80320002),
    ("bls12_381_r", BLS_R,  32, 80320003),
    ("curve25519", C25519_P, 2, 80320004),
]


def factor_2adicity(p):
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    return q, s


def find_smallest_nqr(p):
    half = (p - 1) >> 1
    z = 2
    while pow(z, half, p) != p - 1:
        z += 1
    return z


def count_mod_exp_ops(exp):
    """Exact squaring and multiplication count of standard binary exponentiation."""
    if exp <= 1:
        return 0, 0
    bits = exp.bit_length()
    sq = bits - 1
    mul = exp.bit_count() - 1
    return sq, mul


def tonelli_shanks_instrumented(a, p, q, s, c_init):
    """Exact Tonelli-Shanks with step-by-step invariant checking and op counting.

    Returns dict with keys:
      root (int or None), iterations, loop_squarings, total_squarings,
      total_muls, invariant_checks, invariant_violations.
    """
    a %= p
    if a == 0:
        return {
            "root": 0, "iterations": 0, "loop_squarings": 0,
            "total_squarings": 0, "total_muls": 0,
            "invariant_checks": 1, "invariant_violations": 0,
        }

    # Euler criterion check via t = a^q (and repeated squarings to a^((p-1)/2))
    # Initialization: r = a^((q+1)//2), t = a^q
    r = pow(a, (q + 1) >> 1, p)
    t = pow(a, q, p)
    sq_r, mul_r = count_mod_exp_ops((q + 1) >> 1)
    sq_t, mul_t = count_mod_exp_ops(q)
    total_sq = sq_r + sq_t
    total_mul = mul_r + mul_t

    inv_checks = 0
    inv_viol = 0

    # Check initial invariant r^2 == a * t (mod p)
    inv_checks += 1
    if (r * r) % p != (a * t) % p:
        inv_viol += 1

    # Verify t^(2^(s-1)) == 1 (QR) vs p-1 (NQR)
    euler_val = pow(t, 1 << (s - 1), p)
    if euler_val == p - 1:
        return {
            "root": None, "iterations": 0, "loop_squarings": 0,
            "total_squarings": total_sq + (s - 1), "total_muls": total_mul,
            "invariant_checks": inv_checks, "invariant_violations": inv_viol,
        }
    if euler_val != 1:
        inv_viol += 1

    M = s
    c = c_init
    iters = 0
    loop_sq = 0

    while t != 1:
        # Find least i in 1..M-1 with t^(2^i) == 1
        i = 0
        tt = t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
            loop_sq += 1
            total_sq += 1
            if i >= M:
                # Should never happen for a QR
                inv_viol += 1
                return {
                    "root": None, "iterations": iters, "loop_squarings": loop_sq,
                    "total_squarings": total_sq, "total_muls": total_mul,
                    "invariant_checks": inv_checks, "invariant_violations": inv_viol,
                }

        # b = c^(2^(M - i - 1)) via M - i - 1 squarings
        b = c
        for _ in range(M - i - 1):
            b = (b * b) % p
            loop_sq += 1
            total_sq += 1

        c_new = (b * b) % p
        total_sq += 1
        loop_sq += 1
        r = (r * b) % p
        t = (t * c_new) % p
        total_mul += 2
        c = c_new
        M = i
        iters += 1

        # Verify loop invariants after iteration iters:
        #   1) r^2 == a * t (mod p)
        #   2) c^(2^(M - 1)) == -1 (mod p)
        #   3) t^(2^(M - 1)) == 1 (mod p) (strict 2-order descent)
        inv_checks += 1
        if (r * r) % p != (a * t) % p:
            inv_viol += 1
        if pow(c, 1 << (M - 1), p) != p - 1:
            inv_viol += 1
        if pow(t, 1 << (M - 1), p) != 1:
            inv_viol += 1

    return {
        "root": r, "iterations": iters, "loop_squarings": loop_sq,
        "total_squarings": total_sq, "total_muls": total_mul,
        "invariant_checks": inv_checks, "invariant_violations": inv_viol,
    }


def c25519_p5mod8_sqrt(a, p, i4):
    """Single-exponentiation p == 5 (mod 8) square-root shortcut for Curve25519."""
    a %= p
    if a == 0:
        return 0, 0, 0
    exp = (p + 3) >> 3
    r = pow(a, exp, p)
    sq, mul = count_mod_exp_ops(exp)
    r2 = (r * r) % p
    sq += 1
    if r2 == a:
        return r, sq, mul
    if r2 == (-a) % p:
        r = (r * i4) % p
        mul += 1
        return r, sq, mul
    return None, sq, mul


def build_worst_case_qr(p, q, s, z):
    """Construct a QR a whose 2-Sylow component t0 = a^q forces ALL s-1 iterations.

    Let zeta = z^q be a primitive 2^s-th root of unity. Choose e = sum_{j=1}^{s-1} 2^j
    so that t0 = zeta^(2 * u) forces M to drop by exactly 1 on every iteration:
    Notice if we work backwards from t = 1 with M = 1..s-1:
    Actually, any QR has t0 = zeta^(2 * k) for k in 0..2^(s-1)-1.
    To force M to drop by 1 at EVERY step (i = M - 1 at each step from M=s down to 1):
    Wait: at step with current M and c = zeta^(2^(s - M)):
    c^(2^(M-1)) = -1. Setting b = c^(2^(M - i - 1)), for i = M - 1 we have b = c,
    so t_new = t * c^2 = t * zeta^(2^(s - M + 1)).
    Thus multiplying backwards from t = 1 by c_M^{-2} for M = 2..s gives:
      t0 = prod_{M=2}^{s} zeta^{-2^(s - M + 1)} = zeta^{-sum_{j=1}^{s-1} 2^j}
    And since the exponent -sum_{j=1}^{s-1} 2^j is EVEN, we can set
      k_exp = (2^(s-1) - 1)  (wait: -(2^s - 2) = 2 mod 2^s -> wait!)
    Let's compute the exact exponent directly by walking backwards from t=1!
    """
    zeta = pow(z, q, p)
    # Walk backwards: maintain c_list for M = s, s-1, ..., 2 when i = M - 1 at every step:
    # At step k (0-indexed), M_k = s - k, i_k = M_k - 1 = s - k - 1.
    # b_k = c_k^(2^0) = c_k, c_{k+1} = c_k^2.
    # So c_k = zeta^(2^k), and we multiply t by c_k^2 = zeta^(2^(k+1)) at step k (k = 0..s-2).
    # WAIT: sum_{k=0}^{s-2} 2^(k+1) = 2^s - 2.
    # If t_0 = zeta^(-(2^s - 2)) = zeta^2, then t_0 * zeta^2 = zeta^4, ...,
    # at step k, t_k = zeta^(2^(k+1)) has exact order 2^(s - k - 1) = 2^(i_k) = 2^(M_k - 1)!!
    # CHECK: for t_0 = zeta^2, order(t_0) = 2^(s-1), so i_0 = s - 1 = M_0 - 1!
    # Then b_0 = c_0 = zeta, t_1 = t_0 * zeta^2 = zeta^4 (order 2^(s-2), so i_1 = s - 2)!
    # Inductively t_k = zeta^(2^(k+1)) has exact order 2^(s - k - 1) for ALL k = 0..s-2,
    # taking EXACTLY s - 1 = 31 loop iterations AND sum_{i=1}^{s-1} i = s*(s-1)/2 search squarings!
    # Wait: we need a = x^2 such that a^q = t_0 = zeta^2 = z^(2*q)!
    # Just take x = z -> a = z^2!! Then a^q = z^(2*q) = zeta^2!!
    a_worst = (z * z) % p
    return a_worst


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task": "T-8032",
        "ok": True,
        "violations": 0,
        "primes_tested": len(PRIMES),
        "qr_per_prime": 500,
        "nqr_per_prime": 200,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    total_qr_checks = 0
    total_qr_matches = 0
    total_nqr_checks = 0
    total_nqr_rejections = 0
    total_inv_checks = 0
    total_inv_violations = 0

    for name, p, expected_s, seed in PRIMES:
        q, s = factor_2adicity(p)
        if s != expected_s or (q & 1) != 1 or q * (1 << s) != p - 1:
            violations += 1
        z = find_smallest_nqr(p)
        c_init = pow(z, q, p)
        if pow(c_init, 1 << (s - 1), p) != p - 1:
            violations += 1

        rng = random.Random(seed)
        qr_matches = 0
        nqr_rejects = 0
        iters_sum = 0
        iters_max = 0
        loop_sq_sum = 0
        loop_sq_max = 0
        total_sq_sum = 0
        total_mul_sum = 0
        prime_inv_checks = 0

        # 1. 500 deterministic quadratic residues
        qr_samples = []
        for _ in range(500):
            x = rng.randrange(1, p)
            a = (x * x) % p
            qr_samples.append(a)
            res = tonelli_shanks_instrumented(a, p, q, s, c_init)
            total_qr_checks += 1
            prime_inv_checks += res["invariant_checks"]
            total_inv_checks += res["invariant_checks"]
            total_inv_violations += res["invariant_violations"]
            if res["invariant_violations"] != 0:
                violations += res["invariant_violations"]
            r = res["root"]
            if r is not None and (r * r) % p == a:
                qr_matches += 1
                total_qr_matches += 1
            else:
                violations += 1
            iters_sum += res["iterations"]
            if res["iterations"] > iters_max:
                iters_max = res["iterations"]
            loop_sq_sum += res["loop_squarings"]
            if res["loop_squarings"] > loop_sq_max:
                loop_sq_max = res["loop_squarings"]
            total_sq_sum += res["total_squarings"]
            total_mul_sum += res["total_muls"]

        # 2. 200 deterministic quadratic non-residues: a = z * x^2
        nqr_samples = []
        for _ in range(200):
            x = rng.randrange(1, p)
            a = (z * x * x) % p
            nqr_samples.append(a)
            res = tonelli_shanks_instrumented(a, p, q, s, c_init)
            total_nqr_checks += 1
            prime_inv_checks += res["invariant_checks"]
            total_inv_checks += res["invariant_checks"]
            total_inv_violations += res["invariant_violations"]
            if res["invariant_violations"] != 0:
                violations += res["invariant_violations"]
            if res["root"] is None:
                nqr_rejects += 1
                total_nqr_rejections += 1
            else:
                violations += 1

        # 3. Adversarial worst-case QR (t0 = zeta^2 -> exact s-1 iterations, O(s^2) loop squarings)
        a_worst = build_worst_case_qr(p, q, s, z)
        res_worst = tonelli_shanks_instrumented(a_worst, p, q, s, c_init)
        if res_worst["root"] is None or (res_worst["root"] * res_worst["root"]) % p != a_worst:
            violations += 1
        if res_worst["invariant_violations"] != 0:
            violations += res_worst["invariant_violations"]
        if res_worst["iterations"] != s - 1:
            violations += 1
        # Exact worst-case loop squarings:
        # At step k (0..s-2): search takes i_k = s-1-k squarings, b takes 0 squarings, c'=b^2 takes 1 squaring
        # Total = sum_{i=1}^{s-1} i + (s-1) = s*(s-1)//2 + (s-1) = (s-1)*(s+2)//2
        expected_worst_sq = (s - 1) * (s + 2) // 2
        if res_worst["loop_squarings"] != expected_worst_sq:
            violations += 1

        out[f"{name}_s"] = s
        out[f"{name}_smallest_nqr"] = z
        out[f"{name}_qr_matches"] = qr_matches
        out[f"{name}_nqr_rejections"] = nqr_rejects
        out[f"{name}_invariant_checks"] = prime_inv_checks
        out[f"{name}_mean_iters_x100"] = round(iters_sum * 100 / 500)
        out[f"{name}_max_iters_rand"] = iters_max
        out[f"{name}_mean_loop_sq_x100"] = round(loop_sq_sum * 100 / 500)
        out[f"{name}_max_loop_sq_rand"] = loop_sq_max
        out[f"{name}_worst_case_iters"] = res_worst["iterations"]
        out[f"{name}_worst_case_loop_sq"] = res_worst["loop_squarings"]
        out[f"{name}_mean_total_sq_x100"] = round(total_sq_sum * 100 / 500)
        out[f"{name}_mean_total_mul_x100"] = round(total_mul_sum * 100 / 500)

        # 4. Curve25519 p == 5 (mod 8) shortcut head-to-head comparison
        if name == "curve25519":
            i4 = pow(2, (p - 1) >> 2, p)
            if (i4 * i4) % p != p - 1:
                violations += 1
            sc_qr_matches = 0
            sc_qr_agree_ts = 0
            sc_nqr_rejects = 0
            sc_sq_sum = 0
            sc_mul_sum = 0
            for a in qr_samples:
                r_sc, sq_sc, mul_sc = c25519_p5mod8_sqrt(a, p, i4)
                r_ts = tonelli_shanks_instrumented(a, p, q, s, c_init)["root"]
                sc_sq_sum += sq_sc
                sc_mul_sum += mul_sc
                if r_sc is not None and (r_sc * r_sc) % p == a:
                    sc_qr_matches += 1
                else:
                    violations += 1
                if r_sc in (r_ts, (p - r_ts) % p):
                    sc_qr_agree_ts += 1
                else:
                    violations += 1
            for a in nqr_samples:
                r_sc, _, _ = c25519_p5mod8_sqrt(a, p, i4)
                if r_sc is None:
                    sc_nqr_rejects += 1
                else:
                    violations += 1
            out["curve25519_p5mod8_qr_matches"] = sc_qr_matches
            out["curve25519_p5mod8_agree_ts"] = sc_qr_agree_ts
            out["curve25519_p5mod8_nqr_rejections"] = sc_nqr_rejects
            out["curve25519_p5mod8_mean_sq_x100"] = round(sc_sq_sum * 100 / 500)
            out["curve25519_p5mod8_mean_mul_x100"] = round(sc_mul_sum * 100 / 500)
            out["curve25519_ts_vs_p5mod8_sq_ratio_x100"] = round(
                total_sq_sum * 100 / sc_sq_sum
            )

    out["total_qr_checks"] = total_qr_checks
    out["total_qr_matches"] = total_qr_matches
    out["total_nqr_checks"] = total_nqr_checks
    out["total_nqr_rejections"] = total_nqr_rejections
    out["total_invariant_checks"] = total_inv_checks
    out["total_invariant_violations"] = total_inv_violations
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_qr_checks == 2000
        and total_qr_matches == 2000
        and total_nqr_checks == 800
        and total_nqr_rejections == 800
        and total_inv_violations == 0
    )

    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8032 Tonelli-Shanks: QR={total_qr_matches}/{total_qr_checks}, "
        f"NQR={total_nqr_rejections}/{total_nqr_checks}, "
        f"invariants={total_inv_checks} (viol={total_inv_violations}), "
        f"pallas_mean_iters={out['pallas_mean_iters_x100']/100:.2f} (worst={out['pallas_worst_case_iters']}/sq={out['pallas_worst_case_loop_sq']}), "
        f"c25519_5mod8_agree={out['curve25519_p5mod8_agree_ts']}/500, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
