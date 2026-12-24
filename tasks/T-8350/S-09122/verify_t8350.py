#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8350:
Extended-range higher moments of CM j=0 versus non-CM Frobenius traces on
all primes p in [10000, 20000].

Computes exact Frobenius traces
  t_p = p + 1 - #E(F_p) = -sum_{x=0}^{p-1} chi_p(x^3 + A x + B)
via exact quadratic-residue lookup tables for E: y^2 = x^3 + 7 (CM j=0) and
the non-CM control E': y^2 = x^3 + x + 7 (discriminant 1327 < 10000, so
non-singular on the whole interval).  Normalizes a_p = t_p/(2 sqrt(p)) and
computes empirical E[a_p^2], E[a_p^4], E[a_p^6], E[a_p^8].

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Empirical finite-range
moment test only; no asymptotic equidistribution or cryptographic claim.
"""
import json
import math

LO = 10000
HI = 20000
CM_A, CM_B = 0, 7
CTRL_A, CTRL_B = 1, 7


def sieve_primes(n):
    is_prime = bytearray(b"\x01") * (n + 1)
    is_prime[0:2] = b"\x00\x00"
    limit = int(n ** 0.5) + 1
    for i in range(2, limit):
        if is_prime[i]:
            count = ((n - i * i) // i) + 1
            is_prime[i * i:n + 1:i] = b"\x00" * count
    return [i for i in range(2, n + 1) if is_prime[i]]


def moments(items):
    n = len(items)
    out = []
    for power in (2, 4, 6, 8):
        total = 0.0
        for p, t in items:
            a = t / (2.0 * math.sqrt(p))
            total += a ** power
        out.append(total / n)
    return out


def main():
    violations = 0
    primes = [p for p in sieve_primes(HI) if p >= LO]
    cm_p2 = []
    cm_p1 = []
    ctrl_items = []
    t0_trunc = 0
    for p in primes:
        qr = bytearray(p)
        for y in range(1, (p - 1) // 2 + 1):
            qr[(y * y) % p] = 1
        sum_cm = 0
        sum_ctrl = 0
        for x in range(p):
            x2 = (x * x) % p
            v_cm = (x2 * x + CM_A * x + CM_B) % p
            if v_cm != 0:
                sum_cm += 1 if qr[v_cm] else -1
            v_ctrl = (x2 * x + CTRL_A * x + CTRL_B) % p
            if v_ctrl != 0:
                sum_ctrl += 1 if qr[v_ctrl] else -1
        t_cm = -sum_cm
        t_ctrl = -sum_ctrl
        # Exact Hasse sanity bounds.
        if t_cm * t_cm > 4 * p or t_ctrl * t_ctrl > 4 * p:
            violations += 1
        if p % 3 == 2:
            cm_p2.append((p, t_cm))
        else:
            cm_p1.append((p, t_cm))
        ctrl_items.append((p, t_ctrl))

    n_primes = len(primes)
    n_p1 = len(cm_p1)
    n_p2 = len(cm_p2)
    n_ctrl = len(ctrl_items)
    cm_p2_zero_ok = all(t == 0 for _, t in cm_p2)
    if not cm_p2_zero_ok:
        violations += 1

    cm_m2, cm_m4, cm_m6, cm_m8 = moments(cm_p1)
    ct_m2, ct_m4, ct_m6, ct_m8 = moments([(p, t) for p, t in ctrl_items])

    cm_m2_ok = 0.45 <= cm_m2 <= 0.55
    cm_m4_ok = 0.30 <= cm_m4 <= 0.45
    cm_m6_ok = 0.24 <= cm_m6 <= 0.38
    cm_m8_ok = 0.20 <= cm_m8 <= 0.34
    ct_m2_ok = 0.20 <= ct_m2 <= 0.30
    ct_m4_ok = 0.09 <= ct_m4 <= 0.17
    ct_m6_ok = 0.04 <= ct_m6 <= 0.12
    ct_m8_ok = 0.02 <= ct_m8 <= 0.10
    separated_ok = (
        cm_m2_ok and cm_m4_ok and cm_m6_ok and cm_m8_ok
        and ct_m2_ok and ct_m4_ok and ct_m6_ok and ct_m8_ok
    )
    if not (separated_ok and n_ctrl == n_primes):
        violations += 1

    out = {
        "task_id": "T-8350",
        "range_lo": LO,
        "range_hi": HI,
        "primes_total": n_primes,
        "cm_p1_mod3_count": n_p1,
        "cm_p2_mod3_count": n_p2,
        "control_count": n_ctrl,
        "cm_p2_all_traces_zero": cm_p2_zero_ok,
        "cm_E_a2": round(cm_m2, 6),
        "cm_E_a4": round(cm_m4, 6),
        "cm_E_a6": round(cm_m6, 6),
        "cm_E_a8": round(cm_m8, 6),
        "cm_arcsine_E_a2": 0.5,
        "cm_arcsine_E_a4": 0.375,
        "cm_arcsine_E_a6": 0.3125,
        "cm_arcsine_E_a8": 0.2734375,
        "control_E_a2": round(ct_m2, 6),
        "control_E_a4": round(ct_m4, 6),
        "control_E_a6": round(ct_m6, 6),
        "control_E_a8": round(ct_m8, 6),
        "control_sato_tate_E_a2": 0.25,
        "control_sato_tate_E_a4": 0.125,
        "control_sato_tate_E_a6": 0.078125,
        "control_sato_tate_E_a8": 0.0546875,
        "cm_m2_interval_ok": cm_m2_ok,
        "cm_m4_interval_ok": cm_m4_ok,
        "cm_m6_interval_ok": cm_m6_ok,
        "cm_m8_interval_ok": cm_m8_ok,
        "control_m2_interval_ok": ct_m2_ok,
        "control_m4_interval_ok": ct_m4_ok,
        "control_m6_interval_ok": ct_m6_ok,
        "control_m8_interval_ok": ct_m8_ok,
        "moments_separated_ok": separated_ok,
        "control_non_singular_on_range_ok": (1327 < LO),
        "no_asymptotic_equidistribution_claim": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and n_primes == 1033
            and n_p1 + n_p2 == n_primes
            and n_ctrl == n_primes
            and cm_p2_zero_ok
            and separated_ok
            and 1327 < LO
        ),
    }
    print("T-8350 CM vs non-CM Frobenius trace moments on primes [10000,20000].")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
