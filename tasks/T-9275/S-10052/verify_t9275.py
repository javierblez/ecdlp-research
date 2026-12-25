#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9275:
Amortized cost model and speedup derivation for shared-table parallel BSGS.

Model:
  M = isqrt(r) + 1               (baby-step table entries / EC ops)
  total_ops(m) = M + m * E       (E = expected EC ops per target)
  per_target(m) = M/m + E
  sequential BSGS cost = 2*sqrt(r) per target
  S(m) = 2*sqrt(r) / (M/m + E)
Expected uniform-target BSGS has E = M/2 (average M/2 giant steps);
worst-case per-target giant cost is E = M.

This script checks algebraic monotonicity, diminishing returns, the
cost-balance knee m_knee = M/E (where fixed and per-target costs match),
the 90%-of-asymptote knee m_90 = 9*M/E, and numerical tables for
r = 2^16..2^256.  Formula-only verification; no ECDLP/security claim.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
"""
import json
import math
import sys
import time

SEED = 9275
BITS_LIST = (16, 32, 64, 128, 256)


def speedup(m, r, M, E):
    return 2.0 * math.sqrt(r) / (M / float(m) + E)


def main():
    t0 = time.perf_counter()
    violations = 0
    monotone_checks = 0
    diminishing_checks = 0
    half_asymptote_checks = 0
    m90_checks = 0

    out = {
        "task_id": "T-9275",
        "seed": SEED,
        "formula": "S(m)=2*sqrt(r)/(M/m+E), M=isqrt(r)+1",
        "assumptions": "r-bit prime subgroup; uniform targets; one EC add cost; E=M/2 expected giant steps (worst E=M)",
        "expected_E_rule": "E=M/2",
        "worst_E_rule": "E=M",
        "bits_list": ",".join(str(b) for b in BITS_LIST),
    }
    for bits in BITS_LIST:
        r = 1 << bits
        M = math.isqrt(r) + 1
        E_exp = M / 2.0
        S_inf = 2.0 * math.sqrt(r) / E_exp
        m_knee = M / E_exp  # expected = 2.0
        m90 = 9.0 * m_knee  # expected = 18.0
        # Verify m_knee gives half asymptote and m90 gives 90% asymptote.
        if abs(speedup(m_knee, r, M, E_exp) - 0.5 * S_inf) < 1e-7 * S_inf:
            half_asymptote_checks += 1
        else:
            violations += 1
        if abs(speedup(m90, r, M, E_exp) - 0.9 * S_inf) < 1e-7 * S_inf:
            m90_checks += 1
        else:
            violations += 1
        # Monotone increasing and diminishing marginal gains for m=1..256.
        prev_s = speedup(1, r, M, E_exp)
        prev_delta = None
        for m in range(2, 257):
            s = speedup(m, r, M, E_exp)
            delta = s - prev_s
            if s > prev_s:
                monotone_checks += 1
            else:
                violations += 1
            if prev_delta is not None:
                if delta < prev_delta:
                    diminishing_checks += 1
                else:
                    violations += 1
            prev_delta = delta
            prev_s = s
        # Worst-case E=M specialization.
        S_inf_worst = 2.0 * math.sqrt(r) / M
        m_knee_worst = M / M  # 1.0
        m90_worst = 9.0 * m_knee_worst
        out[f"b{bits}_m_knee_exp"] = round(m_knee, 6)
        out[f"b{bits}_m90_exp"] = round(m90, 6)
        out[f"b{bits}_S_inf_exp"] = round(S_inf, 6)
        out[f"b{bits}_S_m2_exp"] = round(speedup(2, r, M, E_exp), 6)
        out[f"b{bits}_S_m16_exp"] = round(speedup(16, r, M, E_exp), 6)
        out[f"b{bits}_m_knee_worst"] = round(m_knee_worst, 6)
        out[f"b{bits}_m90_worst"] = round(m90_worst, 6)
        out[f"b{bits}_S_inf_worst"] = round(S_inf_worst, 6)
        out[f"b{bits}_M_bits"] = M.bit_length()

    out["monotone_checks"] = monotone_checks
    out["diminishing_checks"] = diminishing_checks
    out["half_asymptote_knee_checks"] = half_asymptote_checks
    out["m90_knee_checks"] = m90_checks
    out["diminishing_returns_explanation"] = (
        "S(m)=S_inf*m/(m+m_knee); dS/dm>0, d2S/dm2<0; "
        "m_knee=M/E gives S=S_inf/2; m90=9*M/E gives 90% of asymptote")
    out["optimal_m_note"] = (
        "No finite unconstrained cost minimizer; cost-balance knee "
        "m_knee=M/E (expected E=M/2 ->2, saturation m90=18; "
        "worst E=M ->1, m90=9)")
    out["all_checks_ok"] = violations == 0
    out["no_ecdlp_security_claim"] = True
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if violations == 0 else "falsified"
    out["ok"] = violations == 0
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9275 in {elapsed:.3f}s; monotone={monotone_checks}, "
        f"diminishing={diminishing_checks}, half_asym={half_asymptote_checks}, "
        f"m90={m90_checks}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
