#!/usr/bin/env python3
"""Exact Legendre-symbol verification of Frobenius trace moments for j=0 CM
curve E: y^2 = x^3 + 7 versus non-CM control E': y^2 = x^3 + x + 7.

Pure Python standard library only.  For each prime p, the trace is
t_p = p + 1 - #E(F_p) = -sum_{x in F_p} chi(x^3 + A x + B),
computed exactly with a quadratic-residue lookup table built from y^2 mod p.
"""
import json
import math

LO, HI = 1000, 10000
CTRL_HI = 5000
CM_A, CM_B = 0, 7
CTRL_A, CTRL_B = 1, 7


def primes_in(lo, hi):
    sieve = bytearray(b"\x01") * (hi + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(hi ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:hi + 1:i] = b"\x00" * (((hi - i * i) // i) + 1)
    return [p for p in range(max(lo, 2), hi + 1) if sieve[p]]


def trace_qr(A, B, p):
    """Exact t_p via quadratic-residue table and Legendre sum."""
    qr = bytearray(p)
    for y in range(1, (p + 1) // 2):
        qr[(y * y) % p] = 1
    s = 0
    for x in range(p):
        v = (((x * x) % p) * x + A * x + B) % p
        if qr[v]:
            s += 1
        elif v:
            s -= 1
    return -s


def trace_pow(A, B, p):
    """Independent exact t_p via Euler's criterion pow(v,(p-1)//2,p)."""
    e = (p - 1) // 2
    s = 0
    for x in range(p):
        v = (((x * x) % p) * x + A * x + B) % p
        r = pow(v, e, p)
        if r == 1:
            s += 1
        elif r == p - 1:
            s -= 1
    return -s


def cornacchia_trace_set(p):
    """For p = 1 mod 3, return the six possible CM traces for sextic twists of
    y^2 = x^3 + D, obtained from p = a^2 + 3 b^2: {+-2a, +-(a+3b), +-(a-3b)}."""
    for b in range(0, int(math.isqrt(p // 3)) + 1):
        rem = p - 3 * b * b
        a = math.isqrt(rem)
        if a * a == rem:
            vals = {2 * a, -2 * a, a + 3 * b, -(a + 3 * b),
                    a - 3 * b, -(a - 3 * b)}
            return sorted(vals)
    raise AssertionError("no p = a^2 + 3 b^2 representation for p=%d" % p)


def normalized_moments(traces, primes):
    a = [t / (2.0 * math.sqrt(p)) for t, p in zip(traces, primes)]
    n = len(a)
    return {
        "n": n,
        "mean": sum(a) / n,
        "m2": sum(x * x for x in a) / n,
        "m4": sum(x ** 4 for x in a) / n,
        "max_abs": max(abs(x) for x in a),
    }


def main():
    ps = primes_in(LO, HI)
    assert len(ps) == 1061, len(ps)

    traces = {}
    pow_checked = 0
    for idx, p in enumerate(ps):
        t = trace_qr(CM_A, CM_B, p)
        assert t * t <= 4 * p, ("Hasse bound", p, t)
        traces[p] = t
        # Independent Euler-criterion cross-check every 50th prime (20 primes).
        if idx % 50 == 0:
            assert t == trace_pow(CM_A, CM_B, p), ("pow mismatch", p, t)
            pow_checked += 1
    # Also cross-check one p=1 mod 3 and one p=2 mod 3 of larger size.
    for p in (9941, 9949):
        if p in traces:
            assert traces[p] == trace_pow(CM_A, CM_B, p)
            pow_checked += 1

    p_mod2 = [p for p in ps if p % 3 == 2]
    p_mod1 = [p for p in ps if p % 3 == 1]
    ss_nonzero = [(p, traces[p]) for p in p_mod2 if traces[p] != 0]

    # Structural Cornacchia check for all p = 1 mod 3.
    cornacchia_bad = []
    for p in p_mod1:
        if traces[p] not in cornacchia_trace_set(p):
            cornacchia_bad.append((p, traces[p]))

    cm = normalized_moments([traces[p] for p in p_mod1], p_mod1)

    # Non-CM control curve on [1000,5000]; discard singular primes.
    ctrl_primes = []
    ctrl_traces = []
    singular = []
    disc = (4 * CTRL_A ** 3 + 27 * CTRL_B ** 2)
    for idx, p in enumerate(primes_in(LO, CTRL_HI)):
        if (4 * (CTRL_A ** 3) + 27 * (CTRL_B ** 2)) % p == 0:
            singular.append(p)
            continue
        t = trace_qr(CTRL_A, CTRL_B, p)
        assert t * t <= 4 * p
        if idx % 50 == 0:
            assert t == trace_pow(CTRL_A, CTRL_B, p), ("ctrl pow mismatch", p)
        ctrl_primes.append(p)
        ctrl_traces.append(t)
    ctrl = normalized_moments(ctrl_traces, ctrl_primes)

    ok = (
        len(ps) == 1061
        and len(p_mod2) == 530
        and len(p_mod1) == 531
        and len(ss_nonzero) == 0
        and len(cornacchia_bad) == 0
        and all(traces[p] * traces[p] <= 4 * p for p in p_mod1)
        and 0.45 <= cm["m2"] <= 0.55
        and abs(cm["m4"] - 3.0 / 8.0) <= 0.08
        and abs(ctrl["m2"] - 1.0 / 4.0) <= 0.05
        and abs(ctrl["m4"] - 1.0 / 8.0) <= 0.05
        and len(singular) == 1 and singular[0] == 1327
    )

    out = {
        "ok": ok,
        "n_primes_1000_10000": len(ps),
        "n_p_2_mod_3": len(p_mod2),
        "n_p_1_mod_3": len(p_mod1),
        "supersingular_rate_p_2_mod_3": 1.0 - len(ss_nonzero) / len(p_mod2),
        "supersingular_nonzero_exceptions": ss_nonzero,
        "cornacchia_mismatches_p_1_mod_3": cornacchia_bad,
        "pow_cross_checks": pow_checked,
        "cm_j0": {
            "curve": "y^2=x^3+7",
            "range": [LO, HI],
            "n": cm["n"],
            "mean_a": round(cm["mean"], 6),
            "E_a2": round(cm["m2"], 6),
            "E_a4": round(cm["m4"], 6),
            "max_abs_a": round(cm["max_abs"], 6),
            "arcsine_E_a2": 0.5,
            "arcsine_E_a4": 0.375,
            "E_a2_in_0.45_0.55": 0.45 <= cm["m2"] <= 0.55,
        },
        "noncm_control": {
            "curve": "y^2=x^3+x+7",
            "range": [LO, CTRL_HI],
            "singular_primes_excluded": singular,
            "n": ctrl["n"],
            "mean_a": round(ctrl["mean"], 6),
            "E_a2": round(ctrl["m2"], 6),
            "E_a4": round(ctrl["m4"], 6),
            "max_abs_a": round(ctrl["max_abs"], 6),
            "sato_tate_E_a2": 0.25,
            "sato_tate_E_a4": 0.125,
        },
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
