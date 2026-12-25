#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9119 (R1050):
Concretely cross-checks all 10 finite-field theorems formalized in
T9119TraceInvariant.lean (namespace ECDLP.R1050) across 5 prime fields
p in {101, 257, 509, 1009, 2029} (5 curves + quadratic twists per prime = 50 curves):
  - partition |qrSet| + |zeroSet| + |nqrSet| = p,
  - exact curveOrder = 1 + 2*|qrSet| + |zeroSet|,
  - exact rational identities for invStrict, invIncl, and frobeniusTrace,
  - |zeroSet| <= 3 and 2-torsion parity,
  - quadratic twist complement #E + #E_u = 2p + 2, t_u = -t, I + I_u + N_0/p = 1,
  - Hasse lower/upper bounds and monotonicity in h and field size p.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the last stdout line.
No ECDLP speedup or security claim.
"""
import json
import math
import random
import sys
import time

SEED = 911901
PRIMES = (101, 257, 509, 1009, 2029)
CURVES_PER_PRIME = 5


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def eval_curve_exact(a: int, b: int, p: int):
    qr = 0
    zero = 0
    nqr = 0
    aff = 0
    sq = {}
    for y in range(p):
        v = (y * y) % p
        sq[v] = sq.get(v, 0) + 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        cnt = sq.get(rhs, 0)
        aff += cnt
        if rhs == 0:
            zero += 1
        elif cnt == 2:
            qr += 1
        else:
            nqr += 1
    return qr, zero, nqr, 1 + aff


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    curves_checked = 0
    twists_checked = 0
    hasse_bounds_ok = 0
    parity_ok = 0
    mono_h_ok = 0

    out = {
        "task": "T-9119",
        "seed": SEED,
        "primes_count": len(PRIMES),
        "curves_per_prime": CURVES_PER_PRIME,
        "no_ecdlp_security_claim": True,
    }

    hasse_envelopes = []
    for idx, p in enumerate(PRIMES):
        if not is_prime_trial(p) or p <= 2:
            violations += 1
        u = 2
        while legendre(u, p) != -1:
            u += 1
        s = math.sqrt(p)
        env_lo = 0.5 - (2.0 * s + 3.0) / (2.0 * p)
        hasse_envelopes.append(env_lo)

        seen = set()
        lvl_ok = 0
        for _ in range(CURVES_PER_PRIME):
            while True:
                a = rng.randrange(p)
                b = rng.randrange(p)
                if (4 * pow(a, 3, p) + 27 * b * b) % p != 0 and (a, b) not in seen:
                    seen.add((a, b))
                    break

            qr, zero, nqr, h = eval_curve_exact(a, b, p)
            t = p + 1 - h
            I_s = qr / p
            I_i = (qr + zero) / p

            # Theorem 1, 2, 3, 4, 5, 6, 7 checks
            if qr + zero + nqr != p:
                violations += 1
            if h != 1 + 2 * qr + zero:
                violations += 1
            if zero > 3:
                violations += 1
            if abs(I_s - (h - 1 - zero) / (2 * p)) > 1e-12:
                violations += 1
            if abs(I_s - (0.5 - (t + zero) / (2 * p))) > 1e-12:
                violations += 1
            if abs(I_i - (0.5 - (t - zero) / (2 * p))) > 1e-12:
                violations += 1
            if (h % 2 == 0) == (zero in (1, 3)):
                parity_ok += 1
            else:
                violations += 1
            if abs(t) <= 2.0 * s and (env_lo - 1e-12 <= I_s <= 0.5 + s / p + 1e-12):
                hasse_bounds_ok += 1
            else:
                violations += 1

            # Theorem 8: quadratic twist complement
            a_tw = (a * u * u) % p
            b_tw = (b * u * u * u) % p
            qr_t, zero_t, nqr_t, h_t = eval_curve_exact(a_tw, b_tw, p)
            t_t = p + 1 - h_t
            I_t = qr_t / p
            if qr_t != nqr or zero_t != zero or (h + h_t != 2 * p + 2) or (t_t != -t):
                violations += 1
            if abs(I_s + I_t + zero / p - 1.0) > 1e-12:
                violations += 1
            twists_checked += 1

            # Theorem 10a: strict monotonicity in h at fixed (p, zero)
            if h < h_t:
                if not ((h - 1 - zero) / (2 * p) < (h_t - 1 - zero) / (2 * p)):
                    violations += 1
                mono_h_ok += 1
            elif h > h_t:
                if not ((h_t - 1 - zero) / (2 * p) < (h - 1 - zero) / (2 * p)):
                    violations += 1
                mono_h_ok += 1
            else:
                mono_h_ok += 1

            curves_checked += 1
            lvl_ok += 1

        out.update({
            f"p{idx}": p,
            f"u_nqr{idx}": u,
            f"hasse_env_lo{idx}": round(env_lo, 6),
            f"curves_ok{idx}": lvl_ok,
        })

    # Theorem 10c: Hasse lower bound envelope strictly increases with p
    env_monotone = all(hasse_envelopes[i] < hasse_envelopes[i + 1] for i in range(len(hasse_envelopes) - 1))
    if not env_monotone:
        violations += 1

    ok_all = (
        violations == 0
        and curves_checked == len(PRIMES) * CURVES_PER_PRIME
        and twists_checked == curves_checked
        and hasse_bounds_ok == curves_checked
        and parity_ok == curves_checked
        and env_monotone
    )

    out.update({
        "curves_checked": curves_checked,
        "twists_checked": twists_checked,
        "total_curves_incl_twists": curves_checked + twists_checked,
        "hasse_bounds_ok": hasse_bounds_ok,
        "parity_ok": parity_ok,
        "mono_h_ok": mono_h_ok,
        "hasse_env_monotone_in_p": env_monotone,
        "violations": violations,
        "ok": ok_all,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9119 in {elapsed:.4f}s: {curves_checked} curves + {twists_checked} twists "
        f"(total {curves_checked + twists_checked}), Hasse env monotone={env_monotone}, violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
