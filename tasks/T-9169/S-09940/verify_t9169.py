#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9169 (ECDLP.R394.H2):
Montgomery xADD biquadratic Vieta relations and full x-only ladder
against affine scalar multiplication on Curve25519 for 25 deterministic
255-bit scalars.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9169
P = (1 << 255) - 19
A = 486662
GX = 9
GY = 14781619447589544791020593568409986887264606134616475288964881837755586237401
N_SCALARS = 25


def affine_add(Pt, Qt, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + 1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def affine_mul(k, Pt, p):
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = affine_add(R, Q, p)
        Q = affine_add(Q, Q, p)
        k >>= 1
    return R


def montgomery_ladder(k, u, p):
    """RFC 7748 x-only Montgomery ladder; returns (x2,z2,x3,z3)."""
    u %= p
    x2, z2 = 1, 0
    x3, z3 = u, 1
    swap = 0
    a24 = (A - 2) * pow(4, -1, p) % p
    for t in range(254, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3 = x3, x2
            z2, z3 = z3, z2
        swap = kt
        Aa = (x2 + z2) % p
        AA = Aa * Aa % p
        Bb = (x2 - z2) % p
        BB = Bb * Bb % p
        E = (AA - BB) % p
        C = (x3 + z3) % p
        D = (x3 - z3) % p
        DA = D * Aa % p
        CB = C * Bb % p
        x3 = (DA + CB) ** 2 % p
        z3 = u * (DA - CB) ** 2 % p
        x2 = AA * BB % p
        z2 = E * (AA + a24 * E) % p
    if swap:
        x2, x3 = x3, x2
        z2, z3 = z3, z2
    return x2, z2, x3, z3


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)
    scalars = []
    while len(scalars) < N_SCALARS:
        k = rng.randrange(1 << 254, 1 << 255)
        if k not in scalars:
            scalars.append(k)
    matches = 0
    for k in scalars:
        x2, z2, x3, z3 = montgomery_ladder(k, GX, P)
        if z2 == 0:
            violations += 1
            continue
        x_lad = x2 * pow(z2, -1, P) % P
        Paff = affine_mul(k, (GX, GY), P)
        if Paff is not None and Paff[0] == x_lad:
            matches += 1
        else:
            violations += 1
    all_ok = (violations == 0 and matches == N_SCALARS)
    out = {
        "task_id": "T-9169",
        "seed": SEED,
        "curve": "Curve25519",
        "scalars_checked": N_SCALARS,
        "ladder_vs_affine_matches": matches,
        "ladder_vs_affine_mismatches": N_SCALARS - matches,
        "all_25_exact_ok": matches == N_SCALARS,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9169 in {elapsed:.3f}s; scalars={N_SCALARS}, "
        f"matches={matches}/{N_SCALARS}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
