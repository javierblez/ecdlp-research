#!/usr/bin/env python3
"""Pure-stdlib verifier for T-8177: Hasse-CRT trace uniqueness on concrete curves."""
import json
import math
import time

ELLS = [2, 3, 5, 7, 11]
M = 1
for ell in ELLS:
    M *= ell


def is_prime(n: int) -> bool:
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
    return 1 if r == 1 else -1


def curve_trace(p: int, a: int, b: int) -> int:
    """Exact Frobenius trace t = p + 1 - #E(F_p) via Legendre character sum."""
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        s += legendre(rhs, p)
    n_points = p + 1 + s
    return p + 1 - n_points


def crt(residues, moduli):
    """Incremental CRT; returns unique r mod prod(moduli)."""
    r, mod = 0, 1
    for ai, mi in zip(residues, moduli):
        # r + mod*k == ai (mod mi); mod and mi are coprime here.
        k = ((ai - r) % mi) * pow(mod % mi, -1, mi) % mi
        r = r + mod * k
        mod *= mi
    return r % mod, mod


def verify_curve(p: int, a: int, b: int):
    assert is_prime(p), "p must be prime"
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert disc != 0, "curve must be non-singular"
    t = curve_trace(p, a, b)
    assert t * t <= 4 * p, "Hasse bound"
    residues = [t % ell for ell in ELLS]
    r, mod = crt(residues, ELLS)
    assert mod == M == 2310
    assert all(r % ell == t % ell for ell in ELLS)
    bound_sq = 4 * p
    lim = math.isqrt(bound_sq)
    candidates = []
    # All integer t0 in [-lim, lim]; scan residue class r mod M.
    start = -lim + ((r - (-lim)) % M)
    for t0 in range(start, lim + 1, M):
        if t0 * t0 <= bound_sq:
            candidates.append(t0)
    assert candidates == [t], f"expected unique candidate {t}, got {candidates}"
    assert M * M > 16 * p
    # Direct statement of H1 consequence over the full Hasse interval:
    hasse = [t0 for t0 in range(-lim, lim + 1) if t0 * t0 <= 4 * p]
    for t1 in hasse:
        for t2 in hasse:
            if (t1 - t2) % M == 0:
                assert t1 == t2
    n_points = p + 1 - t
    return {
        "p": p,
        "a": a,
        "b": b,
        "trace_residues_mod_2_3_5_7_11": residues,
        "crt_remainder_mod_2310": r,
        "M": M,
        "M_squared": M * M,
        "16p": 16 * p,
        "hasse_interval_radius_floor": lim,
        "hasse_candidates_congruent_mod_M": candidates,
        "exact_trace": t,
        "group_order_p_plus_1_minus_t": n_points,
        "point_count_crosscheck": p + 1 + sum(
            legendre((x * x * x + a * x + b) % p, p) for x in range(p)
        ),
    }


def main():
    t0 = time.time()
    curves = [(1009, 1, 1), (10007, 1, 2)]
    rows = []
    for p, a, b in curves:
        row = verify_curve(p, a, b)
        assert row["group_order_p_plus_1_minus_t"] == row["point_count_crosscheck"]
        rows.append(row)
    out = {
        "ok": True,
        "theorem": "ECDLP.R356.H1",
        "ells": ELLS,
        "M": M,
        "curves_verified": len(rows),
        "unique_crt_reconstructions": sum(
            1 for row in rows
            if row["hasse_candidates_congruent_mod_M"] == [row["exact_trace"]]
        ),
        "rows": rows,
        "elapsed_s": round(time.time() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
