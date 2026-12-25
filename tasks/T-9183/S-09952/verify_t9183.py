#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9183 (ECDLP.R417J0.H3):
Barreto-Naehrig j = 0 GLV eigenvalue lam(u) and closed-form Z[omega] short basis on BN254.

Verifies on Ethereum BN254 (u = 4965661367192848881, E: y^2 = x^3 + 3, G = (1, 2)):
  1. Exact algebraic identities of ECDLP.R417J0.H3 over Z:
     - lam(u)^2 + lam(u) + 1 == 3*(12*u^2 + 1)*r(u)
     - v1_a + v1_b*lam == (6*u + 1)*r(u) and v2_a + v2_b*lam == 2*r(u)
     - det(v2, v1) == r(u), N(v1) == r(u), N(v2) == r(u), N(v1 - v2) == r(u)
  2. Unreduced [r]G = O, [r - 1]G = -G (NO k %= r reduction), and unique primitive cube
     root of unity beta in F_p satisfying beta^2 + beta + 1 = 0 (mod p) and
     phi(G) = (beta * x_G, y_G) == [lam(u)]G.
  3. Babai-rounded 2D GLV scalar decomposition k = k1 + k2*lam (mod r) using the exact
     closed-form short basis {v1, v2} across 25 deterministic 254-bit scalars (SEED = 9183):
     - Exact congruence (k1 + k2*lam - k) % r == 0 on 25/25 scalars;
     - Strict half-width bound max(|k1|, |k2|) < 2^128 on 25/25 scalars;
     - Exact elliptic-curve reconstruction [k]G == [k1]G + [k2]phi(G) on 25/25 scalars.
"""

import json
import random
import sys
import time


SEED = 9183
N_SCALARS = 25
U = 4965661367192848881
B_CURVE = 3
G = (1, 2)


def bn_p(u: int) -> int:
    return 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1


def bn_r(u: int) -> int:
    return 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1


def bn_lam(u: int) -> int:
    return 36 * u**3 + 18 * u**2 + 6 * u + 1


def eisen_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    """Exact unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def round_div(num: int, den: int) -> int:
    """Exact nearest-integer division for den > 0."""
    assert den > 0
    return (2 * num + den) // (2 * den)


def find_cube_roots_mod_p(p: int):
    assert (p - 1) % 3 == 0
    exp = (p - 1) // 3
    for g in range(2, 100):
        w = pow(g, exp, p)
        if w != 1:
            w2 = (w * w) % p
            assert (w * w + w + 1) % p == 0
            return w, w2
    raise RuntimeError("No cube root of unity found")


def main():
    t0 = time.perf_counter()
    violations = 0

    p = bn_p(U)
    r = bn_r(U)
    lam = bn_lam(U)
    v1a, v1b = 6 * U * U + 2 * U, 6 * U * U + 4 * U + 1
    v2a, v2b = 6 * U * U + 4 * U + 1, 2 * U + 1

    # 1. Exact algebraic identities of ECDLP.R417J0.H3
    id_eig = (lam * lam + lam + 1 == 3 * (12 * U * U + 1) * r)
    id_v1 = (v1a + v1b * lam == (6 * U + 1) * r)
    id_v2 = (v2a + v2b * lam == 2 * r)
    id_det = (v2a * v1b - v2b * v1a == r)
    id_n1 = (eisen_norm(v1a, v1b) == r)
    id_n2 = (eisen_norm(v2a, v2b) == r)
    id_n12 = (eisen_norm(v1a - v2a, v1b - v2b) == r)
    identities_ok = all((id_eig, id_v1, id_v2, id_det, id_n1, id_n2, id_n12))
    if not identities_ok:
        violations += 1

    # 2. Generator order & unique cube root beta matching phi(G) == [lam]G
    g_ok = (
        ec_on_curve(G, B_CURVE, p)
        and ec_mul_unreduced(r, G, p) is None
        and ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p)
    )
    lamG = ec_mul_unreduced(lam, G, p)
    w1, w2 = find_cube_roots_mod_p(p)
    phi1 = ((w1 * G[0]) % p, G[1])
    phi2 = ((w2 * G[0]) % p, G[1])
    if phi1 == lamG:
        beta = w1
    elif phi2 == lamG:
        beta = w2
    else:
        violations += 1
        raise AssertionError("Neither cube root matches [lam(u)]G")
    phiG = ((beta * G[0]) % p, G[1])
    phi_matches_lam = (
        ec_on_curve(phiG, B_CURVE, p)
        and (beta * beta + beta + 1) % p == 0
        and phiG == lamG
    )
    if not (g_ok and phi_matches_lam):
        violations += 1

    # 3. Babai-rounded 2D GLV scalar decomposition on 25 deterministic 254-bit scalars
    # Since v1a*v2b - v1b*v2a = -r, solving b1*v1 + b2*v2 = (k, 0) gives:
    #   b1 = round(-k * v2b / r),  b2 = round(k * v1b / r)
    rng = random.Random(SEED)
    scalars = []
    seen = set()
    while len(scalars) < N_SCALARS:
        k = rng.randrange(1 << 253, r)
        if k not in seen:
            seen.add(k)
            scalars.append(k)

    congruence_ok = 0
    bound_ok = 0
    point_match_ok = 0
    max_abs_k = 0
    limit = 1 << 128

    for k in scalars:
        b1 = round_div(-k * v2b, r)
        b2 = round_div(k * v1b, r)
        k1 = k - b1 * v1a - b2 * v2a
        k2 = -b1 * v1b - b2 * v2b

        if (k1 + k2 * lam - k) % r == 0:
            congruence_ok += 1
        else:
            violations += 1

        mk = max(abs(k1), abs(k2))
        if mk > max_abs_k:
            max_abs_k = mk
        if mk < limit:
            bound_ok += 1
        else:
            violations += 1

        lhs = ec_mul_unreduced(k, G, p)
        rhs = ec_add(ec_mul_unreduced(k1, G, p), ec_mul_unreduced(k2, phiG, p), p)
        if lhs == rhs and lhs is not None:
            point_match_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and identities_ok
        and g_ok
        and phi_matches_lam
        and congruence_ok == N_SCALARS
        and bound_ok == N_SCALARS
        and point_match_ok == N_SCALARS
    )
    assert all_ok

    out = {
        "task_id": "T-9183",
        "seed": SEED,
        "bn254_u": str(U),
        "bn254_p": str(p),
        "bn254_r": str(r),
        "bn254_lam": str(lam),
        "bn254_beta": str(beta),
        "v1a": str(v1a),
        "v1b": str(v1b),
        "v2a": str(v2a),
        "v2b": str(v2b),
        "identities_ok": identities_ok,
        "g_order_r_unreduced_ok": g_ok,
        "phi_eq_lam_g_ok": phi_matches_lam,
        "scalars_checked": N_SCALARS,
        "congruence_ok": congruence_ok,
        "bound_lt_2p128_ok": bound_ok,
        "point_reconstruction_ok": point_match_ok,
        "max_abs_ki_bits": max_abs_k.bit_length(),
        "max_abs_ki": str(max_abs_k),
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9183.py] BN254 GLV: phi(G)==[lam]G, {point_match_ok}/{N_SCALARS} exact "
        f"[k]G=[k1]G+[k2]phi(G), max|k_i| bitlen={max_abs_k.bit_length()} (<128), "
        f"violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
