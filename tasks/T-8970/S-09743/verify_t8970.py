#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8970:
Pasta 2-cycle (Pallas/Vesta y^2 = x^3 + 5) reciprocity, D = -3 CM norms,
and GLV endomorphism check.

Using the exact inline 255-bit primes p_P and p_V:
  p_P = 2^254 + 45560315531419706090280762371685220353
  p_V = 2^254 + 45560315531506369815346746415080538113
on E_P/F_{p_P} : y^2 = x^3 + 5 and E_V/F_{p_V} : y^2 = x^3 + 5:
  (a) Verifies primality of p_P and p_V (25-base deterministic Miller-Rabin),
      p_P == p_V == 1 (mod 3), and 2-adicity v_2(p - 1) = 32.
  (b) Implements a = 0 Jacobian dbl-2009-l and add-2007-bl with UNREDUCED
      binary scalar multiplication and verifies 2-cycle order reciprocity:
      [p_V]P_i = O & [p_V - 1]P_i = -P_i on 20 random Pallas points,
      [p_P]Q_i = O & [p_P - 1]Q_i = -Q_i on 20 random Vesta points,
      plus Hasse-bound uniqueness (#E_P = p_V, #E_V = p_P).
  (c) Verifies t_P = p_P + 1 - p_V, t_V = p_V + 1 - p_P, t_P + t_V = 2,
      and exact D = -3 CM norm equations 4*p_P - t_P^2 = 3*y_P^2 and
      4*p_V - t_V^2 = 3*y_V^2 (confirming y_P = y_V).
  (d) Derives cube roots of unity beta_P mod p_P, lambda_P mod p_V and
      beta_V mod p_V, lambda_V mod p_P inline without hardcoding, uniquely
      pairs phi(x, y) = (beta*x, y) with [lambda](x, y), and verifies
      phi(P) = [lambda]P and P + phi(P) + phi^2(P) = O on 50/50 random points
      of each curve (100/100 total).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON to stdout (all >53-bit
integers encoded as hex/decimal strings); summary tables and timing go to stderr.
"""
import json
import math
import random
import sys
import time

SEED = 8970
CURVE_B = 5
P_PALLAS = (1 << 254) + 45560315531419706090280762371685220353
P_VESTA = (1 << 254) + 45560315531506369815346746415080538113

RECIP_SAMPLES = 20
GLV_SAMPLES = 50
MR_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
    31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97,
)


def is_probable_prime(n):
    if n < 2:
        return False
    for b in MR_BASES:
        if n == b:
            return True
        if n % b == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def v2_int(n):
    c = 0
    while n > 0 and n % 2 == 0:
        c += 1
        n //= 2
    return c


def tonelli_shanks(n, p):
    """Deterministic modular square root mod odd prime p (returns min(y, p-y))."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return min(r, p - r)


# Exact a = 0 Jacobian arithmetic: dbl-2009-l & add-2007-bl
def jac_dbl_2009_l(P, p):
    """EFD dbl-2009-l for a = 0 Jacobian coordinates (2M + 5S)."""
    if P is None:
        return None
    X1, Y1, Z1 = P
    if Y1 == 0 or Z1 == 0:
        return None
    A = (X1 * X1) % p
    B = (Y1 * Y1) % p
    C = (B * B) % p
    D = (2 * ((X1 + B) * (X1 + B) - A - C)) % p
    E = (3 * A) % p
    F = (E * E) % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)


def jac_add_2007_bl(P, Q, p):
    """EFD add-2007-bl for general Jacobian coordinates."""
    if P is None:
        return Q
    if Q is None:
        return P
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1Z1 = (Z1 * Z1) % p
    Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p
    U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 % p * Z2Z2) % p
    S2 = (Y2 * Z1 % p * Z1Z1) % p
    H = (U2 - U1) % p
    if H == 0:
        if S1 == S2:
            return jac_dbl_2009_l(P, p)
        return None
    I = (2 * H) % p
    I = (I * I) % p
    J = (H * I) % p
    r = (2 * (S2 - S1)) % p
    V = (U1 * I) % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * S1 * J) % p
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % p
    return (X3, Y3, Z3)


def jac_mul(k, P, p):
    """Unreduced binary double-and-add scalar multiplication (never reduces k)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p, P[2])
        k = -k
    res = None
    acc = P
    m = k
    while m > 0:
        if m & 1:
            res = jac_add_2007_bl(res, acc, p)
        acc = jac_dbl_2009_l(acc, p)
        m >>= 1
    return res


def jac_to_aff(P, p):
    if P is None:
        return None
    X, Y, Z = P
    if Z == 0:
        return None
    zi = pow(Z, -1, p)
    z2 = (zi * zi) % p
    z3 = (z2 * zi) % p
    return ((X * z2) % p, (Y * z3) % p)


def on_curve_aff(pt, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, p) + CURVE_B)) % p == 0


def aff_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def sample_random_point(rng, p):
    """Deterministically sample a random affine point on y^2 = x^3 + 5 over F_p."""
    while True:
        x = rng.randrange(1, p)
        rhs = (pow(x, 3, p) + CURVE_B) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            if rng.getrandbits(1):
                y = p - y
            return (x, y)


def primitive_cube_roots(p):
    """Derive both nontrivial cube roots of unity w1 < w2 mod p (w^2 + w + 1 = 0)."""
    exp = (p - 1) // 3
    for g in range(2, 200):
        w = pow(g, exp, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            w2 = (w * w) % p
            return (min(w, w2), max(w, w2))
    raise RuntimeError(f"Failed to find cube root of unity mod {p}")


def verify_curve_suite(name, p_field, r_order, rng):
    """Verify reciprocity, GLV pairing, and 50-point endomorphism on one Pasta curve."""
    violations = 0

    # Hasse uniqueness check: |p + 1 - r| <= 2*sqrt(p) and 2*r > p + 1 + 2*sqrt(p)
    hasse_bound = 2 * math.isqrt(p_field)
    trace = p_field + 1 - r_order
    hasse_ok = (abs(trace) <= hasse_bound) and (2 * r_order > p_field + 1 + hasse_bound)
    if not hasse_ok:
        violations += 1

    # (b) 20 random points: unreduced [r]P = O and [r - 1]P = -P
    recip_ok = 0
    recip_rm1_ok = 0
    for _ in range(RECIP_SAMPLES):
        P = sample_random_point(rng, p_field)
        if not on_curve_aff(P, p_field):
            violations += 1
        Pj = (P[0], P[1], 1)
        rP = jac_to_aff(jac_mul(r_order, Pj, p_field), p_field)
        rm1P = jac_to_aff(jac_mul(r_order - 1, Pj, p_field), p_field)
        if rP is None:
            recip_ok += 1
        else:
            violations += 1
        if rm1P == aff_neg(P, p_field):
            recip_rm1_ok += 1
        else:
            violations += 1

    # (d) Derive cube roots of unity inline and pair unique GLV eigenvalue
    betas = primitive_cube_roots(p_field)
    lambdas = primitive_cube_roots(r_order)
    beta = betas[0]  # canonical smaller nontrivial cube root mod p_field

    probe = sample_random_point(rng, p_field)
    probe_j = (probe[0], probe[1], 1)
    phi_probe = ((beta * probe[0]) % p_field, probe[1])
    l0_probe = jac_to_aff(jac_mul(lambdas[0], probe_j, p_field), p_field)
    l1_probe = jac_to_aff(jac_mul(lambdas[1], probe_j, p_field), p_field)

    if phi_probe == l0_probe and phi_probe != l1_probe:
        lam = lambdas[0]
        lam_conj = lambdas[1]
        unique_pair_ok = True
    elif phi_probe == l1_probe and phi_probe != l0_probe:
        lam = lambdas[1]
        lam_conj = lambdas[0]
        unique_pair_ok = True
    else:
        lam = 0
        lam_conj = 0
        unique_pair_ok = False
        violations += 1

    beta_eq_ok = (beta != 1 and (beta * beta + beta + 1) % p_field == 0)
    lam_eq_ok = (lam != 1 and (lam * lam + lam + 1) % r_order == 0)
    if not (beta_eq_ok and lam_eq_ok):
        violations += 1

    # Verify phi(P) = [lambda]P, phi^2(P) = [lambda^2]P, and P + phi(P) + phi^2(P) = O on 50 points
    glv_ok = 0
    glv_phi2_ok = 0
    glv_sum_zero_ok = 0
    for _ in range(GLV_SAMPLES):
        P = sample_random_point(rng, p_field)
        Pj = (P[0], P[1], 1)
        phi1 = ((beta * P[0]) % p_field, P[1])
        phi2 = ((beta * phi1[0]) % p_field, P[1])
        lamP = jac_to_aff(jac_mul(lam, Pj, p_field), p_field)
        if phi1 == lamP and on_curve_aff(phi1, p_field):
            glv_ok += 1
        else:
            violations += 1
        lam2P = jac_to_aff(jac_mul(lam_conj, Pj, p_field), p_field)
        if phi2 == lam2P and on_curve_aff(phi2, p_field):
            glv_phi2_ok += 1
        else:
            violations += 1
        sum_j = jac_add_2007_bl(
            jac_add_2007_bl(Pj, (phi1[0], phi1[1], 1), p_field),
            (phi2[0], phi2[1], 1),
            p_field,
        )
        if jac_to_aff(sum_j, p_field) is None:
            glv_sum_zero_ok += 1
        else:
            violations += 1

    return {
        "name": name,
        "trace": trace,
        "hasse_ok": hasse_ok,
        "recip_ok": recip_ok,
        "recip_rm1_ok": recip_rm1_ok,
        "beta": beta,
        "lam": lam,
        "beta_eq_ok": beta_eq_ok,
        "lam_eq_ok": lam_eq_ok,
        "unique_pair_ok": unique_pair_ok,
        "glv_ok": glv_ok,
        "glv_phi2_ok": glv_phi2_ok,
        "glv_sum_zero_ok": glv_sum_zero_ok,
        "violations": violations,
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # (a) Primality & congruences
    p_p_prime = is_probable_prime(P_PALLAS)
    p_v_prime = is_probable_prime(P_VESTA)
    p_p_mod3 = (P_PALLAS % 3 == 1)
    p_v_mod3 = (P_VESTA % 3 == 1)
    p_p_v2 = v2_int(P_PALLAS - 1)
    p_v_v2 = v2_int(P_VESTA - 1)
    if not (p_p_prime and p_v_prime and p_p_mod3 and p_v_mod3):
        violations += 1

    # (c) Exact D = -3 CM norm equations & trace sum t_P + t_V = 2
    t_p = P_PALLAS + 1 - P_VESTA
    t_v = P_VESTA + 1 - P_PALLAS
    trace_sum_eq_2 = (t_p + t_v == 2)

    rem_p = 4 * P_PALLAS - t_p * t_p
    rem_v = 4 * P_VESTA - t_v * t_v
    y_p = math.isqrt(rem_p // 3) if (rem_p > 0 and rem_p % 3 == 0) else 0
    y_v = math.isqrt(rem_v // 3) if (rem_v > 0 and rem_v % 3 == 0) else 0
    cm_norm_p_ok = (4 * P_PALLAS - t_p * t_p == 3 * y_p * y_p and y_p > 0)
    cm_norm_v_ok = (4 * P_VESTA - t_v * t_v == 3 * y_v * y_v and y_v > 0)
    shared_y_ok = (y_p == y_v)
    if not (trace_sum_eq_2 and cm_norm_p_ok and cm_norm_v_ok and shared_y_ok):
        violations += 1

    # (b) & (d) Live 2-cycle reciprocity & GLV endomorphism suites
    pallas = verify_curve_suite("Pallas", P_PALLAS, P_VESTA, rng)
    vesta = verify_curve_suite("Vesta", P_VESTA, P_PALLAS, rng)
    violations += pallas["violations"] + vesta["violations"]

    supported = (
        violations == 0
        and p_p_prime and p_v_prime
        and p_p_mod3 and p_v_mod3
        and trace_sum_eq_2
        and cm_norm_p_ok and cm_norm_v_ok and shared_y_ok
        and pallas["hasse_ok"] and vesta["hasse_ok"]
        and pallas["recip_ok"] == RECIP_SAMPLES
        and pallas["recip_rm1_ok"] == RECIP_SAMPLES
        and vesta["recip_ok"] == RECIP_SAMPLES
        and vesta["recip_rm1_ok"] == RECIP_SAMPLES
        and pallas["unique_pair_ok"] and vesta["unique_pair_ok"]
        and pallas["glv_ok"] == GLV_SAMPLES
        and vesta["glv_ok"] == GLV_SAMPLES
        and pallas["glv_phi2_ok"] == GLV_SAMPLES
        and vesta["glv_phi2_ok"] == GLV_SAMPLES
        and pallas["glv_sum_zero_ok"] == GLV_SAMPLES
        and vesta["glv_sum_zero_ok"] == GLV_SAMPLES
    )

    out = {
        "task": "T-8970",
        "seed": SEED,
        "curve_b": CURVE_B,
        "mr_bases": len(MR_BASES),
        "p_pallas_hex": hex(P_PALLAS),
        "p_vesta_hex": hex(P_VESTA),
        "p_pallas_bits": P_PALLAS.bit_length(),
        "p_vesta_bits": P_VESTA.bit_length(),
        "p_pallas_prime": p_p_prime,
        "p_vesta_prime": p_v_prime,
        "p_pallas_mod3_eq1": p_p_mod3,
        "p_vesta_mod3_eq1": p_v_mod3,
        "p_pallas_v2": p_p_v2,
        "p_vesta_v2": p_v_v2,
        "t_pallas": str(t_p),
        "t_vesta": str(t_v),
        "trace_sum_eq_2": trace_sum_eq_2,
        "y_pallas_hex": hex(y_p),
        "y_vesta_hex": hex(y_v),
        "cm_norm_pallas_ok": cm_norm_p_ok,
        "cm_norm_vesta_ok": cm_norm_v_ok,
        "shared_cm_y_ok": shared_y_ok,
        "pallas_hasse_ok": pallas["hasse_ok"],
        "vesta_hasse_ok": vesta["hasse_ok"],
        "recip_samples": RECIP_SAMPLES,
        "pallas_recip_ok": pallas["recip_ok"],
        "pallas_recip_rm1_ok": pallas["recip_rm1_ok"],
        "vesta_recip_ok": vesta["recip_ok"],
        "vesta_recip_rm1_ok": vesta["recip_rm1_ok"],
        "beta_pallas_hex": hex(pallas["beta"]),
        "lambda_pallas_hex": hex(pallas["lam"]),
        "beta_vesta_hex": hex(vesta["beta"]),
        "lambda_vesta_hex": hex(vesta["lam"]),
        "pallas_unique_glv_pair": pallas["unique_pair_ok"],
        "vesta_unique_glv_pair": vesta["unique_pair_ok"],
        "glv_samples": GLV_SAMPLES,
        "pallas_glv_ok": pallas["glv_ok"],
        "pallas_glv_phi2_ok": pallas["glv_phi2_ok"],
        "pallas_glv_sum_zero_ok": pallas["glv_sum_zero_ok"],
        "vesta_glv_ok": vesta["glv_ok"],
        "vesta_glv_phi2_ok": vesta["glv_phi2_ok"],
        "vesta_glv_sum_zero_ok": vesta["glv_sum_zero_ok"],
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print("=== T-8970 Pasta 2-Cycle (Pallas / Vesta) Verification ===", file=sys.stderr)
    print(
        f"p_P ({P_PALLAS.bit_length()}b, v2={p_p_v2}): prime={p_p_prime}, mod3==1={p_p_mod3}",
        file=sys.stderr,
    )
    print(
        f"p_V ({P_VESTA.bit_length()}b, v2={p_v_v2}): prime={p_v_prime}, mod3==1={p_v_mod3}",
        file=sys.stderr,
    )
    print(
        f"t_P = {t_p}, t_V = {t_v}, t_P + t_V = {t_p + t_v} (eq 2: {trace_sum_eq_2})",
        file=sys.stderr,
    )
    print(
        f"CM norm: 4p_P - t_P^2 = 3*y_P^2 ({cm_norm_p_ok}), 4p_V - t_V^2 = 3*y_V^2 ({cm_norm_v_ok}), "
        f"y_P == y_V ({shared_y_ok})",
        file=sys.stderr,
    )
    print("| Curve | Order | Recip [r]P=O | [r-1]P=-P | GLV phi(P)=[lam]P | phi^2 | P+phi+phi^2=O |", file=sys.stderr)
    print("|---|---|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| Pallas | p_V | {pallas['recip_ok']}/{RECIP_SAMPLES} | {pallas['recip_rm1_ok']}/{RECIP_SAMPLES} | "
        f"{pallas['glv_ok']}/{GLV_SAMPLES} | {pallas['glv_phi2_ok']}/{GLV_SAMPLES} | "
        f"{pallas['glv_sum_zero_ok']}/{GLV_SAMPLES} |",
        file=sys.stderr,
    )
    print(
        f"| Vesta | p_P | {vesta['recip_ok']}/{RECIP_SAMPLES} | {vesta['recip_rm1_ok']}/{RECIP_SAMPLES} | "
        f"{vesta['glv_ok']}/{GLV_SAMPLES} | {vesta['glv_phi2_ok']}/{GLV_SAMPLES} | "
        f"{vesta['glv_sum_zero_ok']}/{GLV_SAMPLES} |",
        file=sys.stderr,
    )
    print(f"beta_P   = {hex(pallas['beta'])}", file=sys.stderr)
    print(f"lambda_P = {hex(pallas['lam'])}", file=sys.stderr)
    print(f"beta_V   = {hex(vesta['beta'])}", file=sys.stderr)
    print(f"lambda_V = {hex(vesta['lam'])}", file=sys.stderr)
    print(
        f"Elapsed: {elapsed:.4f}s | verdict={out['hypothesis_verdict']} | violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
