#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8390:
Gauss-Lagrange 2D reduction on j=0 GLV lattices vs. random control lattices.

For 50 deterministic 64-bit primes r ≡ 1 (mod 3):
  - computes a root lambda of lambda^2 + lambda + 1 ≡ 0 (mod r);
  - runs exact integer Gauss-Lagrange reduction on the GLV kernel lattice
    basis {(r,0), (-lambda,1)};
  - runs the same reduction on 50 control lattices {(r,0),(-lambda,1)} with
    uniformly random lambda in [2,r-2];
  - checks the proposed hexagonal-basis condition
      ||v1||^2 = ||v2||^2  and  2|v1·v2| = ||v1||^2
    (and norm^2 <= (4/3)r), and reports exact counts, max norms/r, and
    average reduction steps.

Important mathematical observation recorded by the verifier: for nonzero
integer vectors v1,v2 in Z^2, if ||v1||^2=||v2||^2=N and 2|v1·v2|=N then
the determinant D satisfies 4 D^2 = 3 N^2, whose only integer solutions have
N=0 by infinite descent (3 divides D then N then D).  Thus no nonzero integer
basis of any rank-2 lattice can satisfy the strict hexagonal identity in the
standard Euclidean norm; both counts are necessarily 0.  The verifier still
runs the requested experiments and reports the falsification explicitly.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only; no
general o(sqrt(r)) ECDLP or cryptographic security claim.
"""
import json
import random

NUM_INSTANCES = 50
START = (1 << 63) + 1
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def generate_primes(count):
    out = []
    n = START
    if n % 2 == 0:
        n += 1
    while len(out) < count:
        if n % 3 == 1 and is_probable_prime(n):
            out.append(n)
        n += 2
    return out


def cube_root_of_unity(r):
    exp = (r - 1) // 3
    a = 2
    while True:
        lam = pow(a, exp, r)
        if lam != 1 and (lam * lam + lam + 1) % r == 0:
            return lam
        a += 1


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def norm2(u):
    return dot(u, u)


def nearest_int_ratio(num, den):
    if num >= 0:
        return (num + den // 2) // den
    return -((-num + den // 2) // den)


def gauss_lagrange(u, v):
    steps = 0
    while True:
        nu = norm2(u)
        nv = norm2(v)
        if nv < nu:
            u, v = v, u
            nu, nv = nv, nu
        q = nearest_int_ratio(dot(u, v), nu)
        if q == 0:
            break
        v = (v[0] - q * u[0], v[1] - q * u[1])
        steps += 1
    return u, v, steps


def is_hex(u, v):
    nu = norm2(u)
    nv = norm2(v)
    return nu == nv and 2 * abs(dot(u, v)) == nu


def determinant(u, v):
    return u[0] * v[1] - u[1] * v[0]


def main():
    violations = 0
    primes = generate_primes(NUM_INSTANCES)
    distinct_ok = len(set(primes)) == NUM_INSTANCES
    for r in primes:
        if r.bit_length() != 64 or r % 3 != 1 or not is_probable_prime(r):
            violations += 1
    if not distinct_ok:
        violations += 1

    cm_hex = 0
    cm_roots_ok = 0
    cm_reduced_ok = 0
    cm_det_ok = 0
    cm_max_short_ratio = 0.0
    cm_max_long_ratio = 0.0
    cm_steps = []
    for r in primes:
        lam = cube_root_of_unity(r)
        if 2 <= lam <= r - 2 and (lam * lam + lam + 1) % r == 0:
            cm_roots_ok += 1
        else:
            violations += 1
        u, v, steps = gauss_lagrange((r, 0), (-lam, 1))
        cm_steps.append(steps)
        nu, nv = norm2(u), norm2(v)
        if nu <= nv and 2 * abs(dot(u, v)) <= nu:
            cm_reduced_ok += 1
        else:
            violations += 1
        if abs(determinant(u, v)) == r:
            cm_det_ok += 1
        else:
            violations += 1
        if is_hex(u, v):
            cm_hex += 1
        cm_max_short_ratio = max(cm_max_short_ratio, nu / r)
        cm_max_long_ratio = max(cm_max_long_ratio, nv / r)

    rng = random.Random(83902026)
    ctrl_hex = 0
    ctrl_reduced_ok = 0
    ctrl_det_ok = 0
    ctrl_max_short_ratio = 0.0
    ctrl_max_long_ratio = 0.0
    ctrl_steps = []
    ctrl_roots_hit = 0
    for r in primes:
        lam = rng.randrange(2, r - 1)
        if (lam * lam + lam + 1) % r == 0:
            ctrl_roots_hit += 1
        u, v, steps = gauss_lagrange((r, 0), (-lam, 1))
        ctrl_steps.append(steps)
        nu, nv = norm2(u), norm2(v)
        if nu <= nv and 2 * abs(dot(u, v)) <= nu:
            ctrl_reduced_ok += 1
        else:
            violations += 1
        if abs(determinant(u, v)) == r:
            ctrl_det_ok += 1
        else:
            violations += 1
        if is_hex(u, v):
            ctrl_hex += 1
        ctrl_max_short_ratio = max(ctrl_max_short_ratio, nu / r)
        ctrl_max_long_ratio = max(ctrl_max_long_ratio, nv / r)

    cm_avg_steps = sum(cm_steps) / NUM_INSTANCES
    ctrl_avg_steps = sum(ctrl_steps) / NUM_INSTANCES
    max_norm_bound_ok = (cm_max_short_ratio <= 4.0 / 3.0
                         and ctrl_max_short_ratio <= 4.0 / 3.0)
    hypothesis_supported = (
        cm_hex == NUM_INSTANCES and ctrl_hex == 0 and max_norm_bound_ok
    )

    out = {
        "task_id": "T-8390",
        "instances": NUM_INSTANCES,
        "prime_bits": 64,
        "primes_distinct_64bit_mod3_ok": distinct_ok and cm_roots_ok == NUM_INSTANCES,
        "cm_root_lambda_checks_ok": cm_roots_ok,
        "cm_hexagonal_bases": cm_hex,
        "cm_hexagonal_rate": round(cm_hex / NUM_INSTANCES, 4),
        "control_hexagonal_bases": ctrl_hex,
        "control_hexagonal_rate": round(ctrl_hex / NUM_INSTANCES, 4),
        "cm_reduced_basis_ok": cm_reduced_ok,
        "control_reduced_basis_ok": ctrl_reduced_ok,
        "cm_determinant_preserved_ok": cm_det_ok,
        "control_determinant_preserved_ok": ctrl_det_ok,
        "cm_max_short_norm2_over_r": round(cm_max_short_ratio, 6),
        "cm_max_long_norm2_over_r": round(cm_max_long_ratio, 6),
        "control_max_short_norm2_over_r": round(ctrl_max_short_ratio, 6),
        "control_max_long_norm2_over_r": round(ctrl_max_long_ratio, 6),
        "cm_avg_reduction_steps": round(cm_avg_steps, 4),
        "control_avg_reduction_steps": round(ctrl_avg_steps, 4),
        "norm2_le_4_3_r_ok": max_norm_bound_ok,
        "strict_hexagonal_identity_integer_impossible": True,
        "predicted_50_of_50_vs_0_of_50_supported": hypothesis_supported,
        "hypothesis_falsified": not hypothesis_supported,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and len(primes) == NUM_INSTANCES
            and cm_reduced_ok == NUM_INSTANCES
            and ctrl_reduced_ok == NUM_INSTANCES
            and cm_det_ok == NUM_INSTANCES
            and ctrl_det_ok == NUM_INSTANCES
            and max_norm_bound_ok
        ),
    }
    print("T-8390 Gauss-Lagrange GLV lattice vs control hexagonal-basis verifier: 50+50 instances.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
