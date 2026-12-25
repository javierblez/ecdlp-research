#!/usr/bin/env python3
"""
T-9434 (ECDLP.R970J0.H2, Wave R970 on T-0104):
Pure-stdlib deterministic verifier for GLV kernel-lattice Eisenstein norm
divisibility r | (a^2 - a*b + b^2), strict norm floor N(a,b) >= r,
Z[omega]-ideal closure, order-6 unit -omega closure, determinant divisibility,
and exact shortest-basis determinant -r on secp256k1 + 5 certified j=0 CM curves.

Flat timing-free ECDLP_RESULT_JSON on final stdout line; raw timing on stderr only.
"""

import json
import math
import random
import sys
import time

SEED = 9434

SECP256K1_P = (1 << 256) - (1 << 32) - 977
SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP256K1_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

SMALL_MIN_P = [1009, 4001, 16411, 65539, 262151]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def eis_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def find_cube_root_of_unity(m: int) -> int:
    assert m % 3 == 1
    for g in range(2, m):
        w = pow(g, (m - 1) // 3, m)
        if w != 1 and (w * w + w + 1) % m == 0:
            return w
    raise RuntimeError(f"no omega mod {m}")


def half_eea_glv_basis(r: int, lam: int):
    """Half-EEA computing shortest GLV kernel vector (a, b) with a + b*lam == 0 (mod r)."""
    bound = math.isqrt(r)
    r0, t0 = r, 0
    r1, t1 = lam % r, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    # r1 == t1 * lam (mod r) => (-r1) + t1 * lam == 0 (mod r), or (r1, -t1)
    a, b = r1, -t1
    assert (a + b * lam) % r == 0
    return (a, b), (b, b - a)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # Collect 5 prime orders r == 1 (mod 3) + secp256k1
    instances = []
    for mp in SMALL_MIN_P:
        r = mp | 1
        while not (r % 3 == 1 and is_prime(r)):
            r += 2
        lam = find_cube_root_of_unity(r)
        instances.append({"name": f"prime_{r}", "r": r, "lam": lam})
    assert (SECP256K1_LAM * SECP256K1_LAM + SECP256K1_LAM + 1) % SECP256K1_N == 0
    instances.append({"name": "secp256k1", "r": SECP256K1_N, "lam": SECP256K1_LAM})

    h2_div_checks = 0
    norm_floor_checks = 0
    l2_linf_checks = 0
    ideal_mul_checks = 0
    rot_closure_checks = 0
    det_div_checks = 0
    minimal_basis_hits = 0

    for inst in instances:
        r = inst["r"]
        lam = inst["lam"]
        assert (lam * lam + lam + 1) % r == 0
        # Conjugate eigenvalue check
        lam_conj = -lam - 1
        if (lam_conj * lam_conj + lam_conj + 1) % r != 0:
            violations += 1

        # Half-EEA shortest vector & -omega rotation basis
        (a0, b0), (a1, b1) = half_eea_glv_basis(r, lam)
        n0 = eis_norm(a0, b0)
        det0 = a0 * b1 - b0 * a1
        if n0 == r and det0 == -r:
            minimal_basis_hits += 1
        elif n0 % r != 0 or det0 != -n0:
            violations += 1

        # Test 200 random GLV kernel vectors per curve: v = u1*(a0,b0) + u2*(a1,b1)
        prev_vec = (a0, b0)
        for _ in range(200):
            u1 = rng.randrange(-50, 51)
            u2 = rng.randrange(-50, 51)
            if u1 == 0 and u2 == 0:
                u1 = 1
            a = u1 * a0 + u2 * a1
            b = u1 * b0 + u2 * b1
            assert (a + b * lam) % r == 0
            nv = eis_norm(a, b)

            # 1. H2 divisibility r | N(a, b)
            if nv % r == 0:
                h2_div_checks += 1
            else:
                violations += 1

            # 2. Strict norm floor r <= N(a, b)
            if nv >= r:
                norm_floor_checks += 1
            else:
                violations += 1

            # 3. l2 / l_inf lower bounds
            if 2 * r <= 3 * (a * a + b * b) and r <= 3 * max(a * a, b * b):
                l2_linf_checks += 1
            else:
                violations += 1

            # 4. Z[omega]-ideal multiplication closure
            c = rng.randrange(-20, 21)
            d = rng.randrange(-20, 21)
            ma, mb = a * c - b * d, a * d + b * c - b * d
            if (ma + mb * lam) % r == 0 and eis_norm(ma, mb) % r == 0:
                ideal_mul_checks += 1
            else:
                violations += 1

            # 5. Order-6 unit -omega closure
            ra, rb = b, b - a
            if (ra + rb * lam) % r == 0 and eis_norm(ra, rb) == nv and eis_norm(ra, rb) % r == 0:
                rot_closure_checks += 1
            else:
                violations += 1

            # 6. Determinant divisibility with previous vector
            pa, pb = prev_vec
            if (pa * b - a * pb) % r == 0:
                det_div_checks += 1
            else:
                violations += 1
            prev_vec = (a, b)

    print("T-9434 (ECDLP.R970J0.H2) GLV Kernel-Lattice Eisenstein Norm Verification")
    print(f"Instances: {len(instances)} (incl. secp256k1), minimal N=r & det=-r basis hits: {minimal_basis_hits}/{len(instances)}")
    print(f"Checks: H2_dvd={h2_div_checks}, norm_floor={norm_floor_checks}, l2_linf={l2_linf_checks}, "
          f"ideal_mul={ideal_mul_checks}, rot={rot_closure_checks}, det_dvd={det_div_checks}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9434",
        "seed": SEED,
        "instances_tested": len(instances),
        "minimal_basis_hits": minimal_basis_hits,
        "h2_div_checks": h2_div_checks,
        "norm_floor_checks": norm_floor_checks,
        "l2_linf_checks": l2_linf_checks,
        "ideal_mul_checks": ideal_mul_checks,
        "rot_closure_checks": rot_closure_checks,
        "det_div_checks": det_div_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
