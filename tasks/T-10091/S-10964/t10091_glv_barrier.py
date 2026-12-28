#!/usr/bin/env python3
"""T-10091: concrete verification harness for the GLV Eisenstein lattice barrier.

Checks, for many primes r == 1 (mod 3):
  * L_GLV = <(r,0), (-lambda,1)> has determinant r;
  * Gauss reduction yields a shortest vector b1 with Eisenstein norm exactly r;
  * the Euclidean first-minimum bounds sqrt(2r/3) <= ||b1|| <= sqrt(2r);
  * brute-force enumeration confirms no nonzero lattice vector has Eisenstein
    norm below r;
  * the 2D decomposition box pigeonhole bound (2B+1)^2 >= r: when the box area
    is < r, some residue modulo r is not representable;
  * the BSGS table cover of ZMod r by two tables of size <= floor(sqrt r)+1.

Pure Python standard library; deterministic; prints a final scalar-key JSON line
ECDLP_RESULT_JSON: {...}.
"""
import json
import math


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            continue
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


def root_of_unity(r):
    for lam in range(2, r):
        if (lam * lam + lam + 1) % r == 0:
            return lam
    raise RuntimeError(f"no cubic root mod {r}")


def nearest_div(a, b):
    if b < 0:
        a, b = -a, -b
    q, rem = divmod(a, b)
    # round to nearest; ties deterministic upward
    if 2 * rem >= b:
        q += 1
    return q


def gauss_reduce(v1, v2):
    while True:
        n1 = v1[0] * v1[0] + v1[1] * v1[1]
        n2 = v2[0] * v2[0] + v2[1] * v2[1]
        if n2 < n1:
            v1, v2 = v2, v1
            n1, n2 = n2, n1
        dot = v1[0] * v2[0] + v1[1] * v2[1]
        if 2 * abs(dot) <= n1:
            return v1, v2
        q = nearest_div(dot, n1)
        if q == 0:
            return v1, v2
        v2 = (v2[0] - q * v1[0], v2[1] - q * v1[1])


def eis_norm(v):
    u, w = v
    return u * u - u * w + w * w


def main():
    # 40 primes p == 1 mod 3, up to about 700.
    primes = []
    n = 7
    while len(primes) < 40:
        if n % 3 == 1 and is_prime(n):
            primes.append(n)
        n += 1

    num_checked = 0
    all_det_ok = True
    all_norm_min_ok = True
    all_euclid_bounds_ok = True
    all_reduced_ok = True
    all_box_pigeonhole_ok = True
    all_bsgs_ok = True
    min_lam_ratio = float("inf")
    max_lam_ratio = 0.0

    for r in primes:
        lam = root_of_unity(r)
        basis1 = (r, 0)
        basis2 = (-lam % r, 1)
        det = basis1[0] * basis2[1] - basis1[1] * basis2[0]
        if abs(det) != r:
            all_det_ok = False
        b1, b2 = gauss_reduce(basis1, basis2)
        det_r = b1[0] * b2[1] - b1[1] * b2[0]
        e1 = b1[0] * b1[0] + b1[1] * b1[1]
        e2 = b2[0] * b2[0] + b2[1] * b2[1]
        dot12 = b1[0] * b2[0] + b1[1] * b2[1]
        if abs(det_r) != r or e1 > e2 or 2 * abs(dot12) > e1:
            all_reduced_ok = False
        if (b1[0] + b1[1] * lam) % r != 0:
            all_norm_min_ok = False
        if eis_norm(b1) != r:
            all_norm_min_ok = False
        if not (2 * r <= 3 * e1 and e1 <= 2 * r):
            all_euclid_bounds_ok = False
        ratio = math.sqrt(e1 / r)
        min_lam_ratio = min(min_lam_ratio, ratio)
        max_lam_ratio = max(max_lam_ratio, ratio)

        # Brute-force verify that no shorter nonzero lattice vector has
        # Eisenstein norm < r (search generous bound).
        lim = math.isqrt(2 * r) + 2
        min_seen = None
        for u in range(-lim, lim + 1):
            for v in range(-lim, lim + 1):
                if u == 0 and v == 0:
                    continue
                if (u + v * lam) % r == 0:
                    q = u * u - u * v + v * v
                    if min_seen is None or q < min_seen:
                        min_seen = q
        if min_seen != r:
            all_norm_min_ok = False

        # Pigeonhole box: find a B with area < r and confirm an uncovered residue.
        B = 0
        while (2 * B + 1) ** 2 < r:
            B += 1
        B_bad = B - 1
        if B_bad >= 0:
            covered = set()
            for a in range(-B_bad, B_bad + 1):
                for b in range(-B_bad, B_bad + 1):
                    covered.add((a + b * lam) % r)
            if len(covered) >= r:
                all_box_pigeonhole_ok = False
            # Also check the count never exceeds the box size.
            if len(covered) > (2 * B_bad + 1) ** 2:
                all_box_pigeonhole_ok = False

        # BSGS cover with m = floor(sqrt r)+1.
        m = math.isqrt(r) + 1
        if not (r < m * m):
            all_bsgs_ok = False
        A = {t % r for t in range(m)}
        Bstep = {(q * m) % r for q in range(m)}
        covered_bsgs = {(a + bb) % r for a in A for bb in Bstep}
        if len(covered_bsgs) != r or len(A) > m or len(Bstep) > m:
            all_bsgs_ok = False
        if len(A) * len(Bstep) < r:
            all_bsgs_ok = False

        num_checked += 1
        print(
            f"r={r:3d} lam={lam:3d} b1={b1} N={eis_norm(b1):3d} "
            f"lam1/sqrt(r)={ratio:.9f} det_ok={abs(det_r) == r} "
            f"min_norm={min_seen}"
        )

    result = {
        "ok": True,
        "num_primes": num_checked,
        "all_det_ok": all_det_ok,
        "all_norm_min_ok": all_norm_min_ok,
        "all_euclid_bounds_ok": all_euclid_bounds_ok,
        "all_reduced_ok": all_reduced_ok,
        "all_box_pigeonhole_ok": all_box_pigeonhole_ok,
        "all_bsgs_ok": all_bsgs_ok,
        "min_lambda1_over_sqrt_r": round(min_lam_ratio, 12),
        "max_lambda1_over_sqrt_r": round(max_lam_ratio, 12),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
