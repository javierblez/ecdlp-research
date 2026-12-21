#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for SafeGCDAndBatchInv (Library #54)."""
import json
import math
import random
import time

# secp256k1 field prime p (j = 0, y^2 = x^3 + 7)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F


def divstep(delta, f, g):
    if delta > 0 and (g & 1):
        return (1 - delta, g, (g - f) >> 1), (0, 2, -1, 1)
    else:
        g0 = g & 1
        return (1 + delta, f, (g + g0 * f) >> 1), (2, 0, g0, 1)


def mat_mul(A, B):
    return (
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    )


def safegcd_inv(g, p=P, steps=744):
    # Bernstein-Yang theorem guarantees termination in <= floor((49*256 + 57)/17) = 741 steps for 256-bit p
    delta, f, cur_g = 1, p, g % p
    T = (1, 0, 0, 1)
    for _ in range(steps):
        (delta, f, cur_g), M = divstep(delta, f, cur_g)
        T = mat_mul(M, T)
    assert f in (1, -1) and cur_g == 0
    inv2k = pow(pow(2, steps, p), -1, p)
    res = (inv2k * T[1]) % p
    if f == -1:
        res = (-res) % p
    return res, f, T


def montgomery_batch_inv(xs, p=P):
    n = len(xs)
    pref = [1] * (n + 1)
    for i, x in enumerate(xs):
        pref[i + 1] = (pref[i] * x) % p
    inv_acc = pow(pref[n], -1, p)  # SINGLE inversion!
    out = [0] * n
    for i in range(n - 1, -1, -1):
        out[i] = (inv_acc * pref[i]) % p
        inv_acc = (inv_acc * xs[i]) % p
    return out


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122154)

    # 1. Test Bernstein-Yang safegcd on 6 random 256-bit secp256k1 field elements
    safegcd_ok = 0
    for _ in range(6):
        g = rng.randrange(1, P)
        inv_g, f_end, T = safegcd_inv(g, P, steps=744)
        assert (inv_g * g) % P == 1
        # Check exact determinant 2^k and linear invariant on small trace too
        assert T[0] * T[3] - T[1] * T[2] == (1 << 744)
        assert (1 << 744) * f_end == T[0] * P + T[1] * g
        safegcd_ok += 1

    # 2. Check divstep GCD preservation on small odd integers
    gcd_checks = 0
    for f0 in [15, 21, 35, 99, 105]:
        for g0 in [6, 10, 14, 25, 42]:
            d0 = math.gcd(f0, g0)
            (_, f1, g1), _ = divstep(1, f0, g0)
            assert math.gcd(abs(f1), abs(g1)) == d0
            gcd_checks += 1

    # 3. Montgomery simultaneous batch inversion + secp256k1 Jacobian-to-affine normalization (32 points)
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    n_pts = 32
    Zs = [rng.randrange(1, P) for _ in range(n_pts)]
    jac_pts = [((Gx * pow(z, 2, P)) % P, (Gy * pow(z, 3, P)) % P, z) for z in Zs]
    z_invs = montgomery_batch_inv(Zs, P)
    for (X, Y, Z), zi in zip(jac_pts, z_invs):
        assert (Z * zi) % P == 1
        assert (Y * Y - (pow(X, 3, P) + 7 * pow(Z, 6, P))) % P == 0
        ax = (X * zi * zi) % P
        ay = (Y * zi * zi * zi) % P
        assert ax == Gx and ay == Gy
        assert (ay * ay - (pow(ax, 3, P) + 7)) % P == 0

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field": "secp256k1 F_p",
        "safegcd_256b_trials": safegcd_ok,
        "safegcd_steps": 744,
        "divstep_gcd_checks": gcd_checks,
        "montgomery_batch_pts": n_pts,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
