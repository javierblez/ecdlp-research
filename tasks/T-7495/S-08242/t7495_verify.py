#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7495 (exact hard-part quotient and mu_r projection).

Computes h = Phi_12(p)/r for BN254 and BLS12-381, verifies
Phi_12(p) = h*r exactly, and verifies that 20 random F_{p^12}^* elements
raised to (p^6-1)(p^2+1)h land in the exact prime-order r subgroup
(e^r = 1 and e != 1).
"""
from __future__ import annotations

import json
import random
import time

BN_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
BN_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BLS_P = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
BLS_R = 52435875175126190479447740508185965837690552500527637822603658699938581184513


class Tower:
    def __init__(self, p: int, xi):
        self.p = p
        self.xi = xi
        self.one = (((1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)))

    def f2_add(self, a, b):
        p = self.p
        return (a[0] + b[0]) % p, (a[1] + b[1]) % p

    def f2_sub(self, a, b):
        p = self.p
        return (a[0] - b[0]) % p, (a[1] - b[1]) % p

    def f2_neg(self, a):
        p = self.p
        return (-a[0]) % p, (-a[1]) % p

    def f2_scale(self, k, a):
        p = self.p
        return (k * a[0]) % p, (k * a[1]) % p

    def f2_mul(self, a, b):
        p = self.p
        a0, a1 = a
        b0, b1 = b
        t0 = a0 * b0 % p
        t1 = a1 * b1 % p
        return (t0 - t1) % p, ((a0 + a1) * (b0 + b1) - t0 - t1) % p

    def f2_inv(self, a):
        p = self.p
        a0, a1 = a
        n = (a0 * a0 + a1 * a1) % p
        ni = pow(n, -1, p)
        return a0 * ni % p, (-a1) * ni % p

    def f6_add(self, a, b):
        return (self.f2_add(a[0], b[0]), self.f2_add(a[1], b[1]),
                self.f2_add(a[2], b[2]))

    def f6_sub(self, a, b):
        return (self.f2_sub(a[0], b[0]), self.f2_sub(a[1], b[1]),
                self.f2_sub(a[2], b[2]))

    def f6_neg(self, a):
        return (self.f2_neg(a[0]), self.f2_neg(a[1]), self.f2_neg(a[2]))

    def f6_mul(self, a, b):
        f2m = self.f2_mul
        f2a = self.f2_add
        f2s = self.f2_sub
        a0, a1, a2 = a
        b0, b1, b2 = b
        m0 = f2m(a0, b0)
        m1 = f2m(a1, b1)
        m2 = f2m(a2, b2)
        m01 = f2s(f2s(f2m(f2a(a0, a1), f2a(b0, b1)), m0), m1)
        m02 = f2s(f2s(f2m(f2a(a0, a2), f2a(b0, b2)), m0), m2)
        m12 = f2s(f2s(f2m(f2a(a1, a2), f2a(b1, b2)), m1), m2)
        r0 = f2a(m0, f2m(self.xi, m12))
        r1 = f2a(m01, f2m(self.xi, m2))
        r2 = f2a(m02, m1)
        return r0, r1, r2

    def f6_mul_v(self, a):
        return self.f2_mul(self.xi, a[2]), a[0], a[1]

    def f6_inv(self, a):
        f2m = self.f2_mul
        f2a = self.f2_add
        f2s = self.f2_sub
        xi = self.xi
        a0, a1, a2 = a
        a0sq = f2m(a0, a0)
        a1sq = f2m(a1, a1)
        a2sq = f2m(a2, a2)
        a0a1 = f2m(a0, a1)
        a0a2 = f2m(a0, a2)
        a1a2 = f2m(a1, a2)
        a0c = f2m(a0sq, a0)
        a1c = f2m(a1sq, a1)
        a2c = f2m(a2sq, a2)
        xi2 = f2m(xi, xi)
        d = f2a(f2a(a0c, f2m(xi, a1c)), f2m(xi2, a2c))
        d = f2s(d, f2m(self.f2_scale(3, xi), f2m(a0a1, a2)))
        di = self.f2_inv(d)
        n0 = f2s(a0sq, f2m(xi, a1a2))
        n1 = f2s(f2m(xi, a2sq), a0a1)
        n2 = f2s(a1sq, a0a2)
        return f2m(n0, di), f2m(n1, di), f2m(n2, di)

    def f12_add(self, a, b):
        return self.f6_add(a[0], b[0]), self.f6_add(a[1], b[1])

    def f12_sub(self, a, b):
        return self.f6_sub(a[0], b[0]), self.f6_sub(a[1], b[1])

    def f12_mul(self, a, b):
        f6m = self.f6_mul
        f6a = self.f6_add
        f6s = self.f6_sub
        a0, a1 = a
        b0, b1 = b
        m0 = f6m(a0, b0)
        m1 = f6m(a1, b1)
        m01 = f6s(f6s(f6m(f6a(a0, a1), f6a(b0, b1)), m0), m1)
        return f6a(m0, self.f6_mul_v(m1)), m01

    def f12_inv(self, a):
        f6m = self.f6_mul
        f6s = self.f6_sub
        a0, a1 = a
        norm = f6s(f6m(a0, a0), self.f6_mul_v(f6m(a1, a1)))
        ni = self.f6_inv(norm)
        return f6m(a0, ni), self.f6_neg(f6m(a1, ni))

    def f12_pow(self, x, e: int):
        mul = self.f12_mul
        R = self.one
        while e:
            if e & 1:
                R = mul(R, x)
            x = mul(x, x)
            e >>= 1
        return R


def random_f12(rng: random.Random, p: int):
    vals = [rng.randrange(p) for _ in range(12)]
    return (((vals[0], vals[1]), (vals[2], vals[3]), (vals[4], vals[5])),
            ((vals[6], vals[7]), (vals[8], vals[9]), (vals[10], vals[11])))


def audit(name: str, p: int, r: int, xi, seed: int, samples: int = 20):
    T = Tower(p, xi)
    phi_p = p ** 4 - p ** 2 + 1
    assert phi_p % r == 0
    h = phi_p // r
    assert phi_p == h * r
    final_exp = (p ** 6 - 1) * (p ** 2 + 1) * h
    assert final_exp * r == p ** 12 - 1
    rng = random.Random(seed)
    r_ok = 0
    nontrivial = 0
    for _ in range(samples):
        f = random_f12(rng, p)
        assert f != (((0, 0), (0, 0), (0, 0)),
                     ((0, 0), (0, 0), (0, 0)))
        e = T.f12_pow(f, final_exp)
        assert T.f12_pow(e, r) == T.one
        r_ok += 1
        assert e != T.one
        nontrivial += 1
    return h, r_ok, nontrivial


def main() -> None:
    t0 = time.time()
    bn_h, bn_r, bn_n = audit("BN254", BN_P, BN_R, (9, 1), 0x360201, 20)
    bls_h, bls_r, bls_n = audit("BLS12-381", BLS_P, BLS_R, (1, 1), 0x360202, 20)
    assert bn_r == bn_n == 20
    assert bls_r == bls_n == 20
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "BN254_phi12_divisible_by_r": True,
        "BN254_hard_part_bits": bn_h.bit_length(),
        "BN254_mu_r_checks": bn_r,
        "BN254_nontrivial_mu_r": bn_n,
        "BLS12_381_phi12_divisible_by_r": True,
        "BLS12_381_hard_part_bits": bls_h.bit_length(),
        "BLS12_381_mu_r_checks": bls_r,
        "BLS12_381_nontrivial_mu_r": bls_n,
        "final_exponent_times_r_eq_p12_minus_1": True,
        "all_e_to_r_eq_one": True,
        "all_e_nontrivial": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
