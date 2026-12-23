#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7494 (unitary conjugation-inversion).

Computes g = f^{(p^6-1)(p^2+1)} for 30 random f in the F_{p^12} tower on
BN254 and BLS12-381, and verifies exact g^{p^6} = (c0,-c1) = g^{-1} and
g^{Phi_12(p)} = 1.
"""
from __future__ import annotations

import json
import random
import time

BN_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
BLS_P = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787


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


def audit(name: str, p: int, xi, seed: int, samples: int = 30):
    T = Tower(p, xi)
    rng = random.Random(seed)
    easy_exp = (p ** 6 - 1) * (p ** 2 + 1)
    p6 = p ** 6
    phi_exp = p ** 4 - p ** 2 + 1
    conj_ok = inv_ok = cyclo_ok = 0
    for _ in range(samples):
        f = random_f12(rng, p)
        assert f != (((0, 0), (0, 0), (0, 0)),
                     ((0, 0), (0, 0), (0, 0)))
        g = T.f12_pow(f, easy_exp)
        g_p6 = T.f12_pow(g, p6)
        conj = (g[0], T.f6_neg(g[1]))
        assert g_p6 == conj
        conj_ok += 1
        ginv = T.f12_inv(g)
        assert g_p6 == ginv
        assert T.f12_mul(g, ginv) == T.one
        inv_ok += 1
        assert T.f12_pow(g, phi_exp) == T.one
        cyclo_ok += 1
    return conj_ok, inv_ok, cyclo_ok


def main() -> None:
    t0 = time.time()
    xi_bn = (9, 1)
    xi_bls = (1, 1)
    bn_c, bn_i, bn_p = audit("BN254", BN_P, xi_bn, 0x360101, 30)
    bls_c, bls_i, bls_p = audit("BLS12-381", BLS_P, xi_bls, 0x360102, 30)
    assert bn_c == bn_i == bn_p == 30
    assert bls_c == bls_i == bls_p == 30
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "BN254_samples": 30,
        "BN254_conjugation_checks": bn_c,
        "BN254_inversion_checks": bn_i,
        "BN254_cyclotomic_checks": bn_p,
        "BLS12_381_samples": 30,
        "BLS12_381_conjugation_checks": bls_c,
        "BLS12_381_inversion_checks": bls_i,
        "BLS12_381_cyclotomic_checks": bls_p,
        "all_g_p6_eq_conj_eq_inv": True,
        "all_g_phi12_eq_one": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
