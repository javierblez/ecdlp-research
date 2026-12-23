#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7493 (F_{p^12} tower and final-exp factorization).

Implements F_{p^2}=F_p[u]/(u^2+1),
F_{p^6}=F_{p^2}[v]/(v^3 - xi), F_{p^12}=F_{p^6}[w]/(w^2 - v)
for BN254 (xi=9+u) and BLS12-381 (xi=1+u), verifying inversion and
f^{(p^6-1)(p^2+1)Phi_12(p)} = f^{p^12-1} = 1 on 20 random elements each.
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
        self.f2_zero = (0, 0)
        self.f2_one = (1, 0)
        self.f6_zero = ((0, 0), (0, 0), (0, 0))
        self.f6_one = ((1, 0), (0, 0), (0, 0))
        self.one = (((1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)))

    # ---- F_{p^2} = F_p[u]/(u^2+1) ----
    def f2_add(self, a, b):
        p = self.p
        return (a[0] + b[0]) % p, (a[1] + b[1]) % p

    def f2_sub(self, a, b):
        p = self.p
        return (a[0] - b[0]) % p, (a[1] - b[1]) % p

    def f2_neg(self, a):
        p = self.p
        return (-a[0]) % p, (-a[1]) % p

    def f2_scale(self, k: int, a):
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

    # ---- F_{p^6} = F_{p^2}[v]/(v^3 - xi) ----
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
        # v * (c0 + c1 v + c2 v^2) = xi*c2 + c0*v + c1*v^2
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
        # d = a0^3 + xi*a1^3 + xi^2*a2^3 - 3*xi*a0*a1*a2
        d = f2a(f2a(a0c, f2m(xi, a1c)), f2m(xi2, a2c))
        prod3 = f2m(self.f2_scale(3, xi), f2m(a0a1, a2))
        d = f2s(d, prod3)
        di = self.f2_inv(d)
        n0 = f2s(a0sq, f2m(xi, a1a2))
        n1 = f2s(f2m(xi, a2sq), a0a1)
        n2 = f2s(a1sq, a0a2)
        return f2m(n0, di), f2m(n1, di), f2m(n2, di)

    # ---- F_{p^12} = F_{p^6}[w]/(w^2 - v) ----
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


def audit_tower(name: str, p: int, xi, rng_seed: int, samples: int = 20):
    T = Tower(p, xi)
    rng = random.Random(rng_seed)
    exp_full = p ** 12 - 1
    exp_factor = (p ** 6 - 1) * (p ** 2 + 1) * (p ** 4 - p ** 2 + 1)
    assert exp_full == exp_factor
    inverses = 0
    fermat_checks = 0
    for _ in range(samples):
        f = random_f12(rng, p)
        assert f != (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)))
        finv = T.f12_inv(f)
        assert T.f12_mul(f, finv) == T.one
        inverses += 1
        assert T.f12_pow(f, exp_factor) == T.one
        fermat_checks += 1
    return inverses, fermat_checks


def main() -> None:
    t0 = time.time()
    xi_bn = (9, 1)    # 9 + u
    xi_bls = (1, 1)   # 1 + u
    bn_inv, bn_fer = audit_tower("BN254", BN_P, xi_bn, 0x360001, 20)
    bls_inv, bls_fer = audit_tower("BLS12-381", BLS_P, xi_bls, 0x360002, 20)
    assert bn_inv == bls_inv == 20
    assert bn_fer == bls_fer == 20
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "tower_curves_checked": 2,
        "BN254_p_bits": BN_P.bit_length(),
        "BLS12_381_p_bits": BLS_P.bit_length(),
        "BN254_inversion_checks": bn_inv,
        "BN254_fermat_checks": bn_fer,
        "BLS12_381_inversion_checks": bls_inv,
        "BLS12_381_fermat_checks": bls_fer,
        "factorization_identity_verified": True,
        "all_inverses_exact": True,
        "all_p12_minus_1_exponents_one": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
