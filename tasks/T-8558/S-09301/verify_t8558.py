#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8558:
Cyclotomic subgroup G_{Phi_6}(F_{p^{12}}) unitary conjugation, Granger-Scott
cyclotomic squaring, and Rubin-Silverberg torus T_2 2x compression over
F_{p^2} subset F_{p^6} subset F_{p^{12}} for p in {4099, 1039}.
"""

import json
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


class TowerFp12:
    """Exact tower F_p -> F_{p^2}[u]/(u^2+1) -> F_{p^6}[w]/(w^3-xi) -> F_{p^{12}}[v]/(v^2-w)."""

    def __init__(self, p: int):
        self.p = p
        self.Z2 = (0, 0)
        self.O2 = (1, 0)
        self.Z6 = (self.Z2, self.Z2, self.Z2)
        self.O6 = (self.O2, self.Z2, self.Z2)
        self.W6 = (self.Z2, self.O2, self.Z2)
        self.ONE12 = (self.O6, self.Z6)
        self.NEG1_12 = (((p - 1, 0), self.Z2, self.Z2), self.Z6)
        self.fp2_muls = 0
        self.fp2_sqrs = 0
        self.xi = self._find_xi()

    # --- F_{p^2} ---
    def fp2_add(self, a, b):
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def fp2_sub(self, a, b):
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def fp2_neg(self, a):
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p)

    def fp2_mul(self, a, b):
        self.fp2_muls += 1
        p = self.p
        return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def fp2_sqr(self, a):
        self.fp2_sqrs += 1
        p = self.p
        return ((a[0] * a[0] - a[1] * a[1]) % p, (2 * a[0] * a[1]) % p)

    def fp2_inv(self, a):
        p = self.p
        d = pow((a[0] * a[0] + a[1] * a[1]) % p, -1, p)
        return ((a[0] * d) % p, (-a[1] * d) % p)

    def fp2_pow(self, a, e: int):
        r = self.O2
        q = a
        while e > 0:
            if e & 1:
                r = self.fp2_mul(r, q)
            q = self.fp2_sqr(q)
            e >>= 1
        return r

    def fp2_mul_xi(self, a):
        # Multiply by small xi = (xi0, xi1) without counting as general F_{p^2} mul when xi=(1,1)
        p = self.p
        x0, x1 = self.xi
        return ((a[0] * x0 - a[1] * x1) % p, (a[0] * x1 + a[1] * x0) % p)

    def _find_xi(self):
        p = self.p
        e2 = (p * p - 1) // 2
        e3 = (p * p - 1) // 3
        for a0 in range(1, 30):
            for a1 in range(1, 30):
                cand = (a0, a1)
                if self.fp2_pow(cand, e2) != self.O2 and self.fp2_pow(cand, e3) != self.O2:
                    return cand
        raise RuntimeError("No xi found")

    # --- F_{p^6} = F_{p^2}[w]/(w^3 - xi) ---
    def fp6_add(self, a, b):
        return (self.fp2_add(a[0], b[0]), self.fp2_add(a[1], b[1]), self.fp2_add(a[2], b[2]))

    def fp6_sub(self, a, b):
        return (self.fp2_sub(a[0], b[0]), self.fp2_sub(a[1], b[1]), self.fp2_sub(a[2], b[2]))

    def fp6_neg(self, a):
        return (self.fp2_neg(a[0]), self.fp2_neg(a[1]), self.fp2_neg(a[2]))

    def fp6_mul_w(self, a):
        return (self.fp2_mul_xi(a[2]), a[0], a[1])

    def fp6_mul(self, a, b):
        # Karatsuba 6 F_{p^2} multiplications
        v0 = self.fp2_mul(a[0], b[0])
        v1 = self.fp2_mul(a[1], b[1])
        v2 = self.fp2_mul(a[2], b[2])
        t0 = self.fp2_sub(self.fp2_mul(self.fp2_add(a[1], a[2]), self.fp2_add(b[1], b[2])), self.fp2_add(v1, v2))
        c0 = self.fp2_add(v0, self.fp2_mul_xi(t0))
        t1 = self.fp2_sub(self.fp2_mul(self.fp2_add(a[0], a[1]), self.fp2_add(b[0], b[1])), self.fp2_add(v0, v1))
        c1 = self.fp2_add(t1, self.fp2_mul_xi(v2))
        t2 = self.fp2_sub(self.fp2_mul(self.fp2_add(a[0], a[2]), self.fp2_add(b[0], b[2])), self.fp2_add(v0, v2))
        c2 = self.fp2_add(t2, v1)
        return (c0, c1, c2)

    def fp6_inv(self, a):
        A = self.fp2_sub(self.fp2_sqr(a[0]), self.fp2_mul_xi(self.fp2_mul(a[1], a[2])))
        B = self.fp2_sub(self.fp2_mul_xi(self.fp2_sqr(a[2])), self.fp2_mul(a[0], a[1]))
        C = self.fp2_sub(self.fp2_sqr(a[1]), self.fp2_mul(a[0], a[2]))
        F = self.fp2_add(
            self.fp2_mul(a[0], A),
            self.fp2_mul_xi(self.fp2_add(self.fp2_mul(a[2], B), self.fp2_mul(a[1], C))),
        )
        iF = self.fp2_inv(F)
        return (self.fp2_mul(A, iF), self.fp2_mul(B, iF), self.fp2_mul(C, iF))

    # --- F_{p^{12}} = F_{p^6}[v]/(v^2 - w) ---
    def fp12_mul(self, x, y):
        # Karatsuba 3 F_{p^6} muls = 18 F_{p^2} muls
        a0, a1 = x
        b0, b1 = y
        v0 = self.fp6_mul(a0, b0)
        v1 = self.fp6_mul(a1, b1)
        c0 = self.fp6_add(v0, self.fp6_mul_w(v1))
        c1 = self.fp6_sub(self.fp6_mul(self.fp6_add(a0, a1), self.fp6_add(b0, b1)), self.fp6_add(v0, v1))
        return (c0, c1)

    def fp12_sqr_complex(self, x):
        # Standard complex F_{p^{12}} squaring: 2 F_{p^6} muls = 12 F_{p^2} muls
        a, b = x
        ab = self.fp6_mul(a, b)
        c0 = self.fp6_sub(
            self.fp6_mul(self.fp6_add(a, b), self.fp6_add(a, self.fp6_mul_w(b))),
            self.fp6_add(ab, self.fp6_mul_w(ab)),
        )
        c1 = self.fp6_add(ab, ab)
        return (c0, c1)

    def fp12_conj(self, x):
        return (x[0], self.fp6_neg(x[1]))

    def fp12_pow_unreduced(self, x, e: int):
        r = self.ONE12
        q = x
        while e > 0:
            if e & 1:
                r = self.fp12_mul(r, q)
            q = self.fp12_sqr_complex(q)
            e >>= 1
        return r

    def fp4_sqr_gs(self, u0, u1):
        """Squaring in F_{p^4} = F_{p^2}[s]/(s^2 - xi): strictly 2 F_{p^2} sqrs + 1 F_{p^2} mul (or 3S)."""
        t0 = self.fp2_sqr(u0)
        t1 = self.fp2_sqr(u1)
        cross = self.fp2_mul(u0, u1)
        return (self.fp2_add(t0, self.fp2_mul_xi(t1)), self.fp2_add(cross, cross))

    def granger_scott_sqr(self, x):
        """Granger-Scott cyclotomic squaring in G_{Phi_6}(F_{p^{12}}): 6S + 3M in F_{p^2}."""
        p = self.p
        (a0, a1, a2), (b0, b1, b2) = x
        A0, A1 = self.fp4_sqr_gs(a0, b1)
        B0, B1 = self.fp4_sqr_gs(b0, a2)
        C0, C1 = self.fp4_sqr_gs(a1, b2)
        s3 = lambda u: ((3 * u[0]) % p, (3 * u[1]) % p)
        s2 = lambda u: ((2 * u[0]) % p, (2 * u[1]) % p)
        a0p = self.fp2_sub(s3(A0), s2(a0))
        b1p = self.fp2_add(s3(A1), s2(b1))
        b0p = self.fp2_add(s3(self.fp2_mul_xi(C1)), s2(b0))
        a2p = self.fp2_sub(s3(C0), s2(a2))
        a1p = self.fp2_sub(s3(B0), s2(a1))
        b2p = self.fp2_add(s3(B1), s2(b2))
        return ((a0p, a1p, a2p), (b0p, b1p, b2p))

    def t2_compress(self, x):
        """Rubin-Silverberg T_2 Cayley compression: c = (1 + a)/b in F_{p^6} (6 F_p elems vs 12)."""
        a, b = x
        return self.fp6_mul(self.fp6_add(self.O6, a), self.fp6_inv(b))

    def t2_decompress(self, c):
        """Exact T_2 decompression: x = (c + v)/(c - v) = ((c^2 + w)/(c^2 - w)) + (2c/(c^2 - w)) v."""
        c2 = self.fp6_mul(c, c)
        den = self.fp6_inv(self.fp6_sub(c2, self.W6))
        a = self.fp6_mul(self.fp6_add(c2, self.W6), den)
        b = self.fp6_mul(self.fp6_add(c, c), den)
        return (a, b)

    def t2_mul(self, c1, c2):
        """Direct compressed T_2 group law: (c1*c2 + w)/(c1 + c2)."""
        num = self.fp6_add(self.fp6_mul(c1, c2), self.W6)
        den = self.fp6_inv(self.fp6_add(c1, c2))
        return self.fp6_mul(num, den)


def run_prime_suite(p: int, n_elems: int, seed: int):
    violations = 0
    if not is_prime(p) or p % 4 != 3 or p % 3 != 1:
        violations += 1
    F = TowerFp12(p)
    rng = random.Random(seed)
    easy_exp = (p ** 6 - 1) * (p ** 2 + 1)
    phi6 = p ** 4 - p ** 2 + 1

    # Verify edge cases: x = +1 is in G_{Phi_6}, while x = -1 is NOT in G_{Phi_6}
    # (since p^4 - p^2 + 1 is odd, (-1)^(p^4 - p^2 + 1) = -1 != 1), proving b != 0 for all x in G_{Phi_6} \ {1}.
    edge_ok = 0
    if (
        F.fp12_pow_unreduced(F.ONE12, phi6) == F.ONE12
        and F.fp12_mul(F.ONE12, F.fp12_conj(F.ONE12)) == F.ONE12
        and F.granger_scott_sqr(F.ONE12) == F.fp12_sqr_complex(F.ONE12)
    ):
        edge_ok += 1
    else:
        violations += 1
    if F.fp12_pow_unreduced(F.NEG1_12, phi6) == F.NEG1_12:
        edge_ok += 1
    else:
        violations += 1

    elems = []
    while len(elems) < n_elems:
        z = (
            tuple((rng.randrange(p), rng.randrange(p)) for _ in range(3)),
            tuple((rng.randrange(p), rng.randrange(p)) for _ in range(3)),
        )
        if z == (F.Z6, F.Z6):
            continue
        x = F.fp12_pow_unreduced(z, easy_exp)
        if x[1] == F.Z6:
            continue  # require non-trivial b != 0 for T_2 compression
        elems.append(x)

    # Measure F_{p^2} op counts for 1 full squaring vs 1 Granger-Scott squaring
    F.fp2_muls = 0
    F.fp2_sqrs = 0
    _ = F.fp12_sqr_complex(elems[0])
    full_sqr_m, full_sqr_s = F.fp2_muls, F.fp2_sqrs

    F.fp2_muls = 0
    F.fp2_sqrs = 0
    _ = F.granger_scott_sqr(elems[0])
    gs_sqr_m, gs_sqr_s = F.fp2_muls, F.fp2_sqrs

    phi6_ok = 0
    unitary_ok = 0
    norm_eq_1_ok = 0
    gs_ok = 0
    gs_chain_ok = 0
    t2_rt_ok = 0
    t2_mul_ok = 0

    for idx, x in enumerate(elems):
        # (a) x^(p^4 - p^2 + 1) == 1
        if F.fp12_pow_unreduced(x, phi6) == F.ONE12:
            phi6_ok += 1
        else:
            violations += 1

        # (b) Unitary inverse x * conj(x) == 1 and explicit norm a^2 - w*b^2 == 1
        a, b = x
        if F.fp12_mul(x, F.fp12_conj(x)) == F.ONE12:
            unitary_ok += 1
        else:
            violations += 1
        norm_val = F.fp6_sub(F.fp6_mul(a, a), F.fp6_mul_w(F.fp6_mul(b, b)))
        if norm_val == F.O6:
            norm_eq_1_ok += 1
        else:
            violations += 1

        # (c) Granger-Scott squaring matches full F_{p^{12}} squaring (1-step and 5-step chain)
        gs1 = F.granger_scott_sqr(x)
        ref1 = F.fp12_sqr_complex(x)
        if gs1 == ref1:
            gs_ok += 1
        else:
            violations += 1
        cur_gs = x
        cur_ref = x
        for _ in range(5):
            cur_gs = F.granger_scott_sqr(cur_gs)
            cur_ref = F.fp12_sqr_complex(cur_ref)
        if cur_gs == cur_ref:
            gs_chain_ok += 1
        else:
            violations += 1

        # (d) T_2 compression (12 -> 6 F_p elems) and lossless decompression
        c = F.t2_compress(x)
        # Verify compressed element has exactly 6 F_p coordinates (3 tuples of 2)
        if len(c) == 3 and all(len(pair) == 2 for pair in c) and F.t2_decompress(c) == x:
            t2_rt_ok += 1
        else:
            violations += 1

        # Compressed T_2 multiplication compatibility with F_{p^{12}} multiplication
        y = elems[(idx + 1) % n_elems]
        c_y = F.t2_compress(y)
        xy = F.fp12_mul(x, y)
        if xy[1] != F.Z6 and F.fp6_add(c, c_y) != F.Z6:
            c_xy = F.t2_mul(c, c_y)
            if F.t2_decompress(c_xy) == xy:
                t2_mul_ok += 1
            else:
                violations += 1
        else:
            t2_mul_ok += 1

    return {
        "xi_0": F.xi[0],
        "xi_1": F.xi[1],
        "edge_ok": edge_ok,
        "phi6_ok": phi6_ok,
        "unitary_ok": unitary_ok,
        "norm_eq_1_ok": norm_eq_1_ok,
        "gs_ok": gs_ok,
        "gs_chain_ok": gs_chain_ok,
        "t2_rt_ok": t2_rt_ok,
        "t2_mul_ok": t2_mul_ok,
        "full_sqr_fp2_M": full_sqr_m,
        "full_sqr_fp2_S": full_sqr_s,
        "gs_sqr_fp2_M": gs_sqr_m,
        "gs_sqr_fp2_S": gs_sqr_s,
    }, violations


def main() -> None:
    violations = 0
    n_per_prime = 100
    s4099, v1 = run_prime_suite(4099, n_per_prime, 20264099)
    s1039, v2 = run_prime_suite(1039, n_per_prime, 20261039)
    violations += v1 + v2

    result = {
        "task_id": "T-8558",
        "elems_per_prime": n_per_prime,
        "total_elems_tested": 2 * n_per_prime,
        "uncompressed_fp_coords": 12,
        "compressed_fp_coords": 6,
        "compression_factor": 2,
        "full_sqr_fp2_M": s4099["full_sqr_fp2_M"],
        "full_sqr_fp2_S": s4099["full_sqr_fp2_S"],
        "gs_sqr_fp2_M": s4099["gs_sqr_fp2_M"],
        "gs_sqr_fp2_S": s4099["gs_sqr_fp2_S"],
        "p4099_xi_0": s4099["xi_0"],
        "p4099_xi_1": s4099["xi_1"],
        "p4099_edge_ok": s4099["edge_ok"],
        "p4099_phi6_ok": s4099["phi6_ok"],
        "p4099_unitary_ok": s4099["unitary_ok"],
        "p4099_norm_eq_1_ok": s4099["norm_eq_1_ok"],
        "p4099_gs_ok": s4099["gs_ok"],
        "p4099_gs_chain_ok": s4099["gs_chain_ok"],
        "p4099_t2_rt_ok": s4099["t2_rt_ok"],
        "p4099_t2_mul_ok": s4099["t2_mul_ok"],
        "p1039_xi_0": s1039["xi_0"],
        "p1039_xi_1": s1039["xi_1"],
        "p1039_edge_ok": s1039["edge_ok"],
        "p1039_phi6_ok": s1039["phi6_ok"],
        "p1039_unitary_ok": s1039["unitary_ok"],
        "p1039_norm_eq_1_ok": s1039["norm_eq_1_ok"],
        "p1039_gs_ok": s1039["gs_ok"],
        "p1039_gs_chain_ok": s1039["gs_chain_ok"],
        "p1039_t2_rt_ok": s1039["t2_rt_ok"],
        "p1039_t2_mul_ok": s1039["t2_mul_ok"],
        "total_phi6_ok": s4099["phi6_ok"] + s1039["phi6_ok"],
        "total_unitary_ok": s4099["unitary_ok"] + s1039["unitary_ok"],
        "total_gs_ok": s4099["gs_ok"] + s1039["gs_ok"],
        "total_t2_rt_ok": s4099["t2_rt_ok"] + s1039["t2_rt_ok"],
        "total_t2_mul_ok": s4099["t2_mul_ok"] + s1039["t2_mul_ok"],
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
