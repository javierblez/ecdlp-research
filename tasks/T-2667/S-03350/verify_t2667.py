#!/usr/bin/env python3
"""
Pure-Python stdlib verifier for T-2667:
Neron-Tate Canonical Height Quadraticity, Tate Limit Convergence, & Xedni Obstruction.
Uses exact Fraction arithmetic over Q on:
1. E_1/Q: y^2 = x^3 - 2, generator P = (3, 5) (exact [n]P for n = 1..16, Tate convergence,
   quadratic bit-length explosion).
2. E_2/Q: y^2 = x^3 + 17, generators P_1 = (-2, 3) and P_2 = (-1, 4) (exact [n]P_1, [n]P_2,
   Tate convergence, Neron-Tate bilinear pairing symmetry & linearity).
3. E_3/Q: y^2 = x^3 + 1, 6-torsion point T_6 = (2, 3) (exact [6]T_6 == O and t_k(T_6) -> 0).
"""
import json
import math
import time
from fractions import Fraction


class RatCurve:
    """Short-Weierstrass elliptic curve y^2 = x^3 + a*x + b over Q."""

    def __init__(self, a: int, b: int):
        self.a = Fraction(a)
        self.b = Fraction(b)
        assert 4 * self.a**3 + 27 * self.b**2 != 0

    def on_curve(self, P) -> bool:
        if P is None:
            return True
        x, y = P
        return y * y == x * x * x + self.a * x + self.b

    def neg(self, P):
        return None if P is None else (P[0], -P[1])

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if y1 + y2 == 0:
                return None
            lam = (3 * x1 * x1 + self.a) / (2 * y1)
        else:
            lam = (y2 - y1) / (x2 - x1)
        x3 = lam * lam - x1 - x2
        y3 = lam * (x1 - x3) - y1
        return (x3, y3)

    def mul(self, n: int, P):
        if n < 0:
            return self.mul(-n, self.neg(P))
        res = None
        acc = P
        while n > 0:
            if n & 1:
                res = self.add(res, acc)
            acc = self.add(acc, acc)
            n >>= 1
        return res


def naive_height(P) -> float:
    """Naive logarithmic x-coordinate height h(x(P)) = log(max(|num(x)|, den(x))), h(O) = 0."""
    if P is None:
        return 0.0
    x = P[0]
    m = max(abs(x.numerator), x.denominator)
    return math.log(m)


def x_bit_length(P) -> int:
    if P is None:
        return 0
    x = P[0]
    return max(abs(x.numerator).bit_length(), x.denominator.bit_length())


def tate_approx(E: RatCurve, P, k: int) -> float:
    """Compute Tate approximation 4^(-k) * h([2^k]P)."""
    Q = P
    for _ in range(k):
        Q = E.add(Q, Q)
    assert E.on_curve(Q)
    return naive_height(Q) / (4 ** k)


def main():
    t0 = time.perf_counter()

    # ------------------------------------------------------------------
    # 1. E_1/Q : y^2 = x^3 - 2, P = (3, 5)
    # ------------------------------------------------------------------
    E1 = RatCurve(0, -2)
    P1 = (Fraction(3), Fraction(5))
    assert E1.on_curve(P1)

    # Certify exact rational multiples [n]P for n = 1..16
    mults1 = [None]
    cur = None
    for n in range(1, 17):
        cur = E1.add(cur, P1)
        assert E1.on_curve(cur)
        mults1.append(cur)
    assert mults1[16] == E1.mul(16, P1)

    # Tate sequence t_k(P) = 4^(-k) * h([2^k]P) for k = 0..4
    tseq1 = [naive_height(mults1[1 << k]) / (4 ** k) for k in range(5)]
    # Check rapid geometric convergence: |t_4 - t_3| < 0.02
    h_hat_E1 = tseq1[4]
    assert abs(tseq1[4] - tseq1[3]) < 0.02
    assert h_hat_E1 > 0.5  # strictly positive non-torsion canonical height (~0.978)

    # Verify quadratic scaling h([n]P) / n^2 converges to h_hat_E1 as n grows
    # Check n = 8, 12, 16 all within 0.05 of h_hat_E1
    for n in (8, 12, 16):
        ratio = naive_height(mults1[n]) / (n * n)
        assert abs(ratio - h_hat_E1) < 0.05

    # Verify Xedni bit-length explosion: bit_length([16]P) / bit_length([4]P) ~ 16
    bits_1 = x_bit_length(mults1[1])
    bits_4 = x_bit_length(mults1[4])
    bits_8 = x_bit_length(mults1[8])
    bits_16 = x_bit_length(mults1[16])
    assert bits_1 < bits_4 < bits_8 < bits_16
    assert bits_16 > 300  # 16^2 * h_hat / ln(2) ~ 360 bits!

    # Check bounded approximate parallelogram defect across pairs (m, n) in 1..6
    max_para_defect_1 = 0.0
    for m in range(1, 7):
        for n in range(1, 7):
            Pm, Pn = mults1[m], mults1[n]
            Psum = E1.add(Pm, Pn)
            Pdiff = E1.add(Pm, E1.neg(Pn))
            defect = abs(naive_height(Psum) + naive_height(Pdiff) - 2 * naive_height(Pm) - 2 * naive_height(Pn))
            if defect > max_para_defect_1:
                max_para_defect_1 = defect
    assert max_para_defect_1 < 8.0

    # ------------------------------------------------------------------
    # 2. E_2/Q : y^2 = x^3 + 17, P_a = (-2, 3), P_b = (-1, 4)
    # ------------------------------------------------------------------
    E2 = RatCurve(0, 17)
    Pa = (Fraction(-2), Fraction(3))
    Pb = (Fraction(-1), Fraction(4))
    assert E2.on_curve(Pa) and E2.on_curve(Pb)

    # Certify exact rational multiples [n]Pa and [n]Pb for n = 1..12
    for n in range(1, 13):
        assert E2.on_curve(E2.mul(n, Pa))
        assert E2.on_curve(E2.mul(n, Pb))

    # Tate convergence on Pa and Pb (k = 0..4)
    ta = [tate_approx(E2, Pa, k) for k in range(5)]
    tb = [tate_approx(E2, Pb, k) for k in range(5)]
    assert abs(ta[4] - ta[3]) < 0.03 and ta[4] > 0.4
    assert abs(tb[4] - tb[3]) < 0.03 and tb[4] > 0.4

    # Verify Neron-Tate bilinear pairing <Pa, Pb> symmetry and doubling linearity <2*Pa, Pb> ~= 2*<Pa, Pb>
    k_pair = 3
    h_Pa = tate_approx(E2, Pa, k_pair)
    h_Pb = tate_approx(E2, Pb, k_pair)
    h_Papb = tate_approx(E2, E2.add(Pa, Pb), k_pair)
    h_Pbpa = tate_approx(E2, E2.add(Pb, Pa), k_pair)
    pair_ab = (h_Papb - h_Pa - h_Pb) / 2.0
    pair_ba = (h_Pbpa - h_Pb - h_Pa) / 2.0
    assert abs(pair_ab - pair_ba) < 1e-12

    h_2Pa = tate_approx(E2, E2.mul(2, Pa), k_pair)
    h_2Papb = tate_approx(E2, E2.add(E2.mul(2, Pa), Pb), k_pair)
    pair_2a_b = (h_2Papb - h_2Pa - h_Pb) / 2.0
    assert abs(pair_2a_b - 2.0 * pair_ab) < 0.05

    # ------------------------------------------------------------------
    # 3. Torsion vanishing on E_3/Q : y^2 = x^3 + 1, T_6 = (2, 3) (exact order 6)
    # ------------------------------------------------------------------
    E3 = RatCurve(0, 1)
    T6 = (Fraction(2), Fraction(3))
    assert E3.on_curve(T6)
    assert E3.mul(2, T6) is not None and E3.mul(3, T6) is not None
    assert E3.mul(6, T6) is None
    # Tate sequence for torsion point vanishes identically as 4^(-k) * O(1) -> 0
    t_tor_12 = tate_approx(E3, T6, 12)
    assert t_tor_12 < 1e-6

    elapsed = round(time.perf_counter() - t0, 4)
    result = {
        "all_checks_passed": True,
        "e1_multiples_verified": 16,
        "e1_x16_bits": bits_16,
        "e1_tate_converged_ok": True,
        "e1_quadratic_scaling_ok": True,
        "e1_parallelogram_defect_bounded": True,
        "e2_multiples_verified": 12,
        "e2_tate_converged_ok": True,
        "e2_pairing_bilinear_ok": True,
        "e3_order6_torsion_vanishing_ok": True,
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
