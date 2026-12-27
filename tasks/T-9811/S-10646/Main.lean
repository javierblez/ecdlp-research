import Mathlib

namespace ECDLP.Psi3

/-- The 3rd division polynomial for `E_{a,b} : y^2 = x^3 + a x + b`. -/
def psi3 {K : Type*} [Field K] (a b x : K) : K :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- The affine doubling x-coordinate `x(2P)` for `P = (x, y)`. -/
def x2 {K : Type*} [Field K] (a x y : K) : K :=
  ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x

/-- Exact identity `x(2P) - x = -psi_3(a,b,x) / (4 y^2)` on the curve. -/
theorem x2_sub_x {K : Type*} [Field K] (a b x y : K)
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    x2 a x y - x = -psi3 a b x / (4 * y ^ 2) := by
  have h4 : (4 : K) ≠ 0 := by
    intro h
    apply h2
    have h22 : (2 : K) * 2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h22).elim id id
  unfold x2 psi3
  field_simp [h4, h2, hy]
  linear_combination (-48 * x) * hcurve

/-- Exact 3-torsion characterization: `x(2P) = x` iff `psi_3(a,b,x) = 0`. -/
theorem x2_eq_x_iff {K : Type*} [Field K] (a b x y : K)
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    x2 a x y = x ↔ psi3 a b x = 0 := by
  have hid := x2_sub_x a b x y hcurve h2 hy
  have h4 : (4 : K) ≠ 0 := by
    intro h
    apply h2
    have h22 : (2 : K) * 2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h22).elim id id
  have hden : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
  constructor
  · intro h
    have hsub : x2 a x y - x = 0 := by rw [h]; ring
    rw [hid] at hsub
    have : -psi3 a b x = 0 := (div_eq_zero_iff.mp hsub).resolve_right hden
    exact neg_eq_zero.mp this
  · intro h
    have hsub : x2 a x y - x = 0 := by
      rw [hid, h]
      simp
    exact sub_eq_zero.mp hsub

/-- The `j = 0` (`a = 0`) factorization of `psi_3`. -/
theorem psi3_zero_a {K : Type*} [Field K] (b x : K) :
    psi3 0 b x = 3 * x * (x ^ 3 + 4 * b) := by
  unfold psi3
  ring

/-- In particular, `psi_3(0, b, 0) = 0`. -/
theorem psi3_zero_a_zero_x {K : Type*} [Field K] (b : K) :
    psi3 0 b 0 = 0 := by
  rw [psi3_zero_a]
  ring

end ECDLP.Psi3
