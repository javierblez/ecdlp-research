import Mathlib

namespace R110_3_EC_Smoothness

/-- Exact Semaev `S_2` symmetry: `x1 - x2 = 0 ↔ x1 = x2` in `ZMod p`. -/
theorem semaev_s2_zero_iff (p : ℕ) (x1 x2 : ZMod p) :
    x1 - x2 = 0 ↔ x1 = x2 :=
  sub_eq_zero

/-- Semaev `S_3` polynomial for `y^2 = x^3 + a*x + b` is symmetric in `(x1, x2)`:
`(x1 - x2)^2 * x3^2 - 2*((x1 + x2)*(x1*x2 + a) + 2*b)*x3 + ((x1*x2 - a)^2 - 4*b*(x1 + x2))`. -/
def semaevS3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
  2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
  ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

theorem semaev_s3_symm_12 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    semaevS3 a b x1 x2 x3 = semaevS3 a b x2 x1 x3 := by
  unfold semaevS3
  ring

theorem semaev_s3_symm_23 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    semaevS3 a b x1 x2 x3 = semaevS3 a b x1 x3 x2 := by
  unfold semaevS3
  ring

end R110_3_EC_Smoothness
