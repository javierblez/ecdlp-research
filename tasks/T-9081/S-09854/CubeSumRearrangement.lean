import Mathlib.Tactic

namespace ECDLP.CubeSumRearrangement

/-- Core cube sum rearrangement identity over any commutative ring:
    `x^3 + y^3 = (x + y)^3 - 3*x*y*(x + y)`. -/
theorem cube_sum_rearrangement {R : Type*} [CommRing R] (x y : R) :
    x ^ 3 + y ^ 3 = (x + y) ^ 3 - 3 * x * y * (x + y) := by
  ring

/-- Companion cube difference rearrangement:
    `x^3 - y^3 = (x - y)^3 + 3*x*y*(x - y)`. -/
theorem cube_diff_rearrangement {R : Type*} [CommRing R] (x y : R) :
    x ^ 3 - y ^ 3 = (x - y) ^ 3 + 3 * x * y * (x - y) := by
  ring

/-- Equivalent factored form `(x + y) * (x^2 - x*y + y^2)`. -/
theorem cube_sum_eq_factored {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 3 - 3 * x * y * (x + y) = (x + y) * (x ^ 2 - x * y + y ^ 2) := by
  ring

/-- Divisibility corollary: `(x + y) ∣ (x^3 + y^3)`. -/
theorem cube_sum_dvd {R : Type*} [CommRing R] (x y : R) :
    (x + y) ∣ (x ^ 3 + y ^ 3) := by
  refine ⟨(x + y) ^ 2 - 3 * x * y, ?_⟩
  ring

/-- Symmetry under swapping `x` and `y`. -/
theorem cube_sum_swap {R : Type*} [CommRing R] (x y : R) :
    (y + x) ^ 3 - 3 * y * x * (y + x) = x ^ 3 + y ^ 3 := by
  ring

/-- Oddness under simultaneous negation `(x, y) ↦ (-x, -y)`. -/
theorem cube_sum_neg {R : Type*} [CommRing R] (x y : R) :
    ((-x) + (-y)) ^ 3 - 3 * (-x) * (-y) * ((-x) + (-y)) = -(x ^ 3 + y ^ 3) := by
  ring

/-- Degree-3 homogeneity under scaling `(x, y) ↦ (c * x, c * y)`. -/
theorem cube_sum_scale {R : Type*} [CommRing R] (c x y : R) :
    (c * x + c * y) ^ 3 - 3 * (c * x) * (c * y) * (c * x + c * y) =
      c ^ 3 * (x ^ 3 + y ^ 3) := by
  ring

/-- Vanishing on the anti-diagonal `x + y = 0`. -/
theorem cube_sum_zero_of_add_eq_zero {R : Type*} [CommRing R] {x y : R}
    (h : x + y = 0) : x ^ 3 + y ^ 3 = 0 := by
  rw [cube_sum_rearrangement, h]
  ring

/-- Modular specialization over `ZMod n`. -/
theorem cube_sum_rearrangement_zmod (n : ℕ) (x y : ZMod n) :
    x ^ 3 + y ^ 3 = (x + y) ^ 3 - 3 * x * y * (x + y) :=
  cube_sum_rearrangement x y

end ECDLP.CubeSumRearrangement
