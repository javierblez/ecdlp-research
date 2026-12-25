import Mathlib.Tactic

namespace ECDLP.QuarticProduct

/-- Core quartic product factorization over any commutative ring:
    `(x^2 + x*y + y^2) * (x^2 - x*y + y^2) = x^4 + x^2*y^2 + y^4`. -/
theorem quartic_product_factorization {R : Type*} [CommRing R] (x y : R) :
    (x ^ 2 + x * y + y ^ 2) * (x ^ 2 - x * y + y ^ 2) = x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4 := by
  ring

/-- Difference-of-squares view: `(x^2 + y^2)^2 - (x*y)^2 = x^4 + x^2*y^2 + y^4`. -/
theorem quartic_product_diff_squares {R : Type*} [CommRing R] (x y : R) :
    (x ^ 2 + y ^ 2) ^ 2 - (x * y) ^ 2 = x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4 := by
  ring

/-- Cyclotomic specialization `y = 1`: `(x^2 + x + 1) * (x^2 - x + 1) = x^4 + x^2 + 1`. -/
theorem quartic_product_one {R : Type*} [CommRing R] (x : R) :
    (x ^ 2 + x + 1) * (x ^ 2 - x + 1) = x ^ 4 + x ^ 2 + 1 := by
  ring

/-- Symmetry under swapping `x` and `y`. -/
theorem quartic_product_swap {R : Type*} [CommRing R] (x y : R) :
    (y ^ 2 + y * x + x ^ 2) * (y ^ 2 - y * x + x ^ 2) = x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4 := by
  ring

/-- Evenness under negating `x` or `y` (swaps the two quadratic factors). -/
theorem quartic_product_neg_left {R : Type*} [CommRing R] (x y : R) :
    ((-x) ^ 2 + (-x) * y + y ^ 2) * ((-x) ^ 2 - (-x) * y + y ^ 2) =
      x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4 := by
  ring

/-- Degree-4 homogeneity under scaling `(x, y) ↦ (c * x, c * y)`. -/
theorem quartic_product_scale {R : Type*} [CommRing R] (c x y : R) :
    ((c * x) ^ 2 + (c * x) * (c * y) + (c * y) ^ 2) *
      ((c * x) ^ 2 - (c * x) * (c * y) + (c * y) ^ 2) =
      c ^ 4 * (x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4) := by
  ring

/-- Divisibility by the positive-cross-term quadratic factor. -/
theorem quartic_product_dvd_add {R : Type*} [CommRing R] (x y : R) :
    (x ^ 2 + x * y + y ^ 2) ∣ (x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4) := by
  refine ⟨x ^ 2 - x * y + y ^ 2, ?_⟩
  exact (quartic_product_factorization x y).symm

/-- Divisibility by the negative-cross-term quadratic factor. -/
theorem quartic_product_dvd_sub {R : Type*} [CommRing R] (x y : R) :
    (x ^ 2 - x * y + y ^ 2) ∣ (x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4) := by
  refine ⟨x ^ 2 + x * y + y ^ 2, ?_⟩
  ring

/-- Explicit modular specialization over `ZMod n`. -/
theorem quartic_product_zmod (n : ℕ) (x y : ZMod n) :
    (x ^ 2 + x * y + y ^ 2) * (x ^ 2 - x * y + y ^ 2) = x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4 :=
  quartic_product_factorization x y

end ECDLP.QuarticProduct
