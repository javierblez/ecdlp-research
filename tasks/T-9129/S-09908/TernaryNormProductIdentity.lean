import Mathlib.Tactic

/-!
# T-9129: Ternary Norm Product Identity over Commutative Rings

Standalone Lean 4 + Mathlib formalization over arbitrary `[CommRing R]` proving
`(x^2 + y^2 + z^2 + x*y + y*z + z*x) * (x^2 + y^2 + z^2 - x*y - y*z - z*x) =
  x^4 + y^4 + z^4 + x^2*y^2 + y^2*z^2 + z^2*x^2 - 2*x*y*z*(x + y + z)`
together with elementary-symmetric form, sum-of-squares factorization, permutation
symmetry, and Eisenstein / zero-sum / diagonal specializations.

Pure algebraic ring identity; no named curves and no ECDLP security claim.
-/

namespace TernaryNormProduct

/-- Main identity for T-9129 over any commutative ring `R`. -/
theorem ternary_norm_product_identity {R : Type*} [CommRing R] (x y z : R) :
    (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) *
      (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) =
      x ^ 4 + y ^ 4 + z ^ 4 + x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 -
        2 * x * y * z * (x + y + z) := by
  ring

/-- Elementary symmetric polynomial form (`e1 = x+y+z`, `e2 = xy+yz+zx`). -/
theorem ternary_norm_product_elem_symm {R : Type*} [CommRing R] (x y z : R) :
    let e1 := x + y + z
    let e2 := x * y + y * z + z * x
    x ^ 4 + y ^ 4 + z ^ 4 + x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 -
        2 * x * y * z * (x + y + z) =
      e1 ^ 4 - 4 * e1 ^ 2 * e2 + 3 * e2 ^ 2 := by
  dsimp only
  ring

/-- Sum-of-squares form (showing `4 * RHS` is a product of two sums of three squares). -/
theorem ternary_norm_product_sos {R : Type*} [CommRing R] (x y z : R) :
    4 * (x ^ 4 + y ^ 4 + z ^ 4 + x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 -
          2 * x * y * z * (x + y + z)) =
      ((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2) *
        ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
  ring

/-- `S_3` permutation invariance in `(x, y, z)`. -/
theorem ternary_norm_product_perm_invariance {R : Type*} [CommRing R] (x y z : R) :
    let P : R → R → R → R := fun a b c =>
      (a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + c * a) *
        (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a)
    P x y z = P y x z ∧ P x y z = P x z y ∧ P x y z = P y z x := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Two-variable Eisenstein-norm specialization (`z = 0`). -/
theorem ternary_norm_product_eisenstein_spec {R : Type*} [CommRing R] (x y : R) :
    (x ^ 2 + x * y + y ^ 2) * (x ^ 2 - x * y + y ^ 2) =
      x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4 := by
  have h := ternary_norm_product_identity x y (0 : R)
  linear_combination h

/-- Zero-sum specialization (`x + y + z = 0`): reduces to `3 * (x^2 + x*y + y^2)^2`. -/
theorem ternary_norm_product_zero_sum_spec {R : Type*} [CommRing R] (x y z : R)
    (hsum : x + y + z = 0) :
    (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) *
      (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) =
      3 * (x ^ 2 + x * y + y ^ 2) ^ 2 := by
  have hz : z = -(x + y) := by linear_combination hsum
  rw [hz]
  ring

/-- Diagonal specialization (`x = y = z`): vanishes identically since `x^2+y^2+z^2-xy-yz-zx = 0`. -/
theorem ternary_norm_product_diagonal_spec {R : Type*} [CommRing R] (x : R) :
    x ^ 4 + x ^ 4 + x ^ 4 + x ^ 2 * x ^ 2 + x ^ 2 * x ^ 2 + x ^ 2 * x ^ 2 -
      2 * x * x * x * (x + x + x) = 0 := by
  have h := ternary_norm_product_identity x x x
  linear_combination -h

end TernaryNormProduct
