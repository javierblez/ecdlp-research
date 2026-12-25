import Mathlib.Tactic

/-!
# T-8979: Square of Pairwise Product Sum Identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) over any
commutative ring `R`, proving:

  `(x * y + y * z + z * x) ^ 2 = x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 + 2 * x * y * z * (x + y + z)`

together with its elementary-symmetric rearrangement, zero-sum specialization,
symmetry, degree-4 scaling, negation invariance, and `ZMod n` specialization.
No named elliptic curves and no ECDLP complexity or security claim.
-/

namespace PairwiseProductSumSquare

/-- Main identity over any commutative ring `R`:
`(x*y + y*z + z*x)^2 = x^2*y^2 + y^2*z^2 + z^2*x^2 + 2*x*y*z*(x + y + z)`. -/
theorem pairwise_product_sum_sq {R : Type*} [CommRing R] (x y z : R) :
    (x * y + y * z + z * x) ^ 2 =
      x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 + 2 * x * y * z * (x + y + z) := by
  ring

/-- Rearranged difference form expressing the sum of pairwise squares in terms
of elementary symmetric polynomials `e1 = x + y + z`, `e2 = xy + yz + zx`, `e3 = xyz`. -/
theorem pairwise_sq_sum_eq_e2_sq_sub_two_e1_e3 {R : Type*} [CommRing R] (x y z : R) :
    x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 =
      (x * y + y * z + z * x) ^ 2 - 2 * x * y * z * (x + y + z) := by
  ring

/-- Zero-sum specialization: when `x + y + z = 0`, the cross term vanishes. -/
theorem pairwise_product_sum_sq_of_sum_zero {R : Type*} [CommRing R] (x y z : R)
    (h : x + y + z = 0) :
    (x * y + y * z + z * x) ^ 2 =
      x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 := by
  rw [pairwise_product_sum_sq, h]
  ring

/-- Cyclic permutation invariance of the identity's left-hand side. -/
theorem pairwise_product_sum_sq_cyclic {R : Type*} [CommRing R] (x y z : R) :
    (x * y + y * z + z * x) ^ 2 = (y * z + z * x + x * y) ^ 2 := by
  ring

/-- Transposition invariance under swapping `x` and `y`. -/
theorem pairwise_product_sum_sq_swap_xy {R : Type*} [CommRing R] (x y z : R) :
    (x * y + y * z + z * x) ^ 2 = (y * x + x * z + z * y) ^ 2 := by
  ring

/-- Homogeneous degree-4 scaling under `(x, y, z) ↦ (t*x, t*y, t*z)`. -/
theorem pairwise_product_sum_sq_scale {R : Type*} [CommRing R] (t x y z : R) :
    ((t * x) * (t * y) + (t * y) * (t * z) + (t * z) * (t * x)) ^ 2 =
      t ^ 4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 + 2 * x * y * z * (x + y + z)) := by
  ring

/-- Simultaneous negation invariance `(x, y, z) ↦ (-x, -y, -z)`. -/
theorem pairwise_product_sum_sq_neg {R : Type*} [CommRing R] (x y z : R) :
    ((-x) * (-y) + (-y) * (-z) + (-z) * (-x)) ^ 2 =
      x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 + 2 * x * y * z * (x + y + z) := by
  ring

/-- Modular specialization over `ZMod n` for arbitrary modulus `n : ℕ`. -/
theorem pairwise_product_sum_sq_zmod (n : ℕ) (x y z : ZMod n) :
    (x * y + y * z + z * x) ^ 2 =
      x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 + 2 * x * y * z * (x + y + z) :=
  pairwise_product_sum_sq x y z

end PairwiseProductSumSquare
