import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.TwoSquareProduct

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Brahmagupta-Fibonacci two-square product identity (minus/plus sign variant):
`(a^2 + b^2) * (c^2 + d^2) = (a*c - b*d)^2 + (a*d + b*c)^2` over any commutative ring `R`. -/
theorem two_square_product_sub_add (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

/-- Brahmagupta-Fibonacci two-square product identity (plus/minus sign variant):
`(a^2 + b^2) * (c^2 + d^2) = (a*c + b*d)^2 + (a*d - b*c)^2` over any commutative ring `R`. -/
theorem two_square_product_add_sub (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by
  ring

/-- Equality between the two sign-variant sum-of-squares representations. -/
theorem two_square_sign_variants_eq (a b c d : R) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 =
      (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by
  ring

/-- Generalized Brahmagupta identity with parameter `k` (minus/plus variant):
`(a^2 + k*b^2) * (c^2 + k*d^2) = (a*c - k*b*d)^2 + k*(a*d + b*c)^2`. -/
theorem generalized_brahmagupta_sub_add (k a b c d : R) :
    (a ^ 2 + k * b ^ 2) * (c ^ 2 + k * d ^ 2) =
      (a * c - k * b * d) ^ 2 + k * (a * d + b * c) ^ 2 := by
  ring

/-- Generalized Brahmagupta identity with parameter `k` (plus/minus variant):
`(a^2 + k*b^2) * (c^2 + k*d^2) = (a*c + k*b*d)^2 + k*(a*d - b*c)^2`. -/
theorem generalized_brahmagupta_add_sub (k a b c d : R) :
    (a ^ 2 + k * b ^ 2) * (c ^ 2 + k * d ^ 2) =
      (a * c + k * b * d) ^ 2 + k * (a * d - b * c) ^ 2 := by
  ring

/-- Pythagorean square specialization `(a^2 + b^2)^2 = (a^2 - b^2)^2 + (2*a*b)^2`. -/
theorem two_square_self_square (a b : R) :
    (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 := by
  ring

/-- Closure of sums of two squares under multiplication in any commutative ring. -/
theorem is_sum_two_squares_mul {x y : R}
    (hx : ∃ a b : R, x = a ^ 2 + b ^ 2)
    (hy : ∃ c d : R, y = c ^ 2 + d ^ 2) :
    ∃ u v : R, x * y = u ^ 2 + v ^ 2 := by
  rcases hx with ⟨a, b, rfl⟩
  rcases hy with ⟨c, d, rfl⟩
  exact ⟨a * c - b * d, a * d + b * c, two_square_product_sub_add a b c d⟩

/-- Degree-4 homogeneity under simultaneous scaling `(a, b, c, d) ↦ (s*a, s*b, t*c, t*d)`. -/
theorem two_square_product_scale (s t a b c d : R) :
    ((s * a) ^ 2 + (s * b) ^ 2) * ((t * c) ^ 2 + (t * d) ^ 2) =
      (s * t) ^ 2 * ((a * c - b * d) ^ 2 + (a * d + b * c) ^ 2) := by
  ring

end CommRingIdentities

/-- Specializations to modular arithmetic rings `ZMod m`. -/
theorem two_square_product_sub_add_zmod (m : ℕ) (a b c d : ZMod m) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 :=
  two_square_product_sub_add a b c d

theorem two_square_product_add_sub_zmod (m : ℕ) (a b c d : ZMod m) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 :=
  two_square_product_add_sub a b c d

end ECDLP.TwoSquareProduct
