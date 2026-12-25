import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# T-8688: Three-variable cubic sign identity over commutative rings

Standalone Lean 4 + Mathlib formalization proving that for all `x, y, z` in
any commutative ring `R`,
  `(x + y + z) ^ 3 - (x + y - z) ^ 3 - (x - y + z) ^ 3 - (-x + y + z) ^ 3 = 24 * x * y * z`,
together with algebraic corollaries (sign-flip, diagonal, zero-factor,
integer divisibility by `24`, and `ZMod n` specialization).
-/

namespace ECDLP.T8688

/-- Alternating cubic sign sum of three variables in a commutative ring. -/
def cubicSignSum {R : Type*} [CommRing R] (x y z : R) : R :=
  (x + y + z) ^ 3 - (x + y - z) ^ 3 - (x - y + z) ^ 3 - (-x + y + z) ^ 3

/-- Main theorem (T-8688): over any commutative ring `R`,
`(x + y + z)^3 - (x + y - z)^3 - (x - y + z)^3 - (-x + y + z)^3 = 24 * x * y * z`. -/
theorem cubic_sign_identity {R : Type*} [CommRing R] (x y z : R) :
    (x + y + z) ^ 3 - (x + y - z) ^ 3 - (x - y + z) ^ 3 - (-x + y + z) ^ 3 =
      24 * x * y * z := by
  ring

/-- Equivalent form in terms of `cubicSignSum`. -/
theorem cubicSignSum_eq {R : Type*} [CommRing R] (x y z : R) :
    cubicSignSum x y z = 24 * x * y * z := by
  unfold cubicSignSum
  ring

/-- Symmetry of the alternating cubic sign sum under swapping `x` and `y`. -/
theorem cubicSignSum_swap_xy {R : Type*} [CommRing R] (x y z : R) :
    cubicSignSum y x z = cubicSignSum x y z := by
  unfold cubicSignSum
  ring

/-- Symmetry of the alternating cubic sign sum under cyclic permutation. -/
theorem cubicSignSum_cycle {R : Type*} [CommRing R] (x y z : R) :
    cubicSignSum y z x = cubicSignSum x y z := by
  unfold cubicSignSum
  ring

/-- Oddness under negating a single variable. -/
theorem cubicSignSum_neg_z {R : Type*} [CommRing R] (x y z : R) :
    cubicSignSum x y (-z) = -cubicSignSum x y z := by
  unfold cubicSignSum
  ring

/-- Oddness under negating all three variables simultaneously. -/
theorem cubicSignSum_neg_all {R : Type*} [CommRing R] (x y z : R) :
    cubicSignSum (-x) (-y) (-z) = -cubicSignSum x y z := by
  unfold cubicSignSum
  ring

/-- Diagonal specialization `x = y = z`: `(3x)^3 - 3x^3 = 24x^3`. -/
theorem cubic_sign_identity_diag {R : Type*} [CommRing R] (x : R) :
    (3 * x) ^ 3 - 3 * x ^ 3 = 24 * x ^ 3 := by
  ring

/-- Vanishing whenever any variable is zero. -/
theorem cubic_sign_identity_zero_factor {R : Type*} [CommRing R] (x y z : R)
    (h : x = 0 ∨ y = 0 ∨ z = 0) :
    cubicSignSum x y z = 0 := by
  rw [cubicSignSum_eq]
  rcases h with rfl | rfl | rfl <;> ring

/-- Over `ℤ`, the alternating cubic sign sum is always divisible by `24`. -/
theorem cubic_sign_dvd_24_int (x y z : ℤ) :
    (24 : ℤ) ∣ cubicSignSum x y z := by
  refine ⟨x * y * z, ?_⟩
  rw [cubicSignSum_eq]
  ring

/-- Modular specialization over `ZMod n` for any modulus `n : ℕ`. -/
theorem cubic_sign_identity_zmod (n : ℕ) (x y z : ZMod n) :
    (x + y + z) ^ 3 - (x + y - z) ^ 3 - (x - y + z) ^ 3 - (-x + y + z) ^ 3 =
      24 * x * y * z := by
  exact cubic_sign_identity x y z

end ECDLP.T8688
