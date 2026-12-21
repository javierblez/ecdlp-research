import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R134_j0.2: Short Weierstrass j = 0 & Discriminant Reduction at a = 0
Over any commutative ring `R`, setting `a = 0` annihilates the `j`-invariant
numerator `1728 * (4 * a^3)` and simplifies `Delta = -16*(4*a^3 + 27*b^2)` to `-432*b^2`.
-/

theorem weierstrass_j_zero_when_a_zero {R : Type*} [CommRing R] (a b : R)
    (ha : a = 0) :
    1728 * (4 * a ^ 3) = 0 ∧ -16 * (4 * a ^ 3 + 27 * b ^ 2) = -432 * b ^ 2 := by
  rw [ha]
  exact ⟨by ring, by ring⟩
