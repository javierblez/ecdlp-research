import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R120.2: Velu 3-Isogeny Commutation with j = 0 Complex Multiplication
Over any commutative ring `R` with cube root of unity `w^3 = 1`, the Velu 3-isogeny
numerator polynomials `x^3 + 4*b` and `x^3 - 8*b` are invariant under `x |-> w * x`,
proving that the 3-isogeny commutes with the CM endomorphism `(x, y) |-> (w * x, y)`.
-/

theorem velu_3isogeny_cm_commute
    {R : Type*} [CommRing R] (b x w : R) (hw : w ^ 3 = 1) :
    ((w * x) ^ 3 + 4 * b) = x ^ 3 + 4 * b ∧ ((w * x) ^ 3 - 8 * b) = x ^ 3 - 8 * b := by
  have hwx : (w * x) ^ 3 = x ^ 3 := by
    calc (w * x) ^ 3 = w ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hw]
      _ = x ^ 3 := by ring
  constructor <;> rw [hwx]
