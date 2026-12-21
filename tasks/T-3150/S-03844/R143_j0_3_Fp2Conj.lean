import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R143_j0.3: F_{p^2} Frobenius Conjugate Norm Collapse
Over any commutative ring `R`, `(a + b*u) * (a - b*u)` has real part `a^2 + b^2`
and imaginary part `0`.
-/

theorem fp2_conjugate_product {R : Type*} [CommRing R] (a b : R) :
    (a * a - b * (-b) = a ^ 2 + b ^ 2) ∧ (a * (-b) + b * a = 0) := by
  exact ⟨by ring, by ring⟩
