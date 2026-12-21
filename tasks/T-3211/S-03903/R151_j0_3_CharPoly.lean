import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R151_j0.3: F_{p^2} Quadratic Frobenius Characteristic Polynomial
Over any commutative ring `R`, if `u^2 + 1 = 0`, then
`(a + b*u)^2 - 2*a*(a + b*u) + (a^2 + b^2) = 0`.
-/

theorem fp2_frobenius_charpoly {R : Type*} [CommRing R] (a b u : R)
    (hu : u ^ 2 + 1 = 0) :
    (a + b * u) ^ 2 - 2 * a * (a + b * u) + (a ^ 2 + b ^ 2) = 0 := by
  calc (a + b * u) ^ 2 - 2 * a * (a + b * u) + (a ^ 2 + b ^ 2)
      = b ^ 2 * (u ^ 2 + 1) := by ring
    _ = b ^ 2 * 0 := by rw [hu]
    _ = 0 := by ring
