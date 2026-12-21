import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R126.3: j = 0 CM Frobenius Discriminant t^2 - 4*p = -3*s^2
Over any commutative ring `R`, Cornacchia's norm equation `t^2 + 3 * s^2 = 4 * p`
implies the Frobenius discriminant identity `t^2 - 4 * p = -3 * s^2`.
-/

theorem frobenius_cm_discriminant_j0
    {R : Type*} [CommRing R] (p t s : R)
    (hcorn : t ^ 2 + 3 * s ^ 2 = 4 * p) :
    t ^ 2 - 4 * p = -3 * s ^ 2 := by
  calc t ^ 2 - 4 * p = t ^ 2 - (t ^ 2 + 3 * s ^ 2) := by rw [← hcorn]
    _ = -3 * s ^ 2 := by ring
