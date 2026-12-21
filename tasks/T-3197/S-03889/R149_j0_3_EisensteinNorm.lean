import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R149_j0.3: Eisenstein CM Norm Identity on j=0 Endomorphism Ring
Over any commutative ring `R`, if `lam^2 + lam + 1 = 0`, then
`(u + v * lam) * (u + v * (-1 - lam)) = u^2 - u*v + v^2`.
-/

theorem eisenstein_cm_norm_identity {R : Type*} [CommRing R] (u v lam : R)
    (hlam : lam ^ 2 + lam + 1 = 0) :
    (u + v * lam) * (u + v * (-1 - lam)) = u ^ 2 - u * v + v ^ 2 := by
  calc (u + v * lam) * (u + v * (-1 - lam))
      = (u ^ 2 - u * v + v ^ 2) - v ^ 2 * (lam ^ 2 + lam + 1) := by ring
    _ = (u ^ 2 - u * v + v ^ 2) - v ^ 2 * 0 := by rw [hlam]
    _ = u ^ 2 - u * v + v ^ 2 := by ring
