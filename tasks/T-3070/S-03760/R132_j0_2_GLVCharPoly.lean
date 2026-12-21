import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R132_j0.2: Eisenstein Endomorphism Norm (a + b*lam)*(a + b*lam^2) = a^2 - a*b + b^2
Over any commutative ring `R` with `lam^2 + lam + 1 = 0`, the product of
`a + b*lam` with its Eisenstein conjugate `a + b*lam^2` equals `a^2 - a*b + b^2`.
-/

theorem eisenstein_endomorphism_norm {R : Type*} [CommRing R] (lam a b : R)
    (h : lam ^ 2 + lam + 1 = 0) :
    (a + b * lam) * (a + b * lam ^ 2) = a ^ 2 - a * b + b ^ 2 := by
  have hcube : lam ^ 3 = 1 := by
    calc lam ^ 3 = (lam - 1) * (lam ^ 2 + lam + 1) + 1 := by ring
      _ = (lam - 1) * 0 + 1 := by rw [h]
      _ = 1 := by ring
  calc (a + b * lam) * (a + b * lam ^ 2)
      = a ^ 2 + a * b * (lam ^ 2 + lam) + b ^ 2 * lam ^ 3 := by ring
    _ = a ^ 2 + a * b * (lam ^ 2 + lam) + b ^ 2 * 1 := by rw [hcube]
    _ = a ^ 2 - a * b + b ^ 2 + a * b * (lam ^ 2 + lam + 1) := by ring
    _ = a ^ 2 - a * b + b ^ 2 + a * b * 0 := by rw [h]
    _ = a ^ 2 - a * b + b ^ 2 := by ring
