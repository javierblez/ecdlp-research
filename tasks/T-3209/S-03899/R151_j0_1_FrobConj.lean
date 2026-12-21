import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R151_j0.1: F_{p^2} Frobenius Conjugation Homomorphism (u^2 + 1 = 0)
Over any commutative ring `R`, if `u^2 + 1 = 0`, then
`(a*c - b*d) - (a*d + b*c)*u = (a - b*u)*(c - d*u)`.
-/

theorem fp2_frobenius_conj_mul {R : Type*} [CommRing R] (a b c d u : R)
    (hu : u ^ 2 + 1 = 0) :
    (a * c - b * d) - (a * d + b * c) * u = (a - b * u) * (c - d * u) := by
  calc (a * c - b * d) - (a * d + b * c) * u
      = (a - b * u) * (c - d * u) - b * d * (u ^ 2 + 1) := by ring
    _ = (a - b * u) * (c - d * u) - b * d * 0 := by rw [hu]
    _ = (a - b * u) * (c - d * u) := by ring
