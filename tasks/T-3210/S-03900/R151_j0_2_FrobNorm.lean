import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R151_j0.2: F_{p^2} Frobenius Norm Multiplicativity
Over any commutative ring `R`,
`(a^2 + b^2) * (c^2 + d^2) = (a*c - b*d)^2 + (a*d + b*c)^2`.
-/

theorem fp2_frobenius_norm_mul {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring
