import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R143_j0.2: F_{p^2} 3-Multiplication Karatsuba Formula
Over any commutative ring `R`, `(a + b) * (c + d) - a * c - b * d = a * d + b * c`.
-/

theorem fp2_karatsuba_mul {R : Type*} [CommRing R] (a b c d : R) :
    (a + b) * (c + d) - a * c - b * d = a * d + b * c := by
  ring
