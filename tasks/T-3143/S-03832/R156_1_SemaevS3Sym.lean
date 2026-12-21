import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R156.1: Full S_3 Permutation Symmetry of General Short-Weierstrass Semaev f_3
Over any commutative ring `R`, `f_3(x1, x2, x3)` is invariant under swapping
`(x1, x2)` and `(x2, x3)`, hence under all of `S_3`.
-/

def semaevF3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_s3_symmetry {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    semaevF3 a b x1 x2 x3 = semaevF3 a b x2 x1 x3 ∧
    semaevF3 a b x1 x2 x3 = semaevF3 a b x1 x3 x2 := by
  unfold semaevF3
  exact ⟨by ring, by ring⟩
