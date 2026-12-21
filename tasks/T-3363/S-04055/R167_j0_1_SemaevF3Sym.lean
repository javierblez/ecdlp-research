import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R167_j0.1: Semaev f_3 Polynomial S_3 Symmetry on j=0 Curves
Proves over any `CommRing R` that the `j=0` (`y^2 = x^3 + B`) Semaev 3rd
summation polynomial `f_3(x1, x2, x3)` is invariant under adjacent transpositions
`(x1 ↔ x2)` and `(x2 ↔ x3)`, generating full `S_3` symmetry.
-/

def semaevF3 {R : Type*} [CommRing R] (B x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * (x1 * x2) * x3 + (x1 * x2) ^ 2 -
    4 * B * (x1 + x2 + x3)

theorem semaev_f3_s3_symm {R : Type*} [CommRing R] (B x1 x2 x3 : R) :
    semaevF3 B x1 x2 x3 = semaevF3 B x2 x1 x3 ∧
    semaevF3 B x1 x2 x3 = semaevF3 B x1 x3 x2 := by
  unfold semaevF3
  constructor <;> ring
