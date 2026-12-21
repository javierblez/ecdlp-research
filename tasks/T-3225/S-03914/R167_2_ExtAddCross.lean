import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R167.2: HWCD 8M Extended Twisted Edwards Addition Cross-Term Identities
Over any commutative ring `R`,
`(Y1+X1)*(Y2+X2) - (Y1-X1)*(Y2-X2) = 2*(X1*Y2 + Y1*X2)` and
`(Y1+X1)*(Y2+X2) + (Y1-X1)*(Y2-X2) = 2*(Y1*Y2 + X1*X2)`.
-/

theorem hwcd_extended_add_cross {R : Type*} [CommRing R] (X1 Y1 X2 Y2 : R) :
    ((Y1 + X1) * (Y2 + X2) - (Y1 - X1) * (Y2 - X2) = 2 * (X1 * Y2 + Y1 * X2)) ∧
    ((Y1 + X1) * (Y2 + X2) + (Y1 - X1) * (Y2 - X2) = 2 * (Y1 * Y2 + X1 * X2)) := by
  constructor <;> ring
