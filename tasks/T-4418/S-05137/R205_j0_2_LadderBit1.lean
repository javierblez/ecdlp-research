import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R205_j0_2

/-- Constant-time Montgomery ladder bit-1 step preserves the differential invariant:
    if Q - P = G0, then (Q + Q) - (P + Q) = G0 over any AddCommGroup. -/
theorem ladder_bit1_diff {G : Type*} [AddCommGroup G] (G0 P Q : G)
    (hdiff : Q - P = G0) : (Q + Q) - (P + Q) = G0 := by
  rw [← hdiff]
  abel

end R205_j0_2
