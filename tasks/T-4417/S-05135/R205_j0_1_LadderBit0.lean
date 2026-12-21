import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R205_j0_1

/-- Constant-time Montgomery ladder bit-0 step preserves the differential invariant:
    if Q - P = G0, then (P + Q) - (P + P) = G0 over any AddCommGroup. -/
theorem ladder_bit0_diff {G : Type*} [AddCommGroup G] (G0 P Q : G)
    (hdiff : Q - P = G0) : (P + Q) - (P + P) = G0 := by
  rw [← hdiff]
  abel

end R205_j0_1
