import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R193_1

/-- Shanks BSGS collision equivalence: giant-step Q - i•(m•G) matches baby-step j•G
    if and only if Q = (i*m + j)•G. -/
theorem bsgs_collision_iff {G : Type*} [AddCommGroup G] (G0 Q : G) (i j m : ℤ) :
    Q - i • (m • G0) = j • G0 ↔ Q = (i * m + j) • G0 := by
  rw [add_zsmul, mul_zsmul]
  constructor
  · intro h
    calc Q = (Q - i • (m • G0)) + i • (m • G0) := by abel
      _ = j • G0 + i • (m • G0) := by rw [h]
      _ = i • (m • G0) + j • G0 := by abel
  · intro h
    rw [h]; abel

end R193_1
