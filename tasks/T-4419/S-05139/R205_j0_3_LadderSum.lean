import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R205_j0_3

/-- Montgomery ladder scalar-state sum invariant over any AddCommGroup:
    if P = k•G0 and Q = (k+1)•G0, then P + Q = (2*k + 1)•G0. -/
theorem ladder_state_sum {G : Type*} [AddCommGroup G] (G0 P Q : G) (k : ℤ)
    (hP : P = k • G0) (hQ : Q = (k + 1) • G0) :
    P + Q = (2 * k + 1) • G0 := by
  have hk : k + (k + 1) = 2 * k + 1 := by ring
  rw [hP, hQ, ← add_zsmul, hk]

end R205_j0_3
