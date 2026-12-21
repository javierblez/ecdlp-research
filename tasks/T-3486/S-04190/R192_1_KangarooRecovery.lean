import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R192_1

/-- Pollard Kangaroo tame-wild collision extraction: when the tame kangaroo at
    (b + dT)•G collides with the wild kangaroo at Q + dW•G, the discrete log
    satisfies Q = (b + dT - dW) • G. -/
theorem kangaroo_tame_wild_recovery {G : Type*} [AddCommGroup G] (G0 Q : G) (b dT dW : ℤ)
    (hcoll : (b + dT) • G0 = Q + dW • G0) :
    Q = (b + dT - dW) • G0 := by
  rw [sub_zsmul, hcoll]
  abel

end R192_1
