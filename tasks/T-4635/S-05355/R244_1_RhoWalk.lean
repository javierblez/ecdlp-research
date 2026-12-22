import Mathlib.Tactic

namespace PollardRhoWalkInv

theorem pollard_rho_walk_inv {G : Type*} [AddCommGroup G]
    (a b x : ℤ) (G0 : G) :
    a • G0 + b • (x • G0) = (a + b * x) • G0 := by
  rw [← mul_zsmul, ← add_zsmul]

end PollardRhoWalkInv
