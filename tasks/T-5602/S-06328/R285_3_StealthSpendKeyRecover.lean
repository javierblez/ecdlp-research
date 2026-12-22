import Mathlib.Tactic

namespace ECDLP.R285

/-- Exact reduction of stealth-address spend-key ECDLP to base spend-key ECDLP: `B = (p - c) • G0`. -/
theorem stealth_spend_reduce {G : Type*} [AddCommGroup G]
    (G0 B P : G) (p c : ℤ)
    (hP : P = B + c • G0) (hp : P = p • G0) :
    B = (p - c) • G0 := by
  have h : B + c • G0 = p • G0 := hP.symm.trans hp
  rw [sub_zsmul]
  apply sub_eq_zero.mp
  calc B - (p • G0 + -(c • G0)) = (B + c • G0) - p • G0 := by abel
    _ = 0 := sub_eq_zero.mpr h

end ECDLP.R285
