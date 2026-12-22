import Mathlib.Tactic

namespace ECDLP.R289

/-- Pollard's Kangaroo tame-wild collision recovers `Q = (dt - dw) • P`. -/
theorem kangaroo_tame_wild {G : Type*} [AddCommGroup G]
    (P Q T W : G) (dt dw : ℤ)
    (hT : T = dt • P) (hW : W = Q + dw • P) (hTW : T = W) :
    (dt - dw) • P = Q := by
  have h : dt • P = Q + dw • P := hT.symm.trans (hTW.trans hW)
  rw [sub_zsmul]
  apply sub_eq_zero.mp
  calc dt • P + -(dw • P) - Q = dt • P - (Q + dw • P) := by abel
    _ = 0 := sub_eq_zero.mpr h

end ECDLP.R289
