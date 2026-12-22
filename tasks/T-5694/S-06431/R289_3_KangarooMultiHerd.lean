import Mathlib.Tactic

namespace ECDLP.R289

/-- Parallel multi-herd Pollard Kangaroo collision with offsets `st, sw` recovers `Q = ((st + dt) - (sw + dw)) • P`. -/
theorem kangaroo_multi_herd {G : Type*} [AddCommGroup G]
    (P Q T W : G) (st dt sw dw : ℤ)
    (hT : T = (st + dt) • P) (hW : W = Q + (sw + dw) • P) (hTW : T = W) :
    ((st + dt) - (sw + dw)) • P = Q := by
  have h : (st + dt) • P = Q + (sw + dw) • P := hT.symm.trans (hTW.trans hW)
  rw [sub_zsmul]
  apply sub_eq_zero.mp
  calc (st + dt) • P + -((sw + dw) • P) - Q = (st + dt) • P - (Q + (sw + dw) • P) := by abel
    _ = 0 := sub_eq_zero.mpr h

end ECDLP.R289
