import Mathlib.Tactic

namespace ECDLP.R284

/-- Exact ECDLP reduction for Taproot tweaked keys: `Q = P + t • G0 = q • G0` implies `P = (q - t) • G0`. -/
theorem taproot_dlog_reduce {G : Type*} [AddCommGroup G]
    (P Q G0 : G) (q t : ℤ)
    (hQ : Q = P + t • G0) (hq : Q = q • G0) :
    P = (q - t) • G0 := by
  have h : P + t • G0 = q • G0 := hQ.symm.trans hq
  rw [sub_zsmul]
  apply sub_eq_zero.mp
  calc P - (q • G0 + -(t • G0)) = (P + t • G0) - q • G0 := by abel
    _ = 0 := sub_eq_zero.mpr h

end ECDLP.R284
