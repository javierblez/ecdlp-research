import Mathlib.Tactic

namespace ECDLP.R303

/-- Additive shift random self-reducibility of ECDLP: solving `Q' = Q + r • G0` recovers `Q = (dp - r) • G0`. -/
theorem ecdlp_shift_rerandomize {G : Type*} [AddCommGroup G]
    (G0 Q Qp : G) (r dp : ℤ)
    (hQp : Qp = Q + r • G0) (hdp : dp • G0 = Qp) :
    (dp - r) • G0 = Q := by
  rw [sub_zsmul, hdp, hQp]
  abel

end ECDLP.R303
