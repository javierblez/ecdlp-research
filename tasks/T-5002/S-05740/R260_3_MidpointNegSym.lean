import Mathlib.Tactic

namespace ECDLP.R260

/-- Midpoint centering and negation-map symmetry for interval ECDLP:
    with `Q' = delta • P` and `delta = w_half + s`, setting `Q_mid = Q' - w_half • P`
    gives `Q_mid = s • P` and `-Q_mid = (-s) • P`. -/
theorem kangaroo_midpoint_neg_sym {G : Type*} [AddCommGroup G]
    (P Q' Q_mid : G) (delta w_half s : ℤ)
    (hQ' : Q' = delta • P)
    (hd : delta = w_half + s)
    (hmid : Q_mid = Q' - w_half • P) :
    (Q_mid = s • P) ∧ (-Q_mid = (-s) • P) := by
  have hm : Q_mid = s • P := by
    rw [hmid, hQ', hd, add_zsmul, add_sub_cancel_left]
  refine ⟨hm, ?_⟩
  rw [hm, neg_zsmul]

end ECDLP.R260
