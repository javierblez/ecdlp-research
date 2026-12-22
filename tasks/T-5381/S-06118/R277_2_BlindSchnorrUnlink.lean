import Mathlib.Tactic

namespace ECDLP.R277

/-- Blind Schnorr unlinkability shift identity:
    `(s + a) • P - (c - b) • Q = (s • P - c • Q) + a • P + b • Q`. -/
theorem blind_schnorr_unlink_shift {G : Type*} [AddCommGroup G]
    (P Q : G) (a b c s : ℤ) :
    (s + a) • P - (c - b) • Q = (s • P - c • Q) + a • P + b • Q := by
  rw [add_zsmul, sub_zsmul]
  abel

end ECDLP.R277
