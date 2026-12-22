import Mathlib.Tactic

namespace ECDLP.R330J0

/-- Split-relation elimination identity for Semaev `f_4`: `P1 + P2 + P3 + P4 = 0` implies `P1 + P2 = -(P3 + P4)`. -/
theorem j0_semaev_f4_split {G : Type*} [AddCommGroup G] (P1 P2 P3 P4 : G)
    (h : P1 + P2 + P3 + P4 = 0) : P1 + P2 = -(P3 + P4) := by
  rw [eq_neg_iff_add_eq_zero]
  simpa [add_assoc] using h

end ECDLP.R330J0
