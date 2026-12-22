import Mathlib.Tactic

namespace ECDLP.R310J0

/-- Frobenius projector `(pi_p - 1)` annihilates `G_1` and projects `G_1 + G_2` onto `(p - 1) • G_2`. -/
theorem j0_frob_project_g2 {G : Type*} [AddCommGroup G]
    (P Q PhiP PhiQ : G) (p : ℤ)
    (hP : PhiP = P) (hQ : PhiQ = p • Q) :
    (PhiP + PhiQ) - (P + Q) = (p - 1) • Q := by
  subst hP hQ
  rw [sub_zsmul, one_zsmul]
  abel

end ECDLP.R310J0
