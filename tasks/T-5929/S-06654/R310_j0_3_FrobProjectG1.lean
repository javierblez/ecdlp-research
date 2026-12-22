import Mathlib.Tactic

namespace ECDLP.R310J0

/-- Frobenius projector `(pi_p - p)` annihilates `G_2` and projects `G_1 + G_2` onto `(1 - p) • G_1`. -/
theorem j0_frob_project_g1 {G : Type*} [AddCommGroup G]
    (P Q PhiP PhiQ : G) (p : ℤ)
    (hP : PhiP = P) (hQ : PhiQ = p • Q) :
    (PhiP + PhiQ) - p • (P + Q) = (1 - p) • P := by
  subst hP hQ
  rw [smul_add, sub_zsmul, one_zsmul]
  abel

end ECDLP.R310J0
