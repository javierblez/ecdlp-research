import Mathlib.Tactic

namespace ECDLP.R264

/-- Schnorr forking special-soundness equation:
    two accepting transcripts `(R, e1, s1)` and `(R, e2, s2)` sharing commitment `R`
    satisfy `(s1 - s2) • P = (e1 - e2) • Q`. -/
theorem schnorr_fork_diff {G : Type*} [AddCommGroup G]
    (P Q R : G) (e1 e2 s1 s2 : ℤ)
    (h1 : s1 • P = R + e1 • Q)
    (h2 : s2 • P = R + e2 • Q) :
    (s1 - s2) • P = (e1 - e2) • Q := by
  rw [sub_zsmul, sub_zsmul, h1, h2]
  abel

end ECDLP.R264
