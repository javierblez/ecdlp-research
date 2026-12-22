import Mathlib.Tactic

namespace ECDLP.R270

/-- Related-key ECDLP reduction for additive key tweaks:
    if `Q' = Q + t • P` and `Q' = d' • P`, then `Q = (d' - t) • P`. -/
theorem related_key_ecdlp_reduce {G : Type*} [AddCommGroup G]
    (P Q Q' : G) (d' t : ℤ)
    (hqt : Q' = Q + t • P)
    (hqd : Q' = d' • P) :
    Q = (d' - t) • P := by
  have h1 : Q + t • P = d' • P := hqt.symm.trans hqd
  rw [sub_zsmul, ← h1]
  abel

end ECDLP.R270
