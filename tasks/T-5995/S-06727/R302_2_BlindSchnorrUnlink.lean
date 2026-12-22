import Mathlib.Tactic

namespace ECDLP.R302

/-- Blind Schnorr blinding-factor bijection `(a, b)` linking signer view `(R, s')` and unblinded `(R', s)`. -/
theorem blind_schnorr_unlink {G : Type*} [AddCommGroup G]
    (G0 Y R Rp : G) (a b sp s : ℤ)
    (hRp : Rp = R + a • G0 + b • Y) (hs : s = sp + a) :
    (a • G0 + b • Y = Rp - R) ∧ (s - sp = a) := by
  subst hRp hs
  constructor
  · abel
  · ring

end ECDLP.R302
