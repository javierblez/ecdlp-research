import Mathlib

namespace T0104_R111_3

/-- Blind Schnorr challenge-shift consistency in any `AddCommGroup`:
for any blinding offset `b`, `(e' + b) • Q = e' • Q + b • Q`. -/
theorem blind_schnorr_challenge_shift {G : Type*} [AddCommGroup G] (Q : G) (e' b : ℤ) :
    (e' + b) • Q = e' • Q + b • Q :=
  add_zsmul Q e' b

end T0104_R111_3
