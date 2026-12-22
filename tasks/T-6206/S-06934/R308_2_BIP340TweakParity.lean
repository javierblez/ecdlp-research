import Mathlib.Tactic

namespace ECDLP.R308

/-- BIP-341 Taproot odd-`y` tweaked key secret-key negation rule `(-d - t) • G0 = -(P + t • G0)`. -/
theorem bip340_tweak_parity {G : Type*} [AddCommGroup G]
    (G0 P Q : G) (d t : ℤ)
    (hP : P = d • G0) (hQ : Q = P + t • G0) :
    (-d - t) • G0 = -Q := by
  subst hP hQ
  rw [← add_zsmul, ← neg_zsmul]
  congr 1; ring

end ECDLP.R308
