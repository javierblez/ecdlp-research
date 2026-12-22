import Mathlib.Tactic

namespace MontgomeryREDCProd

theorem montgomery_prod_inv {R : Type*} [CommRing R] (Rad Rinv a b : R) :
    (a * Rad) * (b * Rad) * Rinv =
    (a * b) * Rad + (a * b * Rad) * (Rad * Rinv - 1) := by
  ring

end MontgomeryREDCProd
