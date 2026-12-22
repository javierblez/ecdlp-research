import Mathlib.Tactic

namespace ECDLP.R331J0

/-- At `d = 0` (Fermat cubic), the Hessian j-invariant numerator `(d*(d^3+8))^3 = 0` while `(d^3-1)^3 = -1 != 0`. -/
theorem j0_hessian_d0_smooth {R : Type*} [CommRing R] (d : R) (hd : d = 0) :
    (d * (d ^ 3 + 8)) ^ 3 = 0 ∧ (d ^ 3 - 1) ^ 3 = -1 := by
  subst hd
  constructor <;> ring

end ECDLP.R331J0
