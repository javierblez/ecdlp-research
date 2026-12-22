import Mathlib.Tactic

namespace Fp6KaratsubaCross

theorem fp6_karatsuba_cross {R : Type*} [CommRing R] (a1 a2 b1 b2 : R) :
    (a1 + a2) * (b1 + b2) - a1 * b1 - a2 * b2 = a1 * b2 + a2 * b1 := by
  ring

end Fp6KaratsubaCross
