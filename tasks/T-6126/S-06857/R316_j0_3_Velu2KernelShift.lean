import Mathlib.Tactic

namespace ECDLP.R316J0

/-- Exact kernel translation invariance `phi(P + T) = phi(P)` of the `j=0` Vélu 2-isogeny for `T = (r, 0)`. -/
theorem j0_velu2_kernel_shift {R : Type*} [CommRing R] (x xp r : R)
    (h : (x - r) * (xp - r) = 3 * r ^ 2) :
    (x ^ 2 - r * x + 3 * r ^ 2) * (xp - r) = (xp ^ 2 - r * xp + 3 * r ^ 2) * (x - r) := by
  linear_combination (x - xp) * h

end ECDLP.R316J0
