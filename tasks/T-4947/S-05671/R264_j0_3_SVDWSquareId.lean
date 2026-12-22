import Mathlib.Tactic

namespace ECDLP.R264J0

/-- Fouque-Tibouchi (2012) j=0 hash-to-curve exact square identity:
    given `s^2 = -3`, `w*(1 + b + t^2) = s*t`, and `z = s - 2*w*t`,
    the parameter `t` cancels identically from `1 - z^2 = 4*(1 + w^2*(1 + b))`,
    and `(1 - z^2)^3 - 16*b*(1 + 3*z^2) + 64*b^2 = 64*(1 + b)^2*((w^2 + 1)^3 + b*w^6)`. -/
theorem svdw_j0_exact_square_identity {R : Type*} [CommRing R]
    (s w t z b : R)
    (hs2 : s ^ 2 = -3)
    (hw : w * (1 + b + t ^ 2) = s * t)
    (hz : z = s - 2 * w * t) :
    ((1 - z ^ 2 = 4 * (1 + w ^ 2 * (1 + b))) ∧
    ((1 - z ^ 2) ^ 3 - 16 * b * (1 + 3 * z ^ 2) + 64 * b ^ 2 =
      64 * (1 + b) ^ 2 * ((w ^ 2 + 1) ^ 3 + b * w ^ 6))) := by
  have h1z : 1 - z ^ 2 = 4 * (1 + w ^ 2 * (1 + b)) := by
    rw [hz]
    linear_combination -hs2 - 4 * w * hw
  refine ⟨h1z, ?_⟩
  have h13z : 1 + 3 * z ^ 2 = 4 - 3 * (1 - z ^ 2) := by ring
  rw [h13z, h1z]
  ring

end ECDLP.R264J0
