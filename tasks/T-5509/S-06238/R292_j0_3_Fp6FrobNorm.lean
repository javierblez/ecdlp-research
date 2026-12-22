import Mathlib.Tactic

namespace ECDLP.R292J0

/-- Product of the three `F_{p^6}/F_{p^2}` Frobenius conjugates equals the cubic norm. -/
theorem j0_fp6_frob_norm {R : Type*} [CommRing R]
    (a0 a1 a2 v w xi : R)
    (hv : v ^ 3 = xi)
    (hw : w ^ 2 + w + 1 = 0) :
    (a0 + a1 * v + a2 * v ^ 2) *
    (a0 + w * a1 * v + w ^ 2 * a2 * v ^ 2) *
    (a0 + w ^ 2 * a1 * v + w * a2 * v ^ 2) =
      a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2 := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  calc (a0 + a1 * v + a2 * v ^ 2) *
       (a0 + w * a1 * v + w ^ 2 * a2 * v ^ 2) *
       (a0 + w ^ 2 * a1 * v + w * a2 * v ^ 2)
      = a0 ^ 3 + a1 ^ 3 * w ^ 3 * v ^ 3 + a2 ^ 3 * w ^ 3 * (v ^ 3) ^ 2
        - 3 * a0 * a1 * a2 * v ^ 3
        + (a0 ^ 2 * a1 * v + a0 ^ 2 * a2 * v ^ 2 + a0 * a1 ^ 2 * w * v ^ 2
           + a0 * a2 ^ 2 * w * v ^ 4 + a1 ^ 2 * a2 * w ^ 2 * v ^ 4
           + a1 * a2 ^ 2 * w ^ 2 * v ^ 5 + a0 * a1 * a2 * v ^ 3 * (w ^ 2 - w + 3)) * (w ^ 2 + w + 1) := by ring
    _ = a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2 := by
      rw [hw, hw3, hv]; ring

end ECDLP.R292J0
