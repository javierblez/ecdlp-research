import Mathlib.Tactic

namespace ECDLP.R358J0

/-- `ECDLP.R358J0.H2`: for `p = 3m + 2`, the norm equation
`4p = t² + 3u²` has no integer solutions, because `4p ≡ 2 (mod 3)`
while `t² + 3u² ≡ t² (mod 3) ∈ {0,1}`. -/
theorem H2 (m t u : ℤ) :
    4 * (3 * m + 2) ≠ t ^ 2 + 3 * u ^ 2 := by
  intro h
  have h3 : ((4 * (3 * m + 2) : ℤ) : ZMod 3) =
      ((t ^ 2 + 3 * u ^ 2 : ℤ) : ZMod 3) := by
    rw [h]
  push_cast at h3
  have h3z : (3 : ZMod 3) = 0 := by decide
  rw [h3z] at h3
  norm_num at h3
  have hsq : ∀ a : ZMod 3, a ^ 2 = 0 ∨ a ^ 2 = 1 := by decide
  rcases hsq (t : ZMod 3) with h0 | h1
  · rw [h0] at h3
    have : (8 : ZMod 3) ≠ 0 := by decide
    exact this h3
  · rw [h1] at h3
    have : (8 : ZMod 3) ≠ 1 := by decide
    exact this h3

end ECDLP.R358J0
