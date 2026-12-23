import Mathlib.Tactic

namespace ECDLP.R358J0

/-- Bézout identity for `p = 3m + 2`: `3(2m+1) - 2(p-1) = 1`. -/
theorem H1 (m : ℤ) :
    3 * (2 * m + 1) - 2 * ((3 * m + 2) - 1) = 1 := by
  ring

/-- Impossibility of the ordinary `j = 0` norm equation when `p = 3m + 2`. -/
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

/-- `ECDLP.R358J0.H3`: if `p = 3m + 1` satisfies the ordinary `j = 0`
norm equation `4p = t^2 + 3u^2`, then `t ≠ 0`. -/
theorem H3 (m t u : ℤ) (h : 4 * (3 * m + 1) = t ^ 2 + 3 * u ^ 2) :
    t ≠ 0 := by
  intro ht
  have h' : 4 * (3 * m + 1) = 3 * u ^ 2 := by
    simpa [ht] using h
  have h3 : ((4 * (3 * m + 1) : ℤ) : ZMod 3) =
      ((3 * u ^ 2 : ℤ) : ZMod 3) := by
    rw [h']
  push_cast at h3
  have h3z : (3 : ZMod 3) = 0 := by decide
  rw [h3z] at h3
  norm_num at h3
  have : (4 : ZMod 3) ≠ 0 := by decide
  exact this h3

/-- `ECDLP.R358J0.main`: packaged synthesis of the cube-bijection Bézout
identity, the `p = 2 mod 3` norm impossibility, and the `p = 1 mod 3`
nonzero-trace theorem. -/
theorem main (m t u : ℤ)
    (h : 4 * (3 * m + 1) = t ^ 2 + 3 * u ^ 2) :
    (3 * (2 * m + 1) - 2 * ((3 * m + 2) - 1) = 1) ∧
    (4 * (3 * m + 2) ≠ t ^ 2 + 3 * u ^ 2) ∧
    (t ≠ 0) := by
  exact ⟨H1 m, H2 m t u, H3 m t u h⟩

end ECDLP.R358J0
