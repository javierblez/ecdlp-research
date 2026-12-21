import Mathlib.Tactic.Linarith

namespace R190_3

/-- ECDSA Hidden Number Problem (HNP) linear form equivalence:
    s1 * k = h1 + r * d implies k * s1 - r * d = h1 and |k * s1 - r * d - h1| = 0. -/
theorem ecdsa_hnp_linear_form (k d r h1 s1 : ℤ)
    (hsig : s1 * k = h1 + r * d) :
    k * s1 - r * d = h1 ∧ |k * s1 - r * d - h1| = 0 := by
  have h1' : k * s1 - r * d = h1 := by linarith
  refine ⟨h1', ?_⟩
  have h0 : k * s1 - r * d - h1 = 0 := by linarith
  rw [h0, abs_zero]

end R190_3
