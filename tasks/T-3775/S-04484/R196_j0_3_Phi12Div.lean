import Mathlib.Tactic.Ring

namespace R196_j0_3

/-- Conjugation factor identity p^6 - 1 = (p^3 - 1) * (p^3 + 1). -/
theorem conjugation_factor_p6_sub_one (p : ℤ) :
    p ^ 6 - 1 = (p ^ 3 - 1) * (p ^ 3 + 1) := by
  ring

/-- BLS12 cyclotomic divisibility identity: if 3 * p = (u - 1)^2 * r + 3 * u
    where r = u^4 - u^2 + 1, then r divides 81 * (p^4 - p^2 + 1) = 81 * Phi_12(p). -/
theorem bls12_phi12_divisibility (u p r : ℤ)
    (hr : r = u ^ 4 - u ^ 2 + 1)
    (hp : 3 * p = (u - 1) ^ 2 * r + 3 * u) :
    r ∣ 81 * (p ^ 4 - p ^ 2 + 1) := by
  have h1 : 81 * (p ^ 4 - p ^ 2 + 1) = (3 * p) ^ 4 - 9 * (3 * p) ^ 2 + 81 := by ring
  rw [h1, hp]
  refine ⟨((u - 1) ^ 8 * r ^ 3 + 12 * u * (u - 1) ^ 6 * r ^ 2 +
           (54 * u ^ 2 - 9) * (u - 1) ^ 4 * r +
           (108 * u ^ 3 - 54 * u) * (u - 1) ^ 2 + 81), ?_⟩
  rw [hr]
  ring

end R196_j0_3
