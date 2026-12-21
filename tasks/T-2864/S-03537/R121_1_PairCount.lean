import Mathlib

namespace T0001_R121_1

/-- Shoup GGM unordered pair-count bound: `q * (q - 1) ≤ q ^ 2` for every `q : ℕ`,
and `2 * (q * (q - 1) / 2) = q * (q - 1)`. -/
theorem ggm_pair_count_bound (q : ℕ) :
    q * (q - 1) ≤ q ^ 2 ∧ 2 * (q * (q - 1) / 2) = q * (q - 1) := by
  constructor
  · rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  · have heven : 2 ∣ q * (q - 1) := by
      rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨k * (k + k - 1), ?_⟩; ring
      · refine ⟨(2 * k + 1) * k, ?_⟩; simp; ring
    exact Nat.mul_div_cancel' heven

end T0001_R121_1
