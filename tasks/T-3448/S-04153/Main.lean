import Mathlib

theorem ggm_pair_count_bound (q : ℕ) :
    q * (q - 1) ≤ q * q ∧
    2 * Nat.choose q 2 = q * (q - 1) := by
  constructor
  · exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  · rw [Nat.choose_two_right]
    have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    have hdiv : 2 ∣ q * (q - 1) := by
      rcases hmod with h0 | h1
      · have hq : q = 2 * (q / 2) := by omega
        refine ⟨(q / 2) * (q - 1), ?_⟩
        calc
          q * (q - 1) = (2 * (q / 2)) * (q - 1) :=
            congrArg (fun x : ℕ => x * (q - 1)) hq
          _ = 2 * ((q / 2) * (q - 1)) := by ring
      · have hsub : q - 1 = 2 * (q / 2) := by omega
        refine ⟨q * (q / 2), ?_⟩
        rw [hsub]
        ring
    rcases hdiv with ⟨k, hk⟩
    rw [hk]
    omega
