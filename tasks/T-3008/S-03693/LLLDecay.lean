import Mathlib

namespace LLLDecay

theorem decay_of_step (n : ℕ → ℝ) (h : ∀ k, n k ≤ 2 * n (k + 1)) :
    ∀ k, n 0 ≤ 2 ^ k * n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc n 0 ≤ 2 ^ k * n k := ih
      _ ≤ 2 ^ k * (2 * n (k + 1)) := by
          apply mul_le_mul_of_nonneg_left (h k)
          positivity
      _ = 2 ^ (k + 1) * n (k + 1) := by ring

theorem lovasz_step (nk nk1 mu : ℝ) (hnk : 0 ≤ nk) (hmu : |mu| ≤ 1 / 2)
    (hl : (3 / 4 - mu ^ 2) * nk ≤ nk1) : nk ≤ 2 * nk1 := by
  have hm2 : mu ^ 2 ≤ 1 / 4 := by
    have h1 : mu ^ 2 = |mu| ^ 2 := (sq_abs mu).symm
    rw [h1]
    nlinarith [abs_nonneg mu]
  nlinarith [mul_nonneg hnk (sub_nonneg.mpr hm2)]

theorem lll_gram_schmidt_decay (n mu : ℕ → ℝ) (hpos : ∀ k, 0 ≤ n k)
    (hmu : ∀ k, |mu k| ≤ 1 / 2)
    (hl : ∀ k, (3 / 4 - mu k ^ 2) * n k ≤ n (k + 1)) :
    ∀ k, n 0 ≤ 2 ^ k * n k :=
  decay_of_step n (fun k => lovasz_step (n k) (n (k + 1)) (mu k) (hpos k) (hmu k) (hl k))

theorem lll_gram_schmidt_decay_pairs (n mu : ℕ → ℝ) (hpos : ∀ k, 0 ≤ n k)
    (hmu : ∀ k, |mu k| ≤ 1 / 2)
    (hl : ∀ k, (3 / 4 - mu k ^ 2) * n k ≤ n (k + 1)) :
    ∀ i j, i ≤ j → n i ≤ 2 ^ (j - i) * n j := by
  intro i j hij
  have key : ∀ d, n i ≤ 2 ^ d * n (i + d) := by
    have := lll_gram_schmidt_decay (fun k => n (i + k)) (fun k => mu (i + k))
      (fun k => hpos _) (fun k => hmu _)
      (fun k => by simpa [Nat.add_assoc, add_comm, add_left_comm] using hl (i + k))
    intro d
    simpa using this d
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  simpa using key d

end LLLDecay
