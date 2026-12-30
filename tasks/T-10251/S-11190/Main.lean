import Mathlib

-- Zero-sorry Lean 4 proof of ECDLP.R1098.dichotomy.
--
-- Lemma: for prime r and natural N > 0 with r | N, one has either r = N or
-- r <= N / 2.
--
-- Proof sketch: if r = N we are done. Otherwise r is a proper divisor of N.
-- Since r is prime (r >= 2) and r | N with N > 0, we have N = r * k for some
-- integer k >= 2, hence 2 * r <= N, i.e. r <= N / 2.
--
-- (In the Hasse-bound setting N = p + 1 - t with |t| <= 2 * sqrt(p) and
-- p >= 2, one additionally has N > 0, so this lemma applies directly.)
namespace ECDLP.R1098

theorem dichotomy (r N : ℕ)
  (hr : Nat.Prime r)
  (hN_pos : 0 < N)
  (hdvd : r ∣ N)
  : r = N ∨ r ≤ N / 2 := by
  by_cases h : r = N
  · -- Case r = N: immediate.
    exact Or.inl h
  · -- Case r <> N: r is a proper divisor of N.
    obtain ⟨k, hk⟩ := hdvd
    -- Since r <> N and r | N with N > 0, the cofactor k satisfies k >= 2.
    have h₂ : k ≥ 2 := by
      by_contra h₂
      have h₃ : k ≤ 1 := by linarith
      have h₄ : k = 0 ∨ k = 1 := by omega
      cases h₄ with
      | inl h₄ =>
        -- k = 0 implies N = 0, contradicting hN_pos.
        rw [h₄] at hk
        norm_num at hk
        linarith
      | inr h₄ =>
        -- k = 1 implies N = r, contradicting r <> N.
        rw [h₄] at hk
        norm_num at hk
        have h₅ : r = N := by rw [hk] <;> rfl
        exact h h₅
    -- Since N = r * k and k >= 2, we have 2 * r <= N, hence r <= N / 2.
    have h₃ : r ≤ N / 2 := by
      have h₄ : 2 * r ≤ N := by
        rw [hk]
        nlinarith [h₂]
      -- N = 2 * (N / 2) + N % 2, and N % 2 < 2.
      have h₅ : N = 2 * (N / 2) + N % 2 := by
        have h₅₁ : 2 * (N / 2) + N % 2 = N := by apply Nat.div_add_mod
        rw [h₅₁]
      have h₆ : N % 2 < 2 := Nat.mod_lt N (by norm_num)
      -- If r > N / 2 then r >= N / 2 + 1, so 2 * r >= 2 * (N / 2) + 2 > N.
      by_contra h
      have h₇ : N / 2 + 1 ≤ r := by omega
      have h₈ : 2 * (N / 2 + 1) = 2 * (N / 2) + 2 := by ring
      have h₉ : 2 * r ≥ 2 * (N / 2) + 2 := by nlinarith [h₇, h₈]
      have h₁₀ : N < 2 * (N / 2) + 2 := by nlinarith [h₅, h₆]
      nlinarith [h₄, h₉, h₁₀]
    exact Or.inr h₃

end ECDLP.R1098
