namespace ECDLP.R1119

theorem cubic_amgm (S T : ℕ) : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := by
  have h_main : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := by
    classical
    by_cases h : T ≥ 2 * S
    · -- Case 1: T ≥ 2S
      have h₁ : T ≥ 2 * S := h
      have h₂ : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := by
        have h₃ : 4 * (S + T) ^ 3 = 4 * S ^ 3 + 12 * S ^ 2 * T + 12 * S * T ^ 2 + 4 * T ^ 3 := by
          have h₄ : (S + T) ^ 2 = S ^ 2 + 2 * S * T + T ^ 2 := by
            ring_nf at * <;>
            (try omega) <;>
            (try nlinarith)
          have h₅ : (S + T) ^ 3 = (S + T) ^ 2 * (S + T) := by
            ring_nf at * <;>
            (try omega) <;>
            (try nlinarith)
          calc
            4 * (S + T) ^ 3 = 4 * ((S + T) ^ 2 * (S + T)) := by rw [h₅]
            _ = 4 * ((S ^ 2 + 2 * S * T + T ^ 2) * (S + T)) := by rw [h₄]
            _ = 4 * S ^ 3 + 12 * S ^ 2 * T + 12 * S * T ^ 2 + 4 * T ^ 3 := by
              ring_nf at * <;>
              (try omega) <;>
              (try nlinarith)
        have h₄ : 4 * S ^ 3 + 12 * S ^ 2 * T + 12 * S * T ^ 2 + 4 * T ^ 3 ≥ 27 * S * T ^ 2 := by
          have h₅ : T ≥ 2 * S := h₁
          have h₆ : 4 * T ^ 3 ≥ 4 * (2 * S) ^ 3 := by
            have h₇ : T ≥ 2 * S := h₅
            have h₈ : T ^ 3 ≥ (2 * S) ^ 3 := by
              exact pow_le_pow_of_le_left h₇ 3
            have h₉ : 4 * T ^ 3 ≥ 4 * (2 * S) ^ 3 := by
              exact Nat.mul_le_mul_left 4 h₈
            exact h₉
          have h₇ : 4 * (2 * S) ^ 3 = 32 * S ^ 3 := by
            ring_nf at * <;>
            (try omega) <;>
            (try nlinarith)
          have h₈ : 4 * T ^ 3 ≥ 32 * S ^ 3 := by
            calc
              4 * T ^ 3 ≥ 4 * (2 * S) ^ 3 := h₆
              _ = 32 * S ^ 3 := by rw [h₇]
          have h₉ : 12 * S ^ 2 * T ≥ 12 * S ^ 2 * (2 * S) := by
            have h₁₀ : T ≥ 2 * S := h₅
            have h₁₁ : 12 * S ^ 2 * T ≥ 12 * S ^ 2 * (2 * S) := by
              exact Nat.mul_le_mul_left (12 * S ^ 2) h₁₀
            exact h₁₁
          have h₁₀ : 12 * S ^ 2 * (2 * S) = 24 * S ^ 3 := by
            ring_nf at * <;>
            (try omega) <;>
            (try nlinarith)
          have h₁₁ : 12 * S ^ 2 * T ≥ 24 * S ^ 3 := by
            calc
              12 * S ^ 2 * T ≥ 12 * S ^ 2 * (2 * S) := h₉
              _ = 24 * S ^ 3 := by rw [h₁₀]
          have h₁₂ : 4 * S ^ 3 ≥ 0 := by positivity
          have h₁₃ : 4 * T ^ 3 + 4 * S ^ 3 + 12 * S ^ 2 * T ≥ 15 * S * T ^ 2 := by
            by_cases h₁₄ : T = 2 * S
            · -- T = 2S
              have h₁₅ : T = 2 * S := h₁₄
              have h₁₆ : 4 * T ^ 3 + 4 * S ^ 3 + 12 * S ^ 2 * T ≥ 15 * S * T ^ 2 := by
                rw [h₁₅]
                ring_nf at * <;>
                (try omega) <;>
                (try nlinarith)
              exact h₁₆
            · -- T > 2S
              have h₁₅ : T > 2 * S := by omega
              have h₁₆ : T ≥ 2 * S + 1 := by omega
              have h₁₇ : 4 * T ^ 3 + 4 * S ^ 3 + 12 * S ^ 2 * T ≥ 15 * S * T ^ 2 := by
                have h₁₈ : ∀ n : ℕ, n ≥ 2 * S → 4 * n ^ 3 + 4 * S ^ 3 + 12 * S ^ 2 * n ≥ 15 * S * n ^ 2 := by
                  intro n hn
                  induction' hn with n hn IH
                  · -- Base case: n = 2S
                    ring_nf at * <;>
                    (try omega) <;>
                    (try nlinarith)
                  · -- Inductive step
                    simp [pow_succ, Nat.mul_add, Nat.add_mul] at IH ⊢
                    <;>
                    ring_nf at IH ⊢ <;>
                    (try omega) <;>
                    (try nlinarith)
                have h₁₉ : T ≥ 2 * S := h₅
                have h₂₀ : 4 * T ^ 3 + 4 * S ^ 3 + 12 * S ^ 2 * T ≥ 15 * S * T ^ 2 := h₁₈ T h₁₉
                exact h₂₀
              exact h₁₇
          have h₁₄ : 4 * T ^ 3 + 12 * S * T ^ 2 ≥ 27 * S * T ^ 2 := by
            have h₁₅ : 4 * T ^ 3 + 4 * S ^ 3 + 12 * S ^ 2 * T ≥ 15 * S * T ^ 2 := h₁₃
            have h₁₆ : 4 * T ^ 3 + 12 * S * T ^ 2 ≥ 27 * S * T ^ 2 - 4 * S ^ 3 - 12 * S ^ 2 * T := by
              omega
            have h₁₇ : 27 * S * T ^ 2 - 4 * S ^ 3 - 12 * S ^ 2 * T ≤ 27 * S * T ^ 2 := by
              have h₁₈ : 4 * S ^ 3 + 12 * S ^ 2 * T ≥ 0 := by positivity
              omega
            have h₁₈ : 4 * T ^ 3 + 12 * S * T ^ 2 ≥ 27 * S * T ^ 2 := by
              by_cases h₁₉ : 27 * S * T ^ 2 ≤ 4 * S ^ 3 + 12 * S ^ 2 * T
              · have h₂₀ : 27 * S * T ^ 2 - 4 * S ^ 3 - 12 * S ^ 2 * T = 0 := by
                  have h₂₁ : 27 * S * T ^ 2 ≤ 4 * S ^ 3 + 12 * S ^ 2 * T := h₁₉
                  omega
                have h₂₁ : 4 * T ^ 3 + 12 * S * T ^ 2 ≥ 0 := by positivity
                omega
              · have h₂₀ : 27 * S * T ^ 2 > 4 * S ^ 3 + 12 * S ^ 2 * T := by omega
                have h₂₁ : 27 * S * T ^ 2 - 4 * S ^ 3 - 12 * S ^ 2 * T > 0 := by omega
                have h₂₂ : 4 * T ^ 3 + 12 * S * T ^ 2 ≥ 27 * S * T ^ 2 := by
                  omega
                omega
            exact h₁₈
          omega
        omega
      exact h₂
    · -- Case 2: T < 2S
      have h₁ : T < 2 * S := by omega
      have h₂ : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := by
        have h₃ : T < 2 * S := h₁
        have h₄ : T ≤ 2 * S := by omega
        have h₅ : 4 * (S + T) ^ 3 = 4 * S ^ 3 + 12 * S ^ 2 * T + 12 * S * T ^ 2 + 4 * T ^ 3 := by
          have h₆ : (S + T) ^ 2 = S ^ 2 + 2 * S * T + T ^ 2 := by
            ring_nf at * <;>
            (try omega) <;>
            (try nlinarith)
          have h₇ : (S + T) ^ 3 = (S + T) ^ 2 * (S + T) := by
            ring_nf at * <;>
            (try omega) <;>
            (try nlinarith)
          calc
            4 * (S + T) ^ 3 = 4 * ((S + T) ^ 2 * (S + T)) := by rw [h₇]
            _ = 4 * ((S ^ 2 + 2 * S * T + T ^ 2) * (S + T)) := by rw [h₆]
            _ = 4 * S ^ 3 + 12 * S ^ 2 * T + 12 * S * T ^ 2 + 4 * T ^ 3 := by
              ring_nf at * <;>
              (try omega) <;>
              (try nlinarith)
        have h₆ : 27 * S * T ^ 2 + (2 * S - T) ^ 2 * (4 * S + T) = 4 * S ^ 3 + 12 * S ^ 2 * T + 12 * S * T ^ 2 + 4 * T ^ 3 := by
          have h₇ : T ≤ 2 * S := by omega
          have h₈ : (2 * S - T) ^ 2 * (4 * S + T) = 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 + 4 * S ^ 2 * T - 4 * S * T ^ 2 + T ^ 3 := by
            have h₉ : T ≤ 2 * S := by omega
            have h₁₀ : 4 * S ^ 2 ≥ 4 * S * T := by
              have h₁₁ : S ≥ T := by omega
              have h₁₂ : 4 * S ^ 2 ≥ 4 * S * T := by
                have h₁₃ : S ^ 2 ≥ S * T := by nlinarith
                nlinarith
              exact h₁₂
            have h₁₁ : (2 * S - T) ^ 2 * (4 * S + T) = 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 + 4 * S ^ 2 * T - 4 * S * T ^ 2 + T ^ 3 := by
              have h₁₂ : 4 * S ^ 2 - 4 * S * T + T ^ 2 = 4 * S ^ 2 - 4 * S * T + T ^ 2 := by rfl
              have h₁₃ : (4 * S ^ 2 - 4 * S * T + T ^ 2) * (4 * S + T) = (4 * S ^ 2 - 4 * S * T) * (4 * S + T) + T ^ 2 * (4 * S + T) := by
                have h₁₄ : 4 * S ^ 2 - 4 * S * T + T ^ 2 = (4 * S ^ 2 - 4 * S * T) + T ^ 2 := by
                  have h₁₅ : 4 * S ^ 2 ≥ 4 * S * T := h₁₀
                  omega
                rw [h₁₄]
                <;> ring_nf at * <;>
                (try omega) <;>
                (try nlinarith)
              have h₁₄ : (4 * S ^ 2 - 4 * S * T) * (4 * S + T) = 16 * S ^ 3 - 16 * S ^ 2 * T := by
                have h₁₅ : 4 * S ^ 2 ≥ 4 * S * T := h₁₀
                have h₁₆ : (4 * S ^ 2 - 4 * S * T) * (4 * S + T) = (4 * S ^ 2 - 4 * S * T) * 4 * S + (4 * S ^ 2 - 4 * S * T) * T := by
                  ring_nf at * <;>
                  (try omega) <;>
                  (try nlinarith)
                have h₁₇ : (4 * S ^ 2 - 4 * S * T) * 4 * S = 16 * S ^ 3 - 16 * S ^ 2 * T := by
                  have h₁₈ : 4 * S ^ 2 ≥ 4 * S * T := h₁₀
                  have h₁₉ : (4 * S ^ 2 - 4 * S * T) * 4 * S = 16 * S ^ 3 - 16 * S ^ 2 * T := by
                    cases' le_or_lt (4 * S * T) (4 * S ^ 2) with h₂₀ h₂₀ <;>
                    simp_all [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.add_assoc, pow_two,
                      Nat.mul_add, Nat.add_mul, Nat.sub_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
                      Nat.zero_add, Nat.mul_assoc, Nat.sub_eq_zero_iff_le]
                    <;>
                    (try ring_nf at *) <;>
                    (try omega) <;>
                    (try nlinarith)
                  exact h₁₉
                have h₁₈ : (4 * S ^ 2 - 4 * S * T) * T = 4 * S ^ 2 * T - 4 * S * T ^ 2 := by
                  have h₁₉ : 4 * S ^ 2 ≥ 4 * S * T := h₁₀
                  have h₂₀ : (4 * S ^ 2 - 4 * S * T) * T = 4 * S ^ 2 * T - 4 * S * T ^ 2 := by
                    cases' le_or_lt (4 * S * T) (4 * S ^ 2) with h₂₁ h₂₁ <;>
                    simp_all [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.add_assoc, pow_two,
                      Nat.mul_add, Nat.add_mul, Nat.sub_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
                      Nat.zero_add, Nat.mul_assoc, Nat.sub_eq_zero_iff_le]
                    <;>
                    (try ring_nf at *) <;>
                    (try omega) <;>
                    (try nlinarith)
                  exact h₂₀
                calc
                  (4 * S ^ 2 - 4 * S * T) * (4 * S + T) = (4 * S ^ 2 - 4 * S * T) * 4 * S + (4 * S ^ 2 - 4 * S * T) * T := by rw [h₁₆]
                  _ = (16 * S ^ 3 - 16 * S ^ 2 * T) + (4 * S ^ 2 * T - 4 * S * T ^ 2) := by
                    rw [h₁₇, h₁₈]
                    <;> ring_nf at * <;>
                    (try omega) <;>
                    (try nlinarith)
                  _ = 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S ^ 2 * T - 4 * S * T ^ 2 := by
                    have h₂₁ : 16 * S ^ 3 ≥ 16 * S ^ 2 * T := by
                      have h₂₂ : S ≥ T := by omega
                      have h₂₃ : 16 * S ^ 3 ≥ 16 * S ^ 2 * T := by
                        have h₂₄ : S ^ 3 ≥ S ^ 2 * T := by nlinarith
                        nlinarith
                      exact h₂₃
                    omega
              have h₁₅ : T ^ 2 * (4 * S + T) = 4 * S * T ^ 2 + T ^ 3 := by
                ring_nf at * <;>
                (try omega) <;>
                (try nlinarith)
              calc
                (4 * S ^ 2 - 4 * S * T + T ^ 2) * (4 * S + T) = (4 * S ^ 2 - 4 * S * T) * (4 * S + T) + T ^ 2 * (4 * S + T) := by rw [h₁₃]
                _ = (16 * S ^ 3 - 16 * S ^ 2 * T) + (4 * S * T ^ 2 + T ^ 3) := by
                  rw [h₁₄, h₁₅]
                  <;> ring_nf at * <;>
                  (try omega) <;>
                  (try nlinarith)
                _ = 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 + T ^ 3 := by
                  have h₁₆ : 16 * S ^ 3 ≥ 16 * S ^ 2 * T := by
                    have h₁₇ : S ≥ T := by omega
                    have h₁₈ : 16 * S ^ 3 ≥ 16 * S ^ 2 * T := by
                      have h₁₉ : S ^ 3 ≥ S ^ 2 * T := by nlinarith
                      nlinarith
                    exact h₁₈
                  omega
            have h₁₂ : (2 * S - T) ^ 2 = 4 * S ^ 2 - 4 * S * T + T ^ 2 := by
              have h₁₃ : 2 * S ≥ T := by omega
              have h₁₄ : (2 * S - T) ^ 2 = (2 * S) ^ 2 - 2 * (2 * S) * T + T ^ 2 := by
                have h₁₅ : 2 * S ≥ T := by omega
                have h₁₆ : (2 * S - T) ^ 2 = (2 * S) ^ 2 - 2 * (2 * S) * T + T ^ 2 := by
                  cases' le_or_lt T (2 * S) with h₁₇ h₁₇ <;>
                  simp_all [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.add_assoc, pow_two,
                    Nat.mul_add, Nat.add_mul, Nat.sub_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
                    Nat.zero_add, Nat.mul_assoc, Nat.sub_eq_zero_iff_le]
                  <;>
                  (try ring_nf at *) <;>
                  (try omega) <;>
                  (try nlinarith)
                exact h₁₆
              have h₁₅ : (2 * S) ^ 2 = 4 * S ^ 2 := by
                ring_nf at * <;>
                (try omega) <;>
                (try nlinarith)
              have h₁₆ : 2 * (2 * S) * T = 4 * S * T := by
                ring_nf at * <;>
                (try omega) <;>
                (try nlinarith)
              calc
                (2 * S - T) ^ 2 = (2 * S) ^ 2 - 2 * (2 * S) * T + T ^ 2 := by rw [h₁₄]
                _ = 4 * S ^ 2 - 2 * (2 * S) * T + T ^ 2 := by rw [h₁₅]
                _ = 4 * S ^ 2 - 4 * S * T + T ^ 2 := by
                  rw [h₁₆]
                  <;> ring_nf at * <;>
                  (try omega) <;>
                  (try nlinarith)
            calc
              (2 * S - T) ^ 2 * (4 * S + T) = (4 * S ^ 2 - 4 * S * T + T ^ 2) * (4 * S + T) := by rw [h₁₂]
              _ = 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 + 4 * S ^ 2 * T - 4 * S * T ^ 2 + T ^ 3 := by rw [h₁₁]
          have h₉ : 27 * S * T ^ 2 + (2 * S - T) ^ 2 * (4 * S + T) = 27 * S * T ^ 2 + (16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 + 4 * S ^ 2 * T - 4 * S * T ^ 2 + T ^ 3) := by
            rw [h₈]
            <;> ring_nf at * <;>
            (try omega) <;>
            (try nlinarith)
          have h₁₀ : 27 * S * T ^ 2 + (16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 + 4 * S ^ 2 * T - 4 * S * T ^ 2 + T ^ 3) = 4 * S ^ 3 + 12 * S ^ 2 * T + 12 * S * T ^ 2 + 4 * T ^ 3 := by
            have h₁₁ : T ≤ 2 * S := by omega
            have h₁₂ : S ≥ T := by omega
            have h₁₃ : 16 * S ^ 3 ≥ 16 * S ^ 2 * T := by
              have h₁₄ : S ^ 3 ≥ S ^ 2 * T := by nlinarith
              nlinarith
            have h₁₄ : 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 + 4 * S ^ 2 * T - 4 * S * T ^ 2 + T ^ 3 = 16 * S ^ 3 - 12 * S ^ 2 * T + T ^ 3 := by
              have h₁₅ : 16 * S ^ 3 ≥ 16 * S ^ 2 * T := h₁₃
              have h₁₆ : 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 = 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 := by rfl
              have h₁₇ : 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 + 4 * S ^ 2 * T = 16 * S ^ 3 - 12 * S ^ 2 * T + 4 * S * T ^ 2 := by
                have h₁₈ : 16 * S ^ 3 ≥ 16 * S ^ 2 * T := h₁₃
                have h₁₉ : 16 * S ^ 3 - 16 * S ^ 2 * T + 4 * S * T ^ 2 ≥ 4 * S ^ 2 * T := by
                  have h₂₀ : 16 * S ^ 3 + 4 * S * T ^ 2 ≥ 20 * S ^ 2 * T := by
                    nlinarith [sq_nonneg (S - T)]
                  omega
                omega
              have h₁₈ : 16 * S ^ 3 - 12 * S ^ 2 * T + 4 * S * T ^ 2 - 4 * S * T ^ 2 = 16 * S ^ 3 - 12 * S ^ 2 * T := by
                have h₁₉ : 16 * S ^ 3 ≥ 12 * S ^ 2 * T := by
                  have h₂₀ : S ≥ T := by omega
                  have h₂₁ : S ^ 3 ≥ S ^ 2 * T := by nlinarith
                  nlinarith
                omega
              omega
            have h₁₅ : 27 * S * T ^ 2 + (16 * S ^ 3 - 12 * S ^ 2 * T + T ^ 3) = 4 * S ^ 3 + 12 * S ^ 2 * T + 12 * S * T ^ 2 + 4 * T ^ 3 := by
              have h₁₆ : T ≤ 2 * S := by omega
              have h₁₇ : S ≥ T := by omega
              ring_nf at * <;>
              (try omega) <;>
              (try nlinarith)
            omega
          omega
        have h₇ : (2 * S - T) ^ 2 * (4 * S + T) ≥ 0 := by positivity
        have h₈ : 27 * S * T ^ 2 + (2 * S - T) ^ 2 * (4 * S + T) ≥ 27 * S * T ^ 2 := by
          omega
        have h₉ : 4 * (S + T) ^ 3 = 27 * S * T ^ 2 + (2 * S - T) ^ 2 * (4 * S + T) := by
          linarith
        omega
      exact h₂
  exact h_main

theorem H1_cubic_amgm (S T : ℕ) : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := by
  exact cubic_amgm S T

theorem H1_work_bound {S T W r : ℕ} (hST : (S + 1) * T ^ 2 ≥ r) (hW : W ≥ S + T) (hS : S ≥ 1) :
    8 * W ^ 3 ≥ 27 * r := by
  have h₁ : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := cubic_amgm S T
  have h₂ : (S + 1) * T ^ 2 ≥ r := hST
  have h₃ : W ≥ S + T := hW
  have h₄ : S ≥ 1 := hS
  have h₅ : 8 * (S + T) ^ 3 ≥ 27 * (S + 1) * T ^ 2 := by
    have h₅₁ : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := h₁
    have h₅₂ : 4 * (S + T) ^ 3 + 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 + 27 * T ^ 2 := by
      have h₅₃ : 4 * (S + T) ^ 3 ≥ 27 * T ^ 2 := by
        have h₅₄ : (S + T) ^ 3 ≥ T ^ 3 := by
          exact pow_le_pow_of_le_left (by omega) 3
        have h₅₅ : T ^ 3 ≥ T ^ 2 := by
          exact Nat.le_self_pow (by omega) T
        have h₅₆ : (S + T) ^ 3 ≥ T ^ 2 := by
          calc
            (S + T) ^ 3 ≥ T ^ 3 := h₅₄
            _ ≥ T ^ 2 := h₅₅
        have h₅₇ : 4 * (S + T) ^ 3 ≥ 4 * T ^ 2 := by
          exact Nat.mul_le_mul_left 4 h₅₆
        have h₅₈ : 4 * T ^ 2 ≥ 27 * T ^ 2 → False := by
          intro h₅₉
          have h₅₁₀ : T = 0 := by
            by_contra h₅₁₁
            have h₅₁₂ : T ≥ 1 := by omega
            have h₅₁₃ : 4 * T ^ 2 < 27 * T ^ 2 := by
              have h₅₁₄ : 4 < 27 := by norm_num
              have h₅₁₅ : T ^ 2 > 0 := by positivity
              nlinarith
            omega
          simp_all
          <;> ring_nf at *
          <;> nlinarith
        by_cases h₅₉ : 4 * T ^ 2 ≥ 27 * T ^ 2
        · exfalso
          exact h₅₈ h₅₉
        · have h₅₁₀ : 4 * (S + T) ^ 3 ≥ 27 * T ^ 2 := by
            have h₅₁₁ : 4 * (S + T) ^ 3 ≥ 4 * T ^ 2 := h₅₇
            have h₅₁₂ : 4 * T ^ 2 ≥ 27 * T ^ 2 → False := h₅₈
            have h₅₁₃ : ¬(4 * T ^ 2 ≥ 27 * T ^ 2) := h₅₁₂
            have h₅₁₄ : 4 * T ^ 2 < 27 * T ^ 2 := by omega
            have h₅₁₅ : S ≥ 1 := h₄
            have h₅₁₆ : (S + T) ^ 3 ≥ (1 + T) ^ 3 := by
              exact pow_le_pow_of_le_left (by omega) 3
            have h₅₁₇ : 4 * (1 + T) ^ 3 ≥ 27 * T ^ 2 := by
              cases T with
              | zero => contradiction
              | succ T =>
                ring_nf at *
                <;> norm_num at *
                <;>
                (try omega) <;>
                (try nlinarith)
            have h₅₁₈ : 4 * (S + T) ^ 3 ≥ 4 * (1 + T) ^ 3 := by
              exact Nat.mul_le_mul_left 4 h₅₁₆
            have h₅₁₉ : 4 * (S + T) ^ 3 ≥ 27 * T ^ 2 := by
              calc
                4 * (S + T) ^ 3 ≥ 4 * (1 + T) ^ 3 := h₅₁₈
                _ ≥ 27 * T ^ 2 := h₅₁₇
            exact h₅₁₉
          nlinarith
      nlinarith
    have h₅₃ : 27 * (S + 1) * T ^ 2 = 27 * S * T ^ 2 + 27 * T ^ 2 := by
      ring_nf
      <;>
      (try omega) <;>
      (try nlinarith)
    have h₅₄ : 8 * (S + T) ^ 3 = 4 * (S + T) ^ 3 + 4 * (S + T) ^ 3 := by ring
    omega
  have h₆ : 8 * W ^ 3 ≥ 8 * (S + T) ^ 3 := by
    exact Nat.mul_le_mul_left (8 : ℕ) (pow_le_pow_of_le_left h₃ 3)
  have h₇ : 8 * (S + T) ^ 3 ≥ 27 * (S + 1) * T ^ 2 := h₅
  have h₈ : 27 * (S + 1) * T ^ 2 ≥ 27 * r := by
    have h₈₁ : (S + 1) * T ^ 2 ≥ r := h₂
    have h₈₂ : 27 * (S + 1) * T ^ 2 ≥ 27 * r := by
      exact Nat.mul_le_mul_left 27 h₈₁
    exact h₈₂
  calc
    8 * W ^ 3 ≥ 8 * (S + T) ^ 3 := h₆
    _ ≥ 27 * (S + 1) * T ^ 2 := h₇
    _ ≥ 27 * r := h₈

theorem H1_work_bound_cubic {S T W r : ℕ} (hST : (S + 1) * T ^ 2 ≥ r) (hW : W ≥ S + T) (hS : S ≥ 1) :
    W ^ 3 ≥ 3 * r := by
  have h₁ : 8 * W ^ 3 ≥ 27 * r := H1_work_bound hST hW hS
  have h₂ : W ^ 3 ≥ 3 * r := by
    by_contra h₃
    have h₄ : W ^ 3 < 3 * r := by omega
    have h₅ : 8 * W ^ 3 < 24 * r := by
      have h₅₁ : 8 * W ^ 3 < 8 * (3 * r) := by
        exact Nat.mul_lt_mul_of_pos_left h₄ (by norm_num)
      have h₅₂ : 8 * (3 * r) = 24 * r := by ring
      omega
    have h₆ : 27 * r ≤ 8 * W ^ 3 := by omega
    have h₇ : 24 * r < 27 * r := by
      have h₇₁ : r > 0 := by
        by_contra h₇₂
        have h₇₃ : r = 0 := by omega
        simp_all
        <;> nlinarith
      nlinarith
    omega
  exact h₂

theorem H1_advice_monotonicity {S T B_adv r : ℕ} (hST : (S + 1) * T ^ 2 ≥ r) (hS : S ≤ B_adv) :
    (B_adv + 1) * T ^ 2 ≥ r := by
  have h₁ : (S + 1) * T ^ 2 ≥ r := hST
  have h₂ : S ≤ B_adv := hS
  have h₃ : (S + 1) ≤ (B_adv + 1) := by omega
  have h₄ : (S + 1) * T ^ 2 ≤ (B_adv + 1) * T ^ 2 := by
    exact Nat.mul_le_mul_right (T ^ 2) h₃
  omega

theorem H1_uniform_collapse {T r : ℕ} (hT : (0 + 1) * T ^ 2 ≥ r) : T ^ 2 ≥ r := by
  have h₁ : (0 + 1) * T ^ 2 ≥ r := hT
  have h₂ : T ^ 2 ≥ r := by
    simpa [Nat.mul_one] using h₁
  exact h₂

theorem H2_preprocessing_bound {ℓ m t W_pre r : ℕ} (hℓ : ℓ ≥ 1) (hcov : r ≤ ℓ * m * t)
    (hWpre : ℓ * m * t ≤ W_pre) : W_pre ≥ r := by
  have h₁ : r ≤ ℓ * m * t := hcov
  have h₂ : ℓ * m * t ≤ W_pre := hWpre
  omega

theorem H2_total_work_bound {ℓ m t W_pre T_on W_tot r : ℕ} (hℓ : ℓ ≥ 1) (hcov : r ≤ ℓ * m * t)
    (hWpre : ℓ * m * t ≤ W_pre) (hTon : ℓ * t ≤ T_on) (hWtot : W_pre + T_on ≤ W_tot) : W_tot ≥ r := by
  have h₁ : W_pre ≥ r := H2_preprocessing_bound hℓ hcov hWpre
  have h₂ : W_pre + T_on ≤ W_tot := hWtot
  have h₃ : W_tot ≥ W_pre := by omega
  omega

theorem H2_storage_online_bound {ℓ m t S T_on r : ℕ} (hℓ : ℓ ≥ 1) (hcov : r ≤ ℓ * m * t)
    (hS : ℓ * m ≤ S) (hTon : ℓ * t ≤ T_on) : S * T_on ≥ ℓ * r := by
  have h₁ : r ≤ ℓ * m * t := hcov
  have h₂ : ℓ * m ≤ S := hS
  have h₃ : ℓ * t ≤ T_on := hTon
  have h₄ : S * T_on ≥ (ℓ * m) * (ℓ * t) := by
    exact Nat.mul_le_mul h₂ h₃
  have h₅ : (ℓ * m) * (ℓ * t) = ℓ * (ℓ * m * t) := by ring
  have h₆ : S * T_on ≥ ℓ * (ℓ * m * t) := by
    calc
      S * T_on ≥ (ℓ * m) * (ℓ * t) := h₄
      _ = ℓ * (ℓ * m * t) := by ring
  have h₇ : ℓ * (ℓ * m * t) ≥ ℓ * r := by
    exact Nat.mul_le_mul_left ℓ h₁
  omega

theorem H2_storage_online_bound_simple {ℓ m t S T_on r : ℕ} (hℓ : ℓ ≥ 1) (hcov : r ≤ ℓ * m * t)
    (hS : ℓ * m ≤ S) (hTon : ℓ * t ≤ T_on) : S * T_on ≥ r := by
  have h₁ : S * T_on ≥ ℓ * r := H2_storage_online_bound hℓ hcov hS hTon
  have h₂ : ℓ * r ≥ r := by
    have h₃ : ℓ ≥ 1 := hℓ
    have h₄ : ℓ * r ≥ 1 * r := by exact Nat.mul_le_mul_right r h₃
    have h₅ : 1 * r = r := by ring
    omega
  omega

theorem H2_amgm_bound {S T_on r : ℕ} (hST : S * T_on ≥ r) : (S + T_on) ^ 2 ≥ 4 * r := by
  have h₁ : S * T_on ≥ r := hST
  have h₂ : (S + T_on) ^ 2 ≥ 4 * (S * T_on) := by
    have h₃ : (S + T_on) ^ 2 = S ^ 2 + 2 * S * T_on + T_on ^ 2 := by ring
    have h₄ : 4 * (S * T_on) = 4 * S * T_on := by ring
    have h₅ : S ^ 2 + 2 * S * T_on + T_on ^ 2 ≥ 4 * S * T_on := by
      cases' le_total S T_on with h₅ h₅ <;>
      simp [h₅, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.add_assoc, Nat.pow_succ,
        Nat.mul_add, Nat.add_mul, Nat.sub_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
        Nat.zero_add, Nat.mul_assoc] <;>
      ring_nf at * <;>
      (try omega) <;>
      (try nlinarith)
    calc
      (S + T_on) ^ 2 = S ^ 2 + 2 * S * T_on + T_on ^ 2 := by ring
      _ ≥ 4 * S * T_on := h₅
      _ = 4 * (S * T_on) := by ring
  have h₃ : 4 * (S * T_on) ≥ 4 * r := by
    exact Nat.mul_le_mul_left 4 h₁
  omega

theorem H3_amortized_bound {S T Q W_pre W_all W_avg r : ℕ}
    (hS : S ≥ 1) (hQ : Q ≥ 1) (hST : (S + 1) * T ^ 2 ≥ r)
    (hWpre : W_pre ≥ S) (hWall : W_all ≥ W_pre + Q * T)
    (hWavg : Q * W_avg ≥ W_all) :
    8 * W_all ^ 3 ≥ 27 * Q ^ 2 * r := by
  have h₁ : 8 * (W_pre + Q * T) ^ 3 ≥ 27 * Q ^ 2 * r := by
    have h₂ : (S + 1) * T ^ 2 ≥ r := hST
    have h₃ : W_pre ≥ S := hWpre
    have h₄ : Q ≥ 1 := hQ
    have h₅ : S ≥ 1 := hS
    have h₆ : 4 * (W_pre + Q * T) ^ 3 ≥ 27 * W_pre * (Q * T) ^ 2 := by
      have h₆₁ : 4 * (W_pre + Q * T) ^ 3 ≥ 27 * W_pre * (Q * T) ^ 2 := by
        have h₆₂ : 4 * (W_pre + Q * T) ^ 3 ≥ 27 * W_pre * (Q * T) ^ 2 := by
          have h₆₃ := cubic_amgm W_pre (Q * T)
          simpa [mul_assoc, mul_comm, mul_left_comm, pow_two, pow_three] using h₆₃
        exact h₆₂
      exact h₆₁
    have h₇ : 27 * W_pre * (Q * T) ^ 2 ≥ 27 * Q ^ 2 * r := by
      have h₇₁ : W_pre ≥ S := hWpre
      have h₇₂ : (S + 1) * T ^ 2 ≥ r := hST
      have h₇₃ : 27 * W_pre * (Q * T) ^ 2 = 27 * W_pre * Q ^ 2 * T ^ 2 := by ring
      have h₇₄ : 27 * W_pre * Q ^ 2 * T ^ 2 ≥ 27 * S * Q ^ 2 * T ^ 2 := by
        have h₇₅ : W_pre ≥ S := hWpre
        have h₇₆ : 27 * W_pre * Q ^ 2 * T ^ 2 ≥ 27 * S * Q ^ 2 * T ^ 2 := by
          exact Nat.mul_le_mul_left (27 * Q ^ 2 * T ^ 2) h₇₅
        exact h₇₆
      have h₇₅ : 27 * S * Q ^ 2 * T ^ 2 ≥ 27 * Q ^ 2 * r := by
        have h₇₆ : (S + 1) * T ^ 2 ≥ r := hST
        have h₇₇ : S * T ^ 2 + T ^ 2 ≥ r := by
          calc
            S * T ^ 2 + T ^ 2 = (S + 1) * T ^ 2 := by ring
            _ ≥ r := h₇₆
        have h₇₈ : S * T ^ 2 ≥ 0 := by positivity
        have h₇₉ : 27 * S * Q ^ 2 * T ^ 2 = 27 * Q ^ 2 * (S * T ^ 2) := by ring
        have h₇₁₀ : 27 * Q ^ 2 * (S * T ^ 2) ≥ 27 * Q ^ 2 * (r - T ^ 2) := by
          have h₇₁₁ : S * T ^ 2 ≥ r - T ^ 2 := by
            have h₇₁₂ : S * T ^ 2 + T ^ 2 ≥ r := h₇₇
            have h₇₁₃ : S * T ^ 2 ≥ r - T ^ 2 := by
              have h₇₁₄ : r - T ^ 2 ≤ S * T ^ 2 := by
                have h₇₁₅ : r ≤ S * T ^ 2 + T ^ 2 := by omega
                have h₇₁₆ : r - T ^ 2 ≤ S * T ^ 2 := by
                  have h₇₁₇ : r ≤ S * T ^ 2 + T ^ 2 := by omega
                  have h₇₁₈ : r - T ^ 2 ≤ S * T ^ 2 := by
                    apply Nat.sub_le_of_le_add
                    <;> omega
                  exact h₇₁₈
                exact h₇₁₆
              exact h₇₁₄
            exact h₇₁₃
          have h₇₁₅ : 27 * Q ^ 2 * (S * T ^ 2) ≥ 27 * Q ^ 2 * (r - T ^ 2) := by
            exact Nat.mul_le_mul_left (27 * Q ^ 2) h₇₁₁
          exact h₇₁₅
        have h₇₁₁ : 27 * Q ^ 2 * (r - T ^ 2) + 27 * Q ^ 2 * T ^ 2 = 27 * Q ^ 2 * r := by
          have h₇₁₂ : r - T ^ 2 + T ^ 2 = r := by
            have h₇₁₃ : T ^ 2 ≤ r := by
              by_contra h₇₁₄
              have h₇₁₅ : T ^ 2 > r := by omega
              have h₇₁₆ : (S + 1) * T ^ 2 ≥ r := hST
              have h₇₁₇ : S ≥ 1 := hS
              have h₇₁₈ : (S + 1) * T ^ 2 ≥ 2 * T ^ 2 := by
                have h₇₁₉ : S + 1 ≥ 2 := by omega
                have h₇₂₀ : (S + 1) * T ^ 2 ≥ 2 * T ^ 2 := by
                  exact Nat.mul_le_mul_left (T ^ 2) h₇₁₉
                exact h₇₂₀
              have h₇₂₁ : 2 * T ^ 2 > 2 * r := by
                have h₇₂₂ : T ^ 2 > r := h₇₁₅
                nlinarith
              omega
            have h₇₁₉ : r - T ^ 2 + T ^ 2 = r := by
              rw [Nat.sub_add_cancel h₇₁₃]
            exact h₇₁₉
          calc
            27 * Q ^ 2 * (r - T ^ 2) + 27 * Q ^ 2 * T ^ 2 = 27 * Q ^ 2 * ((r - T ^ 2) + T ^ 2) := by ring
            _ = 27 * Q ^ 2 * r := by rw [h₇₁₂]
        have h₇₁₂ : 27 * S * Q ^ 2 * T ^ 2 ≥ 27 * Q ^ 2 * r := by
          have h₇₁₃ : 27 * S * Q ^ 2 * T ^ 2 = 27 * Q ^ 2 * (S * T ^ 2) := by ring
          have h₇₁₄ : 27 * Q ^ 2 * (S * T ^ 2) ≥ 27 * Q ^ 2 * (r - T ^ 2) := h₇₁₀
          have h₇₁₅ : 27 * Q ^ 2 * (r - T ^ 2) + 27 * Q ^ 2 * T ^ 2 = 27 * Q ^ 2 * r := h₇₁₁
          have h₇₁₆ : 27 * Q ^ 2 * (S * T ^ 2) + 27 * Q ^ 2 * T ^ 2 ≥ 27 * Q ^ 2 * r := by
            omega
          have h₇₁₇ : 27 * Q ^ 2 * (S * T ^ 2) ≥ 27 * Q ^ 2 * r := by
            by_contra h₇₁₈
            have h₇₁₉ : 27 * Q ^ 2 * (S * T ^ 2) < 27 * Q ^ 2 * r := by omega
            have h₇₂₀ : 27 * Q ^ 2 * (S * T ^ 2) + 27 * Q ^ 2 * T ^ 2 < 27 * Q ^ 2 * r + 27 * Q ^ 2 * T ^ 2 := by
              exact Nat.add_lt_add_right h₇₁₉ _
            have h₇₂₁ : 27 * Q ^ 2 * r + 27 * Q ^ 2 * T ^ 2 = 27 * Q ^ 2 * (r + T ^ 2) := by ring
            have h₇₂₂ : 27 * Q ^ 2 * (S * T ^ 2) + 27 * Q ^ 2 * T ^ 2 = 27 * Q ^ 2 * (S * T ^ 2 + T ^ 2) := by ring
            have h₇₂₃ : S * T ^ 2 + T ^ 2 ≥ r := h₇₇
            have h₇₂₄ : 27 * Q ^ 2 * (S * T ^ 2 + T ^ 2) ≥ 27 * Q ^ 2 * r := by
              exact Nat.mul_le_mul_left (27 * Q ^ 2) h₇₂₃
            omega
          omega
        omega
      calc
        27 * W_pre * (Q * T) ^ 2 = 27 * W_pre * Q ^ 2 * T ^ 2 := by ring
        _ ≥ 27 * S * Q ^ 2 * T ^ 2 := h₇₄
        _ ≥ 27 * Q ^ 2 * r := h₇₅
    calc
      8 * (W_pre + Q * T) ^ 3 = 2 * (4 * (W_pre + Q * T) ^ 3) := by ring
      _ ≥ 2 * (27 * W_pre * (Q * T) ^ 2) := by
        exact Nat.mul_le_mul_left 2 h₆
      _ = 54 * W_pre * (Q * T) ^ 2 := by ring
      _ ≥ 2 * (27 * Q ^ 2 * r) := by
        have h₈ : 27 * W_pre * (Q * T) ^ 2 ≥ 27 * Q ^ 2 * r := h₇
        have h₉ : 2 * (27 * W_pre * (Q * T) ^ 2) ≥ 2 * (27 * Q ^ 2 * r) := by
          exact Nat.mul_le_mul_left 2 h₈
        omega
      _ = 54 * Q ^ 2 * r := by ring
      _ ≥ 27 * Q ^ 2 * r := by
        have h₁₀ : Q ≥ 1 := hQ
        have h₁₁ : Q ^ 2 ≥ 1 := by
          exact Nat.one_le_pow _ _ (by omega)
        have h₁₂ : 54 * Q ^ 2 * r ≥ 27 * Q ^ 2 * r := by
          have h₁₃ : 54 * Q ^ 2 ≥ 27 * Q ^ 2 := by
            nlinarith
          have h₁₄ : 54 * Q ^ 2 * r ≥ 27 * Q ^ 2 * r := by
            exact Nat.mul_le_mul_left r h₁₃
          exact h₁₄
        omega
  
  have h₂ : W_all ≥ W_pre + Q * T := hWall
  have h₃ : 8 * W_all ^ 3 ≥ 8 * (W_pre + Q * T) ^ 3 := by
    exact Nat.mul_le_mul_left 8 (pow_le_pow_of_le_left h₂ 3)
  have h₄ : 8 * (W_pre + Q * T) ^ 3 ≥ 27 * Q ^ 2 * r := h₁
  omega

theorem H3_amortized_avg_bound {S T Q W_pre W_all W_avg r : ℕ}
    (hS : S ≥ 1) (hQ : Q ≥ 1) (hST : (S + 1) * T ^ 2 ≥ r)
    (hWpre : W_pre ≥ S) (hWall : W_all ≥ W_pre + Q * T)
    (hWavg : Q * W_avg ≥ W_all) :
    8 * Q * W_avg ^ 3 ≥ 27 * r := by
  have h₁ : 8 * W_all ^ 3 ≥ 27 * Q ^ 2 * r := H3_amortized_bound hS hQ hST hWpre hWall hWavg
  have h₂ : Q * W_avg ≥ W_all := hWavg
  have h₃ : (Q * W_avg) ^ 3 ≥ W_all ^ 3 := by
    exact pow_le_pow_of_le_left h₂ 3
  have h₄ : 8 * (Q * W_avg) ^ 3 ≥ 8 * W_all ^ 3 := by
    exact Nat.mul_le_mul_left 8 h₃
  have h₅ : 8 * (Q * W_avg) ^ 3 = 8 * Q ^ 3 * W_avg ^ 3 := by ring
  have h₆ : 8 * Q ^ 3 * W_avg ^ 3 ≥ 8 * W_all ^ 3 := by
    calc
      8 * Q ^ 3 * W_avg ^ 3 = 8 * (Q * W_avg) ^ 3 := by ring
      _ ≥ 8 * W_all ^ 3 := h₄
  have h₇ : 8 * W_all ^ 3 ≥ 27 * Q ^ 2 * r := h₁
  have h₈ : 8 * Q ^ 3 * W_avg ^ 3 ≥ 27 * Q ^ 2 * r := by
    calc
      8 * Q ^ 3 * W_avg ^ 3 ≥ 8 * W_all ^ 3 := h₆
      _ ≥ 27 * Q ^ 2 * r := h₇
  have h₉ : 8 * Q * W_avg ^ 3 ≥ 27 * r := by
    have h₉₁ : Q ≥ 1 := hQ
    have h₉₂ : 8 * Q ^ 3 * W_avg ^ 3 ≥ 27 * Q ^ 2 * r := h₈
    have h₉₃ : 8 * Q * W_avg ^ 3 ≥ 27 * r := by
      by_contra h₉₄
      have h₉₅ : 8 * Q * W_avg ^ 3 < 27 * r := by omega
      have h₉₆ : 8 * Q ^ 3 * W_avg ^ 3 < 27 * Q ^ 2 * r := by
        have h₉₇ : 8 * Q * W_avg ^ 3 < 27 * r := h₉₅
        have h₉₈ : 8 * Q ^ 3 * W_avg ^ 3 = Q ^ 2 * (8 * Q * W_avg ^ 3) := by ring
        have h₉₉ : 27 * Q ^ 2 * r = Q ^ 2 * (27 * r) := by ring
        have h₉₁₀ : Q ^ 2 * (8 * Q * W_avg ^ 3) < Q ^ 2 * (27 * r) := by
          exact Nat.mul_lt_mul_of_pos_left h₉₇ (by
            have h₉₁₁ : Q ≥ 1 := hQ
            have h₉₁₂ : Q ^ 2 > 0 := by positivity
            omega)
        omega
      omega
    exact h₉₃
  exact h₉

theorem H3_collapse_Q1 {S T W_pre W_all W_avg r : ℕ}
    (hS : S ≥ 1) (hST : (S + 1) * T ^ 2 ≥ r)
    (hWpre : W_pre ≥ S) (hWall : W_all ≥ W_pre + 1 * T)
    (hWavg : 1 * W_avg ≥ W_all) :
    8 * W_avg ^ 3 ≥ 27 * r := by
  have h₁ : 8 * 1 * W_avg ^ 3 ≥ 27 * r := H3_amortized_avg_bound hS (by norm_num) hST hWpre hWall hWavg
  have h₂ : 8 * 1 * W_avg ^ 3 = 8 * W_avg ^ 3 := by ring
  rw [h₂] at h₁
  exact h₁

theorem H3_collapse_Q1_strong {S T W_pre W_all W_avg r : ℕ}
    (hS : S ≥ 1) (hST : (S + 1) * T ^ 2 ≥ r)
    (hWpre : W_pre ≥ r) (hWall : W_all ≥ W_pre + 1 * T)
    (hWavg : 1 * W_avg ≥ W_all) :
    W_avg ≥ r := by
  have h₁ : W_all ≥ W_pre + 1 * T := hWall
  have h₂ : 1 * W_avg ≥ W_all := hWavg
  have h₃ : W_pre ≥ r := hWpre
  have h₄ : W_all ≥ r := by
    have h₄₁ : W_pre + 1 * T ≥ W_pre := by
      have h₄₂ : 1 * T ≥ 0 := by positivity
      omega
    omega
  have h₅ : 1 * W_avg ≥ W_all := hWavg
  have h₆ : W_avg ≥ W_all := by
    simpa [Nat.one_mul] using h₅
  have h₇ : W_avg ≥ r := by
    omega
  exact h₇

theorem main {S T Q W_pre W_all W_avg r : ℕ}
    (hS : S ≥ 1) (hQ : Q ≥ 1) (hST : (S + 1) * T ^ 2 ≥ r)
    (hWpre : W_pre ≥ S) (hWall : W_all ≥ W_pre + Q * T)
    (hWavg : Q * W_avg ≥ W_all) :
    8 * W_all ^ 3 ≥ 27 * Q ^ 2 * r ∧ 8 * Q * W_avg ^ 3 ≥ 27 * r := by
  have h₁ : 8 * W_all ^ 3 ≥ 27 * Q ^ 2 * r := H3_amortized_bound hS hQ hST hWpre hWall hWavg
  have h₂ : 8 * Q * W_avg ^ 3 ≥ 27 * r := H3_amortized_avg_bound hS hQ hST hWpre hWall hWavg
  exact ⟨h₁, h₂⟩

end ECDLP.R1119

theorem ECDLP_R1119_H3 {S T Q W_pre W_all W_avg r : ℕ}
    (hS : S ≥ 1) (hQ : Q ≥ 1) (hST : (S + 1) * T ^ 2 ≥ r)
    (hWpre : W_pre ≥ S) (hWall : W_all ≥ W_pre + Q * T)
    (hWavg : Q * W_avg ≥ W_all) :
    8 * W_all ^ 3 ≥ 27 * Q ^ 2 * r ∧ 8 * Q * W_avg ^ 3 ≥ 27 * r := by
  exact ECDLP.R1119.main hS hQ hST hWpre hWall hWavg

theorem ECDLP_R1119_main {S T Q W_pre W_all W_avg r : ℕ}
    (hS : S ≥ 1) (hQ : Q ≥ 1) (hST : (S + 1) * T ^ 2 ≥ r)
    (hWpre : W_pre ≥ S) (hWall : W_all ≥ W_pre + Q * T)
    (hWavg : Q * W_avg ≥ W_all) :
    8 * W_all ^ 3 ≥ 27 * Q ^ 2 * r ∧ 8 * Q * W_avg ^ 3 ≥ 27 * r := by
  exact ECDLP.R1119.main hS hQ hST hWpre hWall hWavg