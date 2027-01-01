import Mathlib.Tactic

/--!
# T-11009: R1129 Step 3 — Generic CDH-to-ECDLP Collapse (`ECDLP.R1129.H3`)

Formal statement of `ECDLP.R1129.H3`: Maurer's CDH-to-ECDLP reduction collapses to the
generic square-root floor when either no sub-square-root CDH oracle exists or no
B-smooth auxiliary curve is available.

Model:
* `r` — prime order of the subgroup `⟨P⟩ ≤ E(F_p)`.
* `C_CDH ≥ 1` — cost of one CDH-oracle call.
* `Q_CDH ≥ 1` — number of CDH-oracle queries.
* `W_tot` — total work of the reduction.
* `W_sub > 0` — sub-DLP (smoothness) work.
* `B` — smoothness bound of the auxiliary curve order.

Hypothesis `h` is a disjunction:
  * oracle branch:  `r ≤ C_CDH^2 ∧ Q_CDH · C_CDH ≤ W_tot`  (with `1 ≤ Q_CDH`),
  * smoothness branch: `r ≤ B ∧ B ≤ W_sub^2 ∧ W_sub ≤ W_tot`.

Conclusion: `r ≤ W_tot^2`. Moreover, in the oracle branch we also get
`Q_CDH^2 · r ≤ W_tot^2`.

-/

theorem ECDLP.R1129.H3_proof {r C_CDH Q_CDH W_tot W_sub B : ℕ}
    (hC : 1 ≤ C_CDH)
    (hQ : 1 ≤ Q_CDH)
    (hWsub : 0 < W_sub)
    (h : (r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) ∨ (r ≤ B ∧ B ≤ W_sub ^ 2 ∧ W_sub ≤ W_tot)) :
    r ≤ W_tot ^ 2 ∧ ((r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) → Q_CDH ^ 2 * r ≤ W_tot ^ 2) := by
  have h_main : r ≤ W_tot ^ 2 := by
    cases h with
    | inl h_oracle =>
      -- Oracle branch: no sub-square-root CDH oracle exists.
      have h₁ : r ≤ C_CDH ^ 2 := h_oracle.1
      have h₂ : Q_CDH * C_CDH ≤ W_tot := h_oracle.2
      -- Square the inequality Q_CDH * C_CDH ≤ W_tot.
      have h₃ : (Q_CDH * C_CDH) ^ 2 ≤ W_tot ^ 2 := by
        have h₄ : Q_CDH * C_CDH ≤ W_tot := h₂
        have h₅ : ∃ d : ℕ, W_tot = Q_CDH * C_CDH + d := by
          use W_tot - (Q_CDH * C_CDH)
          have h₅₁ : Q_CDH * C_CDH + (W_tot - Q_CDH * C_CDH) = W_tot := by
            have h₅₂ : Q_CDH * C_CDH ≤ W_tot := h₄
            omega
          omega
        obtain ⟨d, hd⟩ := h₅
        have h₆ : 0 ≤ Q_CDH * C_CDH := by positivity
        have h₇ : 0 ≤ d := by positivity
        have h₈ : (Q_CDH * C_CDH) ^ 2 ≤ (Q_CDH * C_CDH + d) ^ 2 := by
          nlinarith [mul_self_nonneg d, mul_nonneg h₆ h₇, mul_nonneg h₆ h₆]
        calc
          (Q_CDH * C_CDH) ^ 2 ≤ (Q_CDH * C_CDH + d) ^ 2 := h₈
          _ = W_tot ^ 2 := by rw [hd]
      have h₄ : Q_CDH ^ 2 * C_CDH ^ 2 = (Q_CDH * C_CDH) ^ 2 := by ring
      have h₅ : Q_CDH ^ 2 * C_CDH ^ 2 ≤ W_tot ^ 2 := by linarith
      have h₆ : Q_CDH ^ 2 * r ≤ Q_CDH ^ 2 * C_CDH ^ 2 := by
        calc
          Q_CDH ^ 2 * r = r * Q_CDH ^ 2 := by ring
          _ ≤ C_CDH ^ 2 * Q_CDH ^ 2 := by
            exact Nat.mul_le_mul_right (Q_CDH ^ 2) h₁
          _ = Q_CDH ^ 2 * C_CDH ^ 2 := by ring
      have h₇ : Q_CDH ^ 2 * r ≤ W_tot ^ 2 := by linarith
      have h₈ : r ≤ Q_CDH ^ 2 * r := by
        have h₈₁ : 1 ≤ Q_CDH ^ 2 := by
          have h₈₂ : 1 ≤ Q_CDH := hQ
          nlinarith
        nlinarith
      have h₉ : r ≤ W_tot ^ 2 := by linarith
      exact h₉
    | inr h_smooth =>
      -- Smoothness branch: no B-smooth auxiliary curve with B < r is available.
      have h₁ : r ≤ B := h_smooth.1
      have h₂ : B ≤ W_sub ^ 2 := h_smooth.2.1
      have h₃ : W_sub ≤ W_tot := h_smooth.2.2
      have h₄ : W_sub ^ 2 ≤ W_tot ^ 2 := by
        have h₅ : W_sub ≤ W_tot := h₃
        have h₆ : ∃ d : ℕ, W_tot = W_sub + d := by
          use W_tot - W_sub
          have h₆₁ : W_sub + (W_tot - W_sub) = W_tot := by
            have h₆₂ : W_sub ≤ W_tot := h₅
            omega
          omega
        obtain ⟨d, hd⟩ := h₆
        have h₇ : 0 ≤ W_sub := by positivity
        have h₈ : 0 ≤ d := by positivity
        have h₉ : W_sub ^ 2 ≤ (W_sub + d) ^ 2 := by
          nlinarith [mul_self_nonneg d, mul_nonneg h₇ h₈, mul_nonneg h₇ h₇]
        calc
          W_sub ^ 2 ≤ (W_sub + d) ^ 2 := h₉
          _ = W_tot ^ 2 := by rw [hd]
      have h₅ : B ≤ W_tot ^ 2 := by linarith
      have h₆ : r ≤ W_tot ^ 2 := by linarith
      exact h₆

  have h_oracle_impl :
      (r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) → Q_CDH ^ 2 * r ≤ W_tot ^ 2 := by
    intro h_oracle
    have h₁ : r ≤ C_CDH ^ 2 := h_oracle.1
    have h₂ : Q_CDH * C_CDH ≤ W_tot := h_oracle.2
    have h₃ : (Q_CDH * C_CDH) ^ 2 ≤ W_tot ^ 2 := by
      have h₄ : Q_CDH * C_CDH ≤ W_tot := h₂
      have h₅ : ∃ d : ℕ, W_tot = Q_CDH * C_CDH + d := by
        use W_tot - (Q_CDH * C_CDH)
        have h₅₁ : Q_CDH * C_CDH + (W_tot - Q_CDH * C_CDH) = W_tot := by
          have h₅₂ : Q_CDH * C_CDH ≤ W_tot := h₄
          omega
        omega
      obtain ⟨d, hd⟩ := h₅
      have h₆ : 0 ≤ Q_CDH * C_CDH := by positivity
      have h₇ : 0 ≤ d := by positivity
      have h₈ : (Q_CDH * C_CDH) ^ 2 ≤ (Q_CDH * C_CDH + d) ^ 2 := by
        nlinarith [mul_self_nonneg d, mul_nonneg h₆ h₇, mul_nonneg h₆ h₆]
      calc
        (Q_CDH * C_CDH) ^ 2 ≤ (Q_CDH * C_CDH + d) ^ 2 := h₈
        _ = W_tot ^ 2 := by rw [hd]
    have h₄ : Q_CDH ^ 2 * C_CDH ^ 2 = (Q_CDH * C_CDH) ^ 2 := by ring
    have h₅ : Q_CDH ^ 2 * C_CDH ^ 2 ≤ W_tot ^ 2 := by linarith
    have h₆ : Q_CDH ^ 2 * r ≤ Q_CDH ^ 2 * C_CDH ^ 2 := by
        calc
          Q_CDH ^ 2 * r = r * Q_CDH ^ 2 := by ring
          _ ≤ C_CDH ^ 2 * Q_CDH ^ 2 := by
            exact Nat.mul_le_mul_right (Q_CDH ^ 2) h₁
          _ = Q_CDH ^ 2 * C_CDH ^ 2 := by ring
    have h₇ : Q_CDH ^ 2 * r ≤ W_tot ^ 2 := by linarith
    exact h₇

  exact ⟨h_main, h_oracle_impl⟩
theorem ECDLP.R1129.H3 {r C_CDH Q_CDH W_tot W_sub B : ℕ}
    (hC : 1 ≤ C_CDH)
    (hQ : 1 ≤ Q_CDH)
    (hWsub : 0 < W_sub)
    (h : (r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) ∨ (r ≤ B ∧ B ≤ W_sub ^ 2 ∧ W_sub ≤ W_tot)) :
    r ≤ W_tot ^ 2 := by
  have h₁ : r ≤ W_tot ^ 2 ∧ ((r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) → Q_CDH ^ 2 * r ≤ W_tot ^ 2) :=
    ECDLP.R1129.H3_proof hC hQ hWsub h
  exact h₁.1

theorem ECDLP.R1129.H3_oracle_refinement {r C_CDH Q_CDH W_tot W_sub B : ℕ}
    (hC : 1 ≤ C_CDH)
    (hQ : 1 ≤ Q_CDH)
    (hWsub : 0 < W_sub)
    (horacle : r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) :
    Q_CDH ^ 2 * r ≤ W_tot ^ 2 := by
  have h₁ : (r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) → Q_CDH ^ 2 * r ≤ W_tot ^ 2 := by
    intro h_oracle
    have h₂ : r ≤ C_CDH ^ 2 := h_oracle.1
    have h₃ : Q_CDH * C_CDH ≤ W_tot := h_oracle.2
    have h₄ : (Q_CDH * C_CDH) ^ 2 ≤ W_tot ^ 2 := by
      have h₅ : Q_CDH * C_CDH ≤ W_tot := h₃
      have h₆ : ∃ d : ℕ, W_tot = Q_CDH * C_CDH + d := by
        use W_tot - (Q_CDH * C_CDH)
        have h₆₁ : Q_CDH * C_CDH + (W_tot - Q_CDH * C_CDH) = W_tot := by
          have h₆₂ : Q_CDH * C_CDH ≤ W_tot := h₅
          omega
        omega
      obtain ⟨d, hd⟩ := h₆
      have h₇ : 0 ≤ Q_CDH * C_CDH := by positivity
      have h₈ : 0 ≤ d := by positivity
      have h₉ : (Q_CDH * C_CDH) ^ 2 ≤ (Q_CDH * C_CDH + d) ^ 2 := by
        nlinarith [mul_self_nonneg d, mul_nonneg h₇ h₈, mul_nonneg h₇ h₇]
      calc
        (Q_CDH * C_CDH) ^ 2 ≤ (Q_CDH * C_CDH + d) ^ 2 := h₉
        _ = W_tot ^ 2 := by rw [hd]
    have h₅ : Q_CDH ^ 2 * C_CDH ^ 2 = (Q_CDH * C_CDH) ^ 2 := by ring
    have h₆ : Q_CDH ^ 2 * C_CDH ^ 2 ≤ W_tot ^ 2 := by linarith
    have h₇ : Q_CDH ^ 2 * r ≤ Q_CDH ^ 2 * C_CDH ^ 2 := by
        calc
          Q_CDH ^ 2 * r = r * Q_CDH ^ 2 := by ring
          _ ≤ C_CDH ^ 2 * Q_CDH ^ 2 := by
            exact Nat.mul_le_mul_right (Q_CDH ^ 2) h₂
          _ = Q_CDH ^ 2 * C_CDH ^ 2 := by ring
    have h₈ : Q_CDH ^ 2 * r ≤ W_tot ^ 2 := by linarith
    exact h₈
  have h₂ : Q_CDH ^ 2 * r ≤ W_tot ^ 2 := h₁ horacle
  exact h₂

theorem ECDLP.R1129.main {r C_CDH Q_CDH W_tot W_sub B : ℕ}
    (hC : 1 ≤ C_CDH)
    (hQ : 1 ≤ Q_CDH)
    (hWsub : 0 < W_sub)
    (h : (r ≤ C_CDH ^ 2 ∧ Q_CDH * C_CDH ≤ W_tot) ∨ (r ≤ B ∧ B ≤ W_sub ^ 2 ∧ W_sub ≤ W_tot)) :
    r ≤ W_tot ^ 2 := by
  have h₁ : r ≤ W_tot ^ 2 := ECDLP.R1129.H3 hC hQ hWsub h
  exact h₁
