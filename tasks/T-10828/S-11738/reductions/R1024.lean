import Mathlib
import Mathlib.Tactic

/-- ECDLP.R1024: $G_6$-quotient Las-Vegas probabilistic amplification work conservation.
For prime-order $j = 0$ CM curves $E_b / \mathbb{F}_p : y^2 = x^3 + b$ ($a = 0$, $p = 2^k - c \equiv 1 \pmod 3$, prime order $r > 3$, cofactor $h = 1$, $G_6 = \langle -1, \phi \rangle$ acting freely on the $r - 1$ non-identity points to form $(r - 1)/6$ orbits), analyze Las-Vegas or bounded-error probabilistic ECDLP solvers that run $K \ge 1$ independent trials of $W$ group steps each with per-trial success probability $p_{\mathrm{num}} / p_{\mathrm{den}}$ ($p_{\mathrm{den}} \ge 1$) bounded by the birthday-collision inequality $p_{\mathrm{num}}(r - 1) \le 6 c W^2 p_{\mathrm{den}}$. This theorem proves that whenever $p_{\mathrm{den}} \le K p_{\mathrm{num}}$ and total work satisfies $W_{\mathrm{amp}} \ge K W$, both $K(r - 1) \le 6 c W_{\mathrm{amp}}^2$ and $r - 1 \le 6 c W_{\mathrm{amp}}^2$ hold, ruling out $o(\sqrt{r})$ speedups via early-abort or probabilistic amplification. -/

theorem ECDLP_R1024_H2 (K W p_num p_den c r W_amp : ℕ)
  (hK : K ≥ 1)
  (hW : W ≥ 1)
  (hp_den : p_den ≥ 1)
  (hr : r ≥ 4)  -- r > 3, so r ≥ 4 as natural numbers
  (h_birthday : p_num * (r - 1) ≤ 6 * c * W ^ 2 * p_den)
  (h_pden_le : p_den ≤ K * p_num)
  (h_Wamp : W_amp ≥ K * W) :
  K * (r - 1) ≤ 6 * c * W_amp ^ 2 ∧ r - 1 ≤ 6 * c * W_amp ^ 2 := by
  have h₁ : K * (r - 1) ≤ 6 * c * W_amp ^ 2 := by
    have h₂ : p_num * (r - 1) ≤ 6 * c * W ^ 2 * p_den := h_birthday
    have h₃ : p_den ≤ K * p_num := h_pden_le
    have h₄ : W_amp ≥ K * W := h_Wamp
    have h₅ : K ≥ 1 := hK
    have h₆ : W ≥ 1 := hW
    have h₇ : p_den ≥ 1 := hp_den
    -- We need to show K * (r - 1) ≤ 6 * c * W_amp ^ 2
    -- From h₂: p_num * (r - 1) ≤ 6 * c * W ^ 2 * p_den
    -- From h₃: p_den ≤ K * p_num
    -- So: p_num * (r - 1) ≤ 6 * c * W ^ 2 * (K * p_num) = K * p_num * 6 * c * W ^ 2
    -- If p_num > 0, we can divide by p_num: (r - 1) ≤ 6 * c * W ^ 2 * K
    -- Then: K * (r - 1) ≤ K * 6 * c * W ^ 2 * K = 6 * c * (K * W) ^ 2
    -- Since W_amp ≥ K * W, we have W_amp ^ 2 ≥ (K * W) ^ 2
    -- So: 6 * c * W_amp ^ 2 ≥ 6 * c * (K * W) ^ 2 ≥ K * (r - 1)
    
    by_cases hp_num_zero : p_num = 0
    · -- Case: p_num = 0
      have h₈ : p_num * (r - 1) = 0 := by simp [hp_num_zero]
      have h₉ : 6 * c * W ^ 2 * p_den ≥ 0 := by positivity
      have h₁₀ : p_den ≤ K * p_num := h₃
      have h₁₁ : p_den ≤ 0 := by
        have h₁₂ : K * p_num = 0 := by simp [hp_num_zero]
        linarith
      have h₁₂ : p_den = 0 := by
        have h₁₃ : p_den ≥ 1 := hp_den
        omega
      simp_all
      <;> nlinarith
    · -- Case: p_num > 0
      have h₈ : p_num ≥ 1 := by
        by_contra h
        have h₉ : p_num = 0 := by
          omega
        contradiction
      -- From h₂: p_num * (r - 1) ≤ 6 * c * W ^ 2 * p_den
      -- From h₃: p_den ≤ K * p_num
      -- So: p_num * (r - 1) ≤ 6 * c * W ^ 2 * (K * p_num) = K * p_num * 6 * c * W ^ 2
      have h₉ : p_num * (r - 1) ≤ 6 * c * W ^ 2 * (K * p_num) := by
        have h₁₀ : 6 * c * W ^ 2 * p_den ≤ 6 * c * W ^ 2 * (K * p_num) := by
          have h₁₁ : p_den ≤ K * p_num := h₃
          have h₁₂ : 6 * c * W ^ 2 ≥ 0 := by positivity
          nlinarith
        linarith
      -- Simplify: p_num * (r - 1) ≤ K * p_num * 6 * c * W ^ 2
      have h₁₀ : p_num * (r - 1) ≤ K * p_num * (6 * c * W ^ 2) := by
        calc
          p_num * (r - 1) ≤ 6 * c * W ^ 2 * (K * p_num) := h₉
          _ = K * p_num * (6 * c * W ^ 2) := by ring
      -- Divide by p_num (since p_num > 0): (r - 1) ≤ K * (6 * c * W ^ 2)
      have h₁₁ : r - 1 ≤ K * (6 * c * W ^ 2) := by
        have h₁₂ : p_num * (r - 1) ≤ K * p_num * (6 * c * W ^ 2) := h₁₀
        have h₁₃ : p_num > 0 := by linarith
        have h₁₄ : r - 1 ≤ K * (6 * c * W ^ 2) := by
          by_contra h
          have h₁₅ : K * (6 * c * W ^ 2) < r - 1 := by omega
          have h₁₆ : p_num * (r - 1) > p_num * (K * (6 * c * W ^ 2)) := by
            have h₁₇ : p_num > 0 := by linarith
            have h₁₈ : r - 1 > K * (6 * c * W ^ 2) := by omega
            nlinarith
          have h₁₉ : p_num * (K * (6 * c * W ^ 2)) = K * p_num * (6 * c * W ^ 2) := by ring
          nlinarith
        exact h₁₄
      -- Multiply by K: K * (r - 1) ≤ K * (K * (6 * c * W ^ 2)) = K ^ 2 * 6 * c * W ^ 2
      have h₁₂ : K * (r - 1) ≤ K * (K * (6 * c * W ^ 2)) := by
        have h₁₃ : r - 1 ≤ K * (6 * c * W ^ 2) := h₁₁
        nlinarith
      have h₁₃ : K * (K * (6 * c * W ^ 2)) = (K * W) ^ 2 * (6 * c) := by
        ring_nf
        <;>
        (try omega) <;>
        (try nlinarith) <;>
        (try ring_nf at * <;> nlinarith)
      have h₁₄ : K * (r - 1) ≤ (K * W) ^ 2 * (6 * c) := by
        calc
          K * (r - 1) ≤ K * (K * (6 * c * W ^ 2)) := h₁₂
          _ = (K * W) ^ 2 * (6 * c) := by
            rw [h₁₃]
            <;> ring_nf
      -- Since W_amp ≥ K * W, we have W_amp ^ 2 ≥ (K * W) ^ 2
      have h₁₅ : (K * W) ^ 2 ≤ W_amp ^ 2 := by
        have h₁₆ : K * W ≤ W_amp := by
          have h₁₇ : W_amp ≥ K * W := h_Wamp
          linarith
        have h₁₇ : 0 ≤ K * W := by positivity
        have h₁₈ : 0 ≤ W_amp := by positivity
        nlinarith
      -- So: 6 * c * W_amp ^ 2 ≥ 6 * c * (K * W) ^ 2 ≥ K * (r - 1)
      have h₁₆ : (K * W) ^ 2 * (6 * c) ≤ W_amp ^ 2 * (6 * c) := by
        have h₁₇ : (K * W) ^ 2 ≤ W_amp ^ 2 := h₁₅
        have h₁₈ : 6 * c ≥ 0 := by positivity
        nlinarith
      have h₁₇ : K * (r - 1) ≤ W_amp ^ 2 * (6 * c) := by
        calc
          K * (r - 1) ≤ (K * W) ^ 2 * (6 * c) := h₁₄
          _ ≤ W_amp ^ 2 * (6 * c) := h₁₆
      have h₁₈ : W_amp ^ 2 * (6 * c) = 6 * c * W_amp ^ 2 := by ring
      rw [h₁₈] at h₁₇
      exact h₁₇
  
  have h₂ : r - 1 ≤ 6 * c * W_amp ^ 2 := by
    have h₃ : K ≥ 1 := hK
    have h₄ : K * (r - 1) ≤ 6 * c * W_amp ^ 2 := h₁
    have h₅ : r - 1 ≤ K * (r - 1) := by
      have h₆ : K ≥ 1 := hK
      have h₇ : r - 1 ≥ 0 := by
        have h₈ : r ≥ 4 := hr
        omega
      nlinarith
    linarith
  
  exact ⟨h₁, h₂⟩