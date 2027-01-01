import Mathlib

namespace ECDLP.R1126

/-- Monte Carlo Amplification & Independent-Trial Work Conservation

This module proves that amplifying a low-probability Monte Carlo solver via $K$ independent trials
strictly worsens total work by $\sqrt{K}$ rather than breaking the $\Omega(\sqrt{r})$ barrier.

We work in the Shoup Generic Group Model (GGM) where a randomized generic solver makes $Q$ queries
per trial with success probability $\varepsilon = e_{\mathrm{num}} / e_{\mathrm{den}}$ obeying the
pairwise-collision bound $2 e_{\mathrm{num}} r \le e_{\mathrm{den}} Q^2$. The solver is amplified
via $K \ge 1$ independent trials to reach the union-bound threshold $e_{\mathrm{den}} \le K e_{\mathrm{num}}$
($K \varepsilon \ge 1$) with total work $W_{\mathrm{tot}} \ge K Q$.

We prove that for all $r, Q, K, e_{\mathrm{num}}, e_{\mathrm{den}}, W_{\mathrm{tot}} \in \mathbb{N}$ satisfying
$1 \le e_{\mathrm{num}}$, $1 \le K$, $2 e_{\mathrm{num}} r \le e_{\mathrm{den}} Q^2$, $e_{\mathrm{den}} \le K e_{\mathrm{num}}$,
and $K Q \le W_{\mathrm{tot}}$, we have $2 r \le K Q^2$, $2 K r \le W_{\mathrm{tot}}^2$, and $2 r \le W_{\mathrm{tot}}^2$.

This establishes that running $K \approx 1/\varepsilon$ low-probability trials strictly worsens
total work by $\sqrt{K}$ rather than breaking $\Omega(\sqrt{r})$.
-/

theorem H2 (r Q K e_num e_den W_tot : ℕ)
    (h_e_num : 1 ≤ e_num)
    (h_K : 1 ≤ K)
    (h_main : 2 * e_num * r ≤ e_den * Q * Q)
    (h_union : e_den ≤ K * e_num)
    (h_work : K * Q ≤ W_tot)
    : 2 * r ≤ K * Q * Q ∧ 2 * K * r ≤ W_tot * W_tot ∧ 2 * r ≤ W_tot * W_tot := by
  have h₁ : 2 * r ≤ K * Q * Q := by
    have h₁₁ : 2 * e_num * r ≤ e_den * Q * Q := h_main
    have h₁₂ : e_den ≤ K * e_num := h_union
    have h₁₃ : 0 < e_num := by linarith
    have h₁₄ : 0 < K := by linarith
    -- Multiply the union bound by Q^2 to get e_den * Q^2 ≤ K * e_num * Q^2
    have h₁₅ : e_den * Q * Q ≤ K * e_num * Q * Q := by
      have h₁₅₁ : e_den * Q * Q ≤ (K * e_num) * Q * Q := by
        have h₁₅₂ : e_den ≤ K * e_num := h_union
        have h₁₅₃ : e_den * Q * Q ≤ (K * e_num) * Q * Q := by
          calc
            e_den * Q * Q = e_den * (Q * Q) := by ring
            _ ≤ (K * e_num) * (Q * Q) := by
              gcongr
            _ = (K * e_num) * Q * Q := by ring
        exact h₁₅₃
      calc
        e_den * Q * Q ≤ (K * e_num) * Q * Q := h₁₅₁
        _ = K * e_num * Q * Q := by ring
    -- Combine with the main inequality: 2 * e_num * r ≤ e_den * Q^2 ≤ K * e_num * Q^2
    have h₁₆ : 2 * e_num * r ≤ K * e_num * Q * Q := by
      calc
        2 * e_num * r ≤ e_den * Q * Q := h₁₁
        _ ≤ K * e_num * Q * Q := h₁₅
    -- Cancel e_num (positive) from both sides: 2 * r ≤ K * Q^2
    have h₁₇ : 2 * r ≤ K * Q * Q := by
      have h₁₇₁ : 2 * e_num * r ≤ K * e_num * Q * Q := h₁₆
      have h₁₇₂ : 2 * e_num * r = e_num * (2 * r) := by ring
      have h₁₇₃ : K * e_num * Q * Q = e_num * (K * Q * Q) := by ring
      have h₁₇₄ : e_num * (2 * r) ≤ e_num * (K * Q * Q) := by
        calc
          e_num * (2 * r) = 2 * e_num * r := by ring
          _ ≤ K * e_num * Q * Q := h₁₆
          _ = e_num * (K * Q * Q) := by ring
      have h₁₇₅ : 2 * r ≤ K * Q * Q := by
        -- Since e_num > 0, we can cancel it
        have h₁₇₆ : 0 < e_num := by linarith
        nlinarith
      exact h₁₇₅
    exact h₁₇
  
  have h₂ : 2 * K * r ≤ W_tot * W_tot := by
    have h₂₁ : 2 * r ≤ K * Q * Q := h₁
    have h₂₂ : K * Q ≤ W_tot := h_work
    have h₂₃ : 0 < K := by linarith
    -- Multiply h₁ by K: 2 * K * r ≤ K * K * Q * Q = (K * Q)^2
    have h₂₄ : 2 * K * r ≤ K * Q * (K * Q) := by
      have h₂₄₁ : 2 * r ≤ K * Q * Q := h₁
      have h₂₄₂ : 2 * K * r = K * (2 * r) := by ring
      have h₂₄₃ : K * (2 * r) ≤ K * (K * Q * Q) := by
        exact Nat.mul_le_mul_left K h₂₄₁
      have h₂₄₄ : K * (K * Q * Q) = K * Q * (K * Q) := by ring
      calc
        2 * K * r = K * (2 * r) := by ring
        _ ≤ K * (K * Q * Q) := h₂₄₃
        _ = K * Q * (K * Q) := by ring
    -- Since K * Q ≤ W_tot, we have (K * Q)^2 ≤ W_tot^2
    have h₂₅ : K * Q * (K * Q) ≤ W_tot * W_tot := by
      have h₂₅₁ : K * Q ≤ W_tot := h_work
      have h₂₅₂ : K * Q * (K * Q) ≤ W_tot * W_tot := by
        have h₂₅₃ : K * Q * (K * Q) = (K * Q) * (K * Q) := by ring
        have h₂₅₄ : W_tot * W_tot = W_tot * W_tot := by rfl
        have h₂₅₅ : (K * Q) * (K * Q) ≤ W_tot * W_tot := by
          exact Nat.mul_le_mul_left (K * Q) h₂₅₁ |>.trans (Nat.mul_le_mul_right W_tot h₂₅₁)
        calc
          K * Q * (K * Q) = (K * Q) * (K * Q) := by ring
          _ ≤ W_tot * W_tot := h₂₅₅
      exact h₂₅₂
    -- Combine: 2 * K * r ≤ (K * Q)^2 ≤ W_tot^2
    calc
      2 * K * r ≤ K * Q * (K * Q) := h₂₄
      _ ≤ W_tot * W_tot := h₂₅
  
  have h₃ : 2 * r ≤ W_tot * W_tot := by
    have h₃₁ : 2 * r ≤ K * Q * Q := h₁
    have h₃₂ : K * Q ≤ W_tot := h_work
    have h₃₃ : K * Q * Q ≤ W_tot * W_tot := by
      have h₃₃₁ : K * Q ≤ W_tot := h_work
      have h₃₃₂ : K * Q * Q ≤ W_tot * W_tot := by
        have h₃₃₃ : Q ≤ W_tot := by
          nlinarith
        nlinarith
      exact h₃₃₂
    calc
      2 * r ≤ K * Q * Q := h₃₁
      _ ≤ W_tot * W_tot := h₃₃
  
  exact ⟨h₁, h₂, h₃⟩

theorem prove_H2 (r Q K e_num e_den W_tot : ℕ)
    (h_e_num : 1 ≤ e_num)
    (h_K : 1 ≤ K)
    (h_main : 2 * e_num * r ≤ e_den * Q * Q)
    (h_union : e_den ≤ K * e_num)
    (h_work : K * Q ≤ W_tot)
    : 2 * r ≤ K * Q * Q ∧ 2 * K * r ≤ W_tot * W_tot ∧ 2 * r ≤ W_tot * W_tot := by
  exact H2 r Q K e_num e_den W_tot h_e_num h_K h_main h_union h_work

theorem main (r Q K e_num e_den W_tot : ℕ)
    (h_e_num : 1 ≤ e_num)
    (h_K : 1 ≤ K)
    (h_main : 2 * e_num * r ≤ e_den * Q * Q)
    (h_union : e_den ≤ K * e_num)
    (h_work : K * Q ≤ W_tot)
    : 2 * r ≤ K * Q * Q ∧ 2 * K * r ≤ W_tot * W_tot ∧ 2 * r ≤ W_tot * W_tot := by
  exact H2 r Q K e_num e_den W_tot h_e_num h_K h_main h_union h_work

theorem ECDLP_R1126_H2 (r Q K e_num e_den W_tot : ℕ)
    (h_e_num : 1 ≤ e_num)
    (h_K : 1 ≤ K)
    (h_main : 2 * e_num * r ≤ e_den * Q * Q)
    (h_union : e_den ≤ K * e_num)
    (h_work : K * Q ≤ W_tot)
    : 2 * r ≤ K * Q * Q ∧ 2 * K * r ≤ W_tot * W_tot ∧ 2 * r ≤ W_tot * W_tot := by
  exact H2 r Q K e_num e_den W_tot h_e_num h_K h_main h_union h_work

end ECDLP.R1126