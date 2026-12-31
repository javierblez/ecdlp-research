import Mathlib
import Mathlib.Tactic

open Nat

/-
# ECDLP.R1116.H3: Endomorphism-Evaluation Cancellation for Equivalence-Class Quotients

Let `E / F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0`) have a prime-order
subgroup `⟨P⟩` of order `r`, and let `ψ` be a non-automorphism endomorphism of evaluation
cost `C_ψ` per step whose orbits on `⟨P⟩` have size `m ≥ 1`. Suppose a quotient search
takes `W_steps` steps with orbit-count conservation `m * W_steps^2 ≥ r - 1` and total
work `W_eval ≥ C_ψ * W_steps`. Then:

* (conservation) `m * W_eval^2 ≥ C_ψ^2 * (r - 1)`;
* (collapse) if `C_ψ^2 ≥ m` then `W_eval^2 ≥ r - 1`, i.e. the endomorphism-evaluation
  overhead exactly cancels the orbit-size speedup and the general `Ω(√r)` floor is
  recovered.

Proof sketch (all over `ℕ`):
  `W_eval ≥ C_ψ * W_steps` ⇒ `W_eval^2 ≥ C_ψ^2 * W_steps^2` ⇒
  `m * W_eval^2 ≥ C_ψ^2 * (m * W_steps^2) ≥ C_ψ^2 * (r - 1)`.
  If `C_ψ^2 ≥ m` then `m * W_eval^2 ≥ m * (r - 1)`, and cancelling the positive
  factor `m ≥ 1` gives `W_eval^2 ≥ r - 1`.

This is the formal counterpart of R1116 Step 3 (T-10702); see
`wiki:domain-general-ecdlp` (D-05) for the reduction wave context.
-/

namespace ECDLP.R1116

/-- `ECDLP.R1116.H3`: endomorphism-evaluation conservation `m * W_eval^2 ≥ C_ψ^2 * (r - 1)`
together with the collapse `C_ψ^2 ≥ m → W_eval^2 ≥ r - 1`. -/
theorem H3 (m WSteps Cψ Weval r : ℕ)
    (hm_pos : 1 ≤ m)
    (horbit : m * WSteps * WSteps ≥ r - 1)
    (hwork : Weval ≥ Cψ * WSteps) :
    (m * Weval * Weval ≥ Cψ * Cψ * (r - 1)) ∧
    (Cψ * Cψ ≥ m → Weval * Weval ≥ r - 1) := by
  have h₁ : Weval * Weval ≥ (Cψ * WSteps) * Weval := by
    -- `Weval ≥ C_ψ * W_steps`, multiply on the left by `Weval`.
    have h₁₁ : (Cψ * WSteps) * Weval ≤ Weval * Weval := by
      calc
        (Cψ * WSteps) * Weval = Weval * (Cψ * WSteps) := by ring
        _ ≤ Weval * Weval := Nat.mul_le_mul_left Weval hwork
    linarith
  have h₂ : (Cψ * WSteps) * Weval ≥ (Cψ * WSteps) * (Cψ * WSteps) := by
    -- `C_ψ * W_steps ≤ Weval`, multiply on the left by `C_ψ * W_steps`.
    have h₂₁ : (Cψ * WSteps) * (Cψ * WSteps) ≤ (Cψ * WSteps) * Weval := by
      exact Nat.mul_le_mul_left (Cψ * WSteps) hwork
    linarith
  have h₃ : Weval * Weval ≥ (Cψ * WSteps) * (Cψ * WSteps) := by
    linarith
  have h₄ : m * Weval * Weval ≥ m * ((Cψ * WSteps) * (Cψ * WSteps)) := by
    calc
      m * Weval * Weval = m * (Weval * Weval) := by ring
      _ ≥ m * ((Cψ * WSteps) * (Cψ * WSteps)) := by
        exact Nat.mul_le_mul_left m h₃
  have h₅ : m * ((Cψ * WSteps) * (Cψ * WSteps)) = Cψ * Cψ * (m * WSteps * WSteps) := by
    ring
  have h₆ : m * Weval * Weval ≥ Cψ * Cψ * (m * WSteps * WSteps) := by
    linarith
  have h₇ : Cψ * Cψ * (m * WSteps * WSteps) ≥ Cψ * Cψ * (r - 1) := by
    have h₇₁ : (r - 1 : ℕ) ≤ m * WSteps * WSteps := by linarith
    exact Nat.mul_le_mul_left (Cψ * Cψ) h₇₁
  have h₈ : m * Weval * Weval ≥ Cψ * Cψ * (r - 1) := by
    linarith
  constructor
  · -- Conservation: `m * W_eval^2 ≥ C_ψ^2 * (r - 1)`.
    exact h₈
  · -- Collapse: if `C_ψ^2 ≥ m` then `W_eval^2 ≥ r - 1`.
    intro hC
    have h₉ : m * (r - 1) ≤ Cψ * Cψ * (r - 1) := by
      calc
        m * (r - 1) = (r - 1) * m := by ring
        _ ≤ (r - 1) * (Cψ * Cψ) := Nat.mul_le_mul_left (r - 1) hC
        _ = (Cψ * Cψ) * (r - 1) := by ring
    have h₁₀ : m * (r - 1) ≤ m * Weval * Weval := by
      have h₁₀₁ : Cψ * Cψ * (r - 1) ≤ m * Weval * Weval := by linarith [h₈]
      calc
        m * (r - 1) ≤ Cψ * Cψ * (r - 1) := h₉
        _ ≤ m * Weval * Weval := h₁₀₁
    -- Cancel the positive factor `m ≥ 1`: if `Weval * Weval < r - 1`, then
    -- `(Weval * Weval).succ ≤ r - 1`, hence `m * Weval * Weval < m * (r - 1)`,
    -- contradicting `h₁₀`.
    have h₁₁ : r - 1 ≤ Weval * Weval := by
      by_contra! h₁₁
      have h₁₂ : (Weval * Weval).succ ≤ r - 1 := by
        by_contra h₁₂
        have h₁₃ : (r - 1 : ℕ) < (Weval * Weval).succ := by omega
        have h₁₄ : (r - 1 : ℕ) ≤ Weval * Weval := by
          rw [Nat.lt_succ_iff] at h₁₃
          linarith
        contradiction
      have h₁₃ : m * (Weval * Weval).succ ≤ m * (r - 1) := Nat.mul_le_mul_left m h₁₂
      have h₁₄ : m * Weval * Weval < m * (Weval * Weval).succ := by
        have h₁₅ : 0 < m := by linarith
        have h₁₆ : m * (Weval * Weval + 1) = m * Weval * Weval + m := by ring
        rw [h₁₆]
        have h₁₇ : m * Weval * Weval < m * Weval * Weval + m := by
          have h₁₈ : m * Weval * Weval < m * Weval * Weval + 1 := Nat.lt_succ_self _
          have h₁₉ : m * Weval * Weval + 1 ≤ m * Weval * Weval + m := by
            exact Nat.add_le_add_left hm_pos (m * Weval * Weval)
          calc
            m * Weval * Weval < m * Weval * Weval + 1 := h₁₈
            _ ≤ m * Weval * Weval + m := h₁₉
        exact h₁₇
      have h₁₅ : m * Weval * Weval < m * (r - 1) := by
        calc
          m * Weval * Weval < m * (Weval * Weval + 1) := by exact h₁₄
          _ ≤ m * (r - 1) := by exact h₁₃
      have h₁₆ : False := by
        have h₁₆₁ : m * Weval * Weval + 1 ≤ m * (r - 1) := by
          exact Nat.succ_le_of_lt h₁₅
        have h₁₆₂ : m * (r - 1) ≤ m * Weval * Weval := h₁₀
        have h₁₆₃ : m * Weval * Weval + 1 ≤ m * Weval * Weval := by
          calc
            m * Weval * Weval + 1 ≤ m * (r - 1) := h₁₆₁
            _ ≤ m * Weval * Weval := h₁₆₂
        have h₁₆₄ : m * Weval * Weval < m * Weval * Weval := by
          calc
            m * Weval * Weval < m * Weval * Weval + 1 := Nat.lt_succ_self _
            _ ≤ m * Weval * Weval := h₁₆₃
        exact Nat.lt_irrefl (m * Weval * Weval) h₁₆₄
      exact h₁₆
    exact h₁₁

/-- Alias matching the reduction branch main label. -/
theorem main (m WSteps Cψ Weval r : ℕ)
    (hm_pos : 1 ≤ m)
    (horbit : m * WSteps * WSteps ≥ r - 1)
    (hwork : Weval ≥ Cψ * WSteps) :
    (m * Weval * Weval ≥ Cψ * Cψ * (r - 1)) ∧
    (Cψ * Cψ ≥ m → Weval * Weval ≥ r - 1) :=
  H3 m WSteps Cψ Weval r hm_pos horbit hwork

/-- Root alias for the reduction branch. -/
theorem ECDLP_R1116_H3 (m WSteps Cψ Weval r : ℕ)
    (hm_pos : 1 ≤ m)
    (horbit : m * WSteps * WSteps ≥ r - 1)
    (hwork : Weval ≥ Cψ * WSteps) :
    (m * Weval * Weval ≥ Cψ * Cψ * (r - 1)) ∧
    (Cψ * Cψ ≥ m → Weval * Weval ≥ r - 1) :=
  H3 m WSteps Cψ Weval r hm_pos horbit hwork

end ECDLP.R1116
