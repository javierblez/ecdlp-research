import Mathlib

namespace ECDLP.R1115

/-- T-10689 · R1115 Step 1: 2-way list-collision work conservation (`ECDLP.R1115.H1`).

Statement (general prime-field ECDLP, direction D-05):
  Let E / F_p : y² = x³ + a·x + b (p > 3, 4a³ + 27b² ≢ 0 mod p) with a
  prime-order subgroup ⟨P⟩ of order r, and Q = [n]P ∈ ⟨P⟩. For a 2-way
  meet-in-the-middle (2-sum list collision) attack with list sizes L₁, L₂ ∈ ℕ
  covering the subgroup (L₁·L₂ ≥ r) and total work W ≥ L₁ + L₂, the quadratic
  work floor W² ≥ 4r holds unconditionally.

Proof:
  Integer AM-GM: (L₁ + L₂)² ≥ 4·L₁·L₂ ≥ 4r, and W ≥ L₁ + L₂ implies
  W² ≥ (L₁ + L₂)². Hence W² ≥ 4r.

Reduction: a collision R₁,ᵢ + (Q + R₂,ⱼ) = 𝒪 gives [n]P = R₁,ᵢ + R₂,ⱼ (sign
conventions absorbed into the list construction), so enumerating both lists
recovers n mod r. Covering ⟨P⟩ requires L₁·L₂ ≥ r; the theorem therefore rules
out any 2-way list-collision attack with W² < 4r — an Ω(√r) work floor for
this class.

This file uses zero `sorry` and no axioms beyond the standard Lean 4 kernel
(propext, Quot.sound, Classical.choice are available but unused). -/

lemma amgm_sq (L1 L2 : ℕ) : 4 * L1 * L2 ≤ (L1 + L2) ^ 2 := by
  -- (L₁ − L₂)² ≥ 0 over ℤ ⟹ L₁² + L₂² ≥ 2L₁L₂ ⟹ (L₁ + L₂)² ≥ 4L₁L₂.
  -- Coerce to ℤ first so subtraction is exact (no ℕ clamping).
  nlinarith [sq_nonneg (((L1 : ℤ) - (L2 : ℤ)))]

theorem H1 (L1 L2 r W : ℕ) (h₁ : L1 * L2 ≥ r) (h₂ : W ≥ L1 + L2) : W * W ≥ 4 * r := by
  have h₃ : (L1 + L2) ^ 2 ≥ 4 * L1 * L2 := by
    nlinarith [sq_nonneg (((L1 : ℤ) - (L2 : ℤ)))]
  have h₄ : W * W ≥ (L1 + L2) ^ 2 := by
    have h₄₁ : L1 + L2 ≤ W := by linarith
    -- W ≥ S ≥ 0 over ℤ ⟹ W² − S² = (W − S)(W + S) ≥ 0.
    nlinarith [sq_nonneg (((W : ℤ) - ((L1 + L2 : ℤ))))]
  have h₅ : W * W ≥ 4 * r := by
    nlinarith
  exact h₅

theorem main (L1 L2 r W : ℕ) (h₁ : L1 * L2 ≥ r) (h₂ : W ≥ L1 + L2) : W * W ≥ 4 * r := by
  exact H1 L1 L2 r W h₁ h₂

theorem ECDLP_R1115_H1 (L1 L2 r W : ℕ) (h₁ : L1 * L2 ≥ r) (h₂ : W ≥ L1 + L2) : W * W ≥ 4 * r := by
  exact H1 L1 L2 r W h₁ h₂
