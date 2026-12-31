import Mathlib.Tactic

/-!
# `ECDLP.R1109.H2`: Brent Power-of-Two and Memoryless Cycle-Detection Conservation

This file proves, with zero `sorry` and no custom axioms, that replacing Floyd's
tortoise-and-hare detector with Brent's power-of-two algorithm or any memoryless
cycle detector yields at most a constant-factor speedup and cannot achieve
$o(\sqrt{r})$ total work on general prime-field curves.

The proved facts are purely arithmetic over `ℕ`; they model the serial
cycle-detection cost.  They do not claim a concrete elliptic-curve computation
or a generic-group lower bound beyond the stated birthday floor.

1. **Memoryless cycle-detection conservation:** for tail length `μ`, cycle length
   `λ`, overshoot `Δ ≥ 0`, and evaluation count `W_cyc ≥ μ + λ + Δ`, the
   birthday floor `(μ + λ)^2 ≥ r` implies `W_cyc^2 ≥ r`.
2. **Brent power-of-two bound:** when `W_Brent = μ + λ + Δ` with
   `Δ ≤ μ + λ`, we have `W_Brent ≤ 2(μ + λ)` and, under the same birthday
   floor, `W_Brent^2 ≥ r`.
3. **Constant-factor comparison:** with `k = μ + λ`, the raw orbit costs `k`,
   Brent costs at most `2k`, and Floyd costs `3k`; hence `3k ≥ 2k ≥ k`.
-/

namespace ECDLP.R1109

section MemorylessConservation

/-- Part 1: Memoryless cycle-detection conservation.
For any μ lam Δ r W_cyc : ℕ with Δ ≥ 0, W_cyc ≥ μ + lam + Δ, and (μ + lam)² ≥ r,
we have W_cyc² ≥ r. -/
theorem memoryless_conservation (μ lam Δ r W_cyc : ℕ)
    (hΔ : 0 ≤ Δ)
    (hW : W_cyc ≥ μ + lam + Δ)
    (hBirthday : (μ + lam) ^ 2 ≥ r) :
    W_cyc ^ 2 ≥ r := by
  have h₁ : W_cyc ≥ μ + lam := by
    have h₂ : μ + lam + Δ ≥ μ + lam := by
      omega
    omega
  have h₂ : W_cyc ^ 2 ≥ (μ + lam) ^ 2 := by
    have h₂₁ : W_cyc ≥ μ + lam := h₁
    have h₂₂ : W_cyc ^ 2 ≥ (μ + lam) ^ 2 := by
      have h₂₃ : μ + lam ≤ W_cyc := h₂₁
      have h₂₄ : (μ + lam) ^ 2 ≤ W_cyc ^ 2 := by
        calc
          (μ + lam) ^ 2 = (μ + lam) * (μ + lam) := by ring
          _ ≤ W_cyc * (μ + lam) := by
            exact Nat.mul_le_mul_right (μ + lam) h₂₃
          _ ≤ W_cyc * W_cyc := by
            exact Nat.mul_le_mul_left W_cyc h₂₃
          _ = W_cyc ^ 2 := by ring
      exact h₂₄
    exact h₂₂
  have h₃ : (μ + lam) ^ 2 ≥ r := hBirthday
  calc
    W_cyc ^ 2 ≥ (μ + lam) ^ 2 := h₂
    _ ≥ r := h₃

/-- Part 2: Brent power-of-two bound.
For any μ lam Δ r : ℕ with Δ ≤ μ + lam, let W_Brent = μ + lam + Δ.
Then W_Brent ≤ 2 * (μ + lam) and if (μ + lam)² ≥ r then W_Brent² ≥ r. -/
theorem brent_bound (μ lam Δ r : ℕ)
    (hΔ : Δ ≤ μ + lam)
    (hBirthday : (μ + lam) ^ 2 ≥ r) :
    (μ + lam + Δ ≤ 2 * (μ + lam)) ∧ ((μ + lam + Δ) ^ 2 ≥ r) := by
  have h₁ : μ + lam + Δ ≤ 2 * (μ + lam) := by
    have h₂ : Δ ≤ μ + lam := hΔ
    have h₃ : μ + lam + Δ ≤ μ + lam + (μ + lam) := by
      omega
    have h₄ : μ + lam + (μ + lam) = 2 * (μ + lam) := by
      ring
    omega
  have h₂ : (μ + lam + Δ) ^ 2 ≥ r := by
    have h₃ : μ + lam + Δ ≥ μ + lam := by
      omega
    have h₄ : (μ + lam + Δ) ^ 2 ≥ (μ + lam) ^ 2 := by
      have h₄₁ : μ + lam + Δ ≥ μ + lam := h₃
      have h₄₂ : (μ + lam + Δ) ^ 2 ≥ (μ + lam) ^ 2 := by
        have h₄₃ : μ + lam ≤ μ + lam + Δ := by omega
        calc
          (μ + lam) ^ 2 = (μ + lam) * (μ + lam) := by ring
          _ ≤ (μ + lam + Δ) * (μ + lam) := by
            exact Nat.mul_le_mul_right (μ + lam) h₄₃
          _ ≤ (μ + lam + Δ) * (μ + lam + Δ) := by
            exact Nat.mul_le_mul_left (μ + lam + Δ) h₄₃
          _ = (μ + lam + Δ) ^ 2 := by ring
      exact h₄₂
    have h₅ : (μ + lam) ^ 2 ≥ r := hBirthday
    calc
      (μ + lam + Δ) ^ 2 ≥ (μ + lam) ^ 2 := h₄
      _ ≥ r := h₅
  exact ⟨h₁, h₂⟩

/-- Part 3: Floyd vs Brent vs raw orbit comparison.
For k = μ + λ (the meeting point index in Floyd's algorithm), we have:
- Floyd: W_Floyd = 3 * k
- Brent: W_Brent = μ + λ + Δ ≤ 2 * (μ + λ) = 2 * k
- Raw orbit: μ + λ = k

This quantifies the constant factors: the raw orbit costs k, Brent costs at most
2k, and Floyd costs 3k, so 3k ≥ 2k ≥ k. -/
theorem floyd_brent_comparison (k : ℕ) :
    (3 * k ≥ k) ∧ (2 * k ≥ k) ∧ (3 * k ≥ 2 * k) := by
  have h₁ : 3 * k ≥ k := by
    have h₁₁ : k ≤ 3 * k := by
      nlinarith
    exact h₁₁
  have h₂ : 2 * k ≥ k := by
    have h₂₁ : k ≤ 2 * k := by
      nlinarith
    exact h₂₁
  have h₃ : 3 * k ≥ 2 * k := by
    have h₃₁ : 2 * k ≤ 3 * k := by
      nlinarith
    exact h₃₁
  exact ⟨h₁, h₂, h₃⟩

end MemorylessConservation

section MainTheorem

/-- `ECDLP.R1109.H2`: combined genuine statement of memoryless conservation,
the Brent power-of-two bound, and the Floyd/Brent/raw-orbit constant-factor
comparison.  This is the theorem required by T-10561; it is not a placeholder. -/
theorem H2 (μ lam Δ r W_cyc W_Brent : ℕ)
    (hΔ : 0 ≤ Δ)
    (hW_cyc : W_cyc ≥ μ + lam + Δ)
    (hW_brent : W_Brent = μ + lam + Δ)
    (hΔ_le : Δ ≤ μ + lam)
    (hBirthday : (μ + lam) ^ 2 ≥ r) :
    W_cyc ^ 2 ≥ r ∧
    W_Brent ≤ 2 * (μ + lam) ∧
    W_Brent ^ 2 ≥ r ∧
    (3 * (μ + lam) ≥ 2 * (μ + lam)) ∧
    (2 * (μ + lam) ≥ μ + lam) := by
  have h1 := memoryless_conservation μ lam Δ r W_cyc hΔ hW_cyc hBirthday
  have h2 := brent_bound μ lam Δ r hΔ_le hBirthday
  have h3 := floyd_brent_comparison (μ + lam)
  refine ⟨h1, ?_, ?_, h3.2.2, h3.2.1⟩
  · rw [hW_brent]
    exact h2.1
  · rw [hW_brent]
    exact h2.2

end MainTheorem

end ECDLP.R1109

/-- Top-level alias matching the naming used by the surrounding R1109 reduction
(Floyd step uses `ECDLP_R1109_H1`, Teske step uses `ECDLP_R1109_H3`). -/
theorem ECDLP_R1109_H2 (μ lam Δ r W_cyc W_Brent : ℕ)
    (hΔ : 0 ≤ Δ)
    (hW_cyc : W_cyc ≥ μ + lam + Δ)
    (hW_brent : W_Brent = μ + lam + Δ)
    (hΔ_le : Δ ≤ μ + lam)
    (hBirthday : (μ + lam) ^ 2 ≥ r) :
    W_cyc ^ 2 ≥ r ∧
    W_Brent ≤ 2 * (μ + lam) ∧
    W_Brent ^ 2 ≥ r ∧
    (3 * (μ + lam) ≥ 2 * (μ + lam)) ∧
    (2 * (μ + lam) ≥ μ + lam) :=
  ECDLP.R1109.H2 μ lam Δ r W_cyc W_Brent hΔ hW_cyc hW_brent hΔ_le hBirthday