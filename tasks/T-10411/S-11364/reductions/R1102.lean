-- Lean 4 formalization: ECDLP.R1102
-- Short-Interval (Pollard Kangaroo) Reduction, Interval-Splitting Total-Work Conservation,
-- and Full-Range Collapse
--
-- This file combines all three steps of Reduction R1102:
-- H1: Interval-Shift Reduction and Two-Walk Kangaroo AM-GM Bound
-- H2: Multi-Interval Splitting Total-Work Conservation
-- H3: Full-Range Collapse

import Mathlib

namespace ECDLP.R1102

/-- Interval-shift reduction and two-walk kangaroo AM-GM bound (ECDLP.R1102.H1).

For all `a, n, L, T, W : ℕ` with `a ≤ n ≤ a + L` and `T * W ≥ L`:
* `n - a ≤ L` (the shifted scalar lies in the reduced width-`L` window),
* `a + (n - a) = n` (the shift `Q - [a]P = [n - a]P` is lossless over `ℕ`),
* `(T + W) ^ 2 ≥ 4 * L` (the two-walk AM-GM lower bound `T + W ≥ 2 sqrt(L)`). -/
theorem H1 (a n L T W : ℕ)
  (han : a ≤ n)
  (hnL : n ≤ a + L)
  (hTW : T * W ≥ L) :
  n - a ≤ L ∧ a + (n - a) = n ∧ (T + W) ^ 2 ≥ 4 * L := by
  have h₁ : n - a ≤ L := by
    have h₁₁ : n ≤ a + L := hnL
    have h₁₂ : a ≤ n := han
    omega
  
  have h₂ : a + (n - a) = n := by
    have h₂₁ : a ≤ n := han
    have h₂₂ : a + (n - a) = n := by
      have h₂₃ : n = a + (n - a) := by
        rw [← Nat.sub_add_cancel h₂₁]
        <;> omega
      omega
    exact h₂₂
  
  have h₃ : (T + W) ^ 2 ≥ 4 * L := by
    have h₃₁ : T * W ≥ L := hTW
    have h₃₂ : 4 * (T * W) ≤ (T + W) ^ 2 := by
      have h₃₃ : 4 * (T * W) ≤ (T + W) ^ 2 := by
        cases' le_total T W with h h <;>
        simp_all [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        <;>
        (try ring_nf at *) <;>
        (try nlinarith) <;>
        (try omega)
      exact h₃₃
    have h₃₃ : 4 * (T * W) ≥ 4 * L := by
      have h₃₄ : T * W ≥ L := hTW
      have h₃₅ : 4 * (T * W) ≥ 4 * L := by
        exact Nat.mul_le_mul_left 4 h₃₄
      exact h₃₅
    have h₃₄ : (T + W) ^ 2 ≥ 4 * L := by
      calc
        (T + W) ^ 2 ≥ 4 * (T * W) := h₃₂
        _ ≥ 4 * L := h₃₃
    exact h₃₄
  
  exact ⟨h₁, h₂, h₃⟩

/- Compatibility alias for H1 -/
theorem ECDLP_R1102_H1 (a n L T W : ℕ)
  (han : a ≤ n)
  (hnL : n ≤ a + L)
  (hTW : T * W ≥ L) :
  n - a ≤ L ∧ a + (n - a) = n ∧ (T + W) ^ 2 ≥ 4 * L := H1 a n L T W han hnL hTW

/-- Multi-interval splitting total-work conservation (ECDLP.R1102.H2).

For all `M, L, r, w : ℕ` with `M ≥ 1`, `M * L ≥ r`, and `w ^ 2 ≥ 4 * L`:
* `(M * w) ^ 2 ≥ 4 * M * r`
* `(M * w) ^ 2 ≥ 4 * r` -/
theorem H2 (M L r w : ℕ)
  (hM : 1 ≤ M)
  (hML : M * L ≥ r)
  (hw : w ^ 2 ≥ 4 * L) :
  (M * w) ^ 2 ≥ 4 * M * r ∧ (M * w) ^ 2 ≥ 4 * r := by
  have h₁ : (M * w) ^ 2 ≥ 4 * M * r := by
    have h₁₁ : w ^ 2 ≥ 4 * L := hw
    have h₁₂ : M * w ^ 2 ≥ M * (4 * L) := by
      exact Nat.mul_le_mul_left M h₁₁
    have h₁₃ : M * (M * w ^ 2) ≥ M * (M * (4 * L)) := by
      exact Nat.mul_le_mul_left M h₁₂
    have h₁₄ : M * (M * (4 * L)) = 4 * M * (M * L) := by
      ring_nf
      <;>
      simp [mul_assoc, mul_comm, mul_left_comm]
      <;>
      ring_nf
      <;>
      omega
    have h₁₅ : M * (M * w ^ 2) ≥ 4 * M * (M * L) := by
      calc
        M * (M * w ^ 2) ≥ M * (M * (4 * L)) := h₁₃
        _ = 4 * M * (M * L) := by rw [h₁₄]
    have h₁₆ : M * (M * w ^ 2) = (M * w) ^ 2 := by
      ring_nf
      <;>
      simp [mul_assoc, mul_comm, mul_left_comm]
      <;>
      ring_nf
      <;>
      omega
    have h₁₇ : (M * w) ^ 2 ≥ 4 * M * (M * L) := by
      calc
        (M * w) ^ 2 = M * (M * w ^ 2) := by rw [h₁₆]
        _ ≥ 4 * M * (M * L) := h₁₅
    have h₁₈ : 4 * M * (M * L) ≥ 4 * M * r := by
      have h₁₉ : M * L ≥ r := hML
      have h₂₀ : 4 * M * (M * L) ≥ 4 * M * r := by
        exact Nat.mul_le_mul_left (4 * M) h₁₉
      exact h₂₀
    calc
      (M * w) ^ 2 ≥ 4 * M * (M * L) := h₁₇
      _ ≥ 4 * M * r := h₁₈
  have h₂ : (M * w) ^ 2 ≥ 4 * r := by
    have h₂₁ : 1 ≤ M := hM
    have h₂₂ : 4 * r ≤ 4 * M * r := by
      have h₂₃ : r ≤ M * r := by
        nlinarith
      nlinarith
    calc
      (M * w) ^ 2 ≥ 4 * M * r := h₁
      _ ≥ 4 * r := by
        exact h₂₂
  exact ⟨h₁, h₂⟩

/- Compatibility alias for H2 -/
theorem ECDLP_R1102_H2 (M L r w : ℕ)
  (hM : 1 ≤ M)
  (hML : M * L ≥ r)
  (hw : w ^ 2 ≥ 4 * L) :
  (M * w) ^ 2 ≥ 4 * M * r ∧ (M * w) ^ 2 ≥ 4 * r := H2 M L r w hM hML hw

/-- Full-range collapse (ECDLP.R1102.H3).

For all `L, r, C : ℕ` with `C ^ 2 ≥ 4 * L`:
* `(C ^ 2 < r → 4 * L < r)`
* `(4 * L ≥ r → C ^ 2 ≥ r)`

This shows that sub-square-root work requires a promised short interval `L < r/4`
and collapses to `Ω(√r)` on full-range general ECDLP. -/
theorem H3 (L r C : ℕ)
  (hCL : C ^ 2 ≥ 4 * L) :
  (C ^ 2 < r → 4 * L < r) ∧ (4 * L ≥ r → C ^ 2 ≥ r) := by
  have h₁ : C ^ 2 < r → 4 * L < r := by
    intro h
    have h₂ : 4 * L ≤ C ^ 2 := by
      have h₃ : C ^ 2 ≥ 4 * L := hCL
      omega
    have h₃ : 4 * L < r := by
      omega
    exact h₃
  have h₂ : 4 * L ≥ r → C ^ 2 ≥ r := by
    intro h
    have h₃ : C ^ 2 ≥ 4 * L := hCL
    have h₄ : C ^ 2 ≥ r := by
      omega
    exact h₄
  exact ⟨h₁, h₂⟩

/- Compatibility alias for H3 -/
theorem ECDLP_R1102_H3 (L r C : ℕ)
  (hCL : C ^ 2 ≥ 4 * L) :
  (C ^ 2 < r → 4 * L < r) ∧ (4 * L ≥ r → C ^ 2 ≥ r) := H3 L r C hCL

end ECDLP.R1102