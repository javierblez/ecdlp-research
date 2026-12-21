import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B10C_1

open Finset

/-- Bulletproofs bit-constraint equivalence: over `ℤ`, `aL * (aL - 1) = 0` holds iff `aL ∈ {0, 1}`. -/
theorem bit_constraint_iff (b : ℤ) : b * (b - 1) = 0 ↔ b = 0 ∨ b = 1 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h0 | h1
    · left; exact h0
    · right; linarith
  · rintro (rfl | rfl) <;> ring

/-- Exact `[0, 2^n)` range-proof soundness: if every bit `aL i` (`i < n`) satisfies the
    Bulletproofs Hadamard constraint `aL i * (aL i - 1) = 0`, then `v = ∑_{i < n} aL i * 2^i`
    strictly satisfies `0 ≤ v < 2^n`. -/
theorem bulletproofs_range_soundness (aL : ℕ → ℤ) :
    ∀ n : ℕ, (∀ i < n, aL i * (aL i - 1) = 0) →
      0 ≤ ∑ i ∈ range n, aL i * (2 : ℤ) ^ i ∧
      ∑ i ∈ range n, aL i * (2 : ℤ) ^ i < (2 : ℤ) ^ n
  | 0, _ => by simp
  | n + 1, hbits => by
    have ih := bulletproofs_range_soundness aL n (fun i hi => hbits i (Nat.lt_succ_of_lt hi))
    have hlast := (bit_constraint_iff (aL n)).mp (hbits n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ]
    have hpow : (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ n + (2 : ℤ) ^ n := by ring
    have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    rcases hlast with h0 | h1
    · rw [h0, zero_mul, add_zero]
      exact ⟨ih.1, by linarith⟩
    · rw [h1, one_mul]
      exact ⟨by linarith, by linarith⟩

end B10C_1
