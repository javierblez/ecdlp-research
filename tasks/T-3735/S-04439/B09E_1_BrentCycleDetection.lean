import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

namespace B09E_1

/-- Once an iterated walk `f^[n] x0` enters a cycle of period `per` at tail length `μ`,
    every anchor `a ≥ μ` satisfies `f^[a + per] x0 = f^[a] x0`. -/
theorem iter_period_from_tail {α : Type*} (f : α → α) (x0 : α) (μ per a : ℕ)
    (hcyc : f^[μ + per] x0 = f^[μ] x0) (ha : μ ≤ a) :
    f^[a + per] x0 = f^[a] x0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h1 : μ + d + per = d + (μ + per) := by omega
  have h2 : μ + d = d + μ := by omega
  rw [h1, h2, Function.iterate_add_apply f d (μ + per), hcyc, ← Function.iterate_add_apply]

/-- Brent's (1980) power-of-two cycle detection guarantee: for any power-of-two anchor `2^k`
    exceeding both tail `μ` and period `per`, the tortoise parked at `2^k` collides with the hare
    at step `2^k + per ≤ 2^(k + 1)` (at most `2*max(μ, per) + per` steps total). -/
theorem brent_power_of_two_detection {α : Type*} (f : α → α) (x0 : α) (μ per k : ℕ)
    (hcyc : f^[μ + per] x0 = f^[μ] x0)
    (hmu : μ ≤ 2 ^ k) (hper : per ≤ 2 ^ k) :
    f^[2 ^ k + per] x0 = f^[2 ^ k] x0 ∧ 2 ^ k + per ≤ 2 ^ (k + 1) := by
  refine ⟨iter_period_from_tail f x0 μ per (2 ^ k) hcyc hmu, ?_⟩
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ]; omega
  omega

/-- Exact existence of a power-of-two checkpoint `2^k` with `max(μ, per) ≤ 2^k` and
    `2^k ≤ 2 * max(μ, per) + 1`, certifying Brent's `O(μ + per)` step bound. -/
theorem brent_exists_pow2_bound (n : ℕ) : ∃ k : ℕ, n ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * n + 1 := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨k, hk1, hk2⟩ := ih
    by_cases h : m + 1 ≤ 2 ^ k
    · exact ⟨k, h, by omega⟩
    · refine ⟨k + 1, ?_, ?_⟩
      · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega
      · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega

end B09E_1
