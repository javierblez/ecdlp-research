import Mathlib

open Finset

/-!
# T-2550: Floyd vs Brent cycle-finding step bounds, ZMod r collision extraction,
# and the finite-r GGM 1/2-probability lower bound
-/

namespace CycleBounds

/-- Periodicity from the cycle start: `f^[μ + j] x0 = f^[μ + (j % lam)] x0`. -/
theorem iterate_mod {α : Type*} (f : α → α) (x0 : α) (μ lam : ℕ) (hlam : 0 < lam)
    (hcyc : f^[μ] x0 = f^[μ + lam] x0) :
    ∀ j, f^[μ + j] x0 = f^[μ + (j % lam)] x0 := by
  have hper : ∀ j, f^[μ + j + lam] x0 = f^[μ + j] x0 := by
    intro j
    have h1 : f^[μ + j] x0 = f^[j] (f^[μ] x0) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    have h2 : f^[μ + j + lam] x0 = f^[j] (f^[μ + lam] x0) := by
      rw [show μ + j + lam = j + (μ + lam) by omega, Function.iterate_add_apply]
    rw [h1, h2, hcyc]
  intro j
  have h : j = j % lam + lam * (j / lam) := (Nat.mod_add_div j lam).symm
  conv_lhs => rw [h]
  rw [← Nat.add_assoc]
  induction j / lam with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ]
      rw [show μ + j % lam + (lam * n + lam) = μ + (j % lam + lam * n) + lam by omega]
      rw [hper]
      rw [← Nat.add_assoc]
      exact ih

/-- **Floyd meeting bound**: if `f^[μ] x0 = f^[μ + lam] x0` with `lam > 0`, then the
tortoise and hare meet within `μ + lam` iterations: there is `k ≤ μ + lam` with
`f^[k] x0 = f^[2k] x0`. -/
theorem floyd_meeting {α : Type*} (f : α → α) (x0 : α) (μ lam : ℕ) (hlam : 0 < lam)
    (hcyc : f^[μ] x0 = f^[μ + lam] x0) :
    ∃ k, k ≤ μ + lam ∧ f^[k] x0 = f^[2 * k] x0 := by
  have hmod := iterate_mod f x0 μ lam hlam hcyc
  have hm := Nat.mod_lt μ hlam
  set k := μ + (lam - μ % lam) % lam with hk
  have hkmod : k % lam = 0 := by
    rw [hk]
    have hm := Nat.mod_lt μ hlam
    by_cases h0 : μ % lam = 0
    · have h1 : (lam - μ % lam) % lam = 0 := by simp [h0]
      rw [h1, add_zero]
      exact h0
    · have hlt : lam - μ % lam < lam := by omega
      have h1 : (lam - μ % lam) % lam = lam - μ % lam := Nat.mod_eq_of_lt hlt
      rw [h1, Nat.add_mod, Nat.mod_eq_of_lt hlt]
      have hsum : μ % lam + (lam - μ % lam) = lam := by omega
      rw [hsum, Nat.mod_self]
  have hle : (lam - μ % lam) % lam ≤ lam := le_trans (Nat.mod_le _ _) (by omega)
  refine ⟨k, by omega, ?_⟩
  have hkge : μ ≤ k := by omega
  have e1 : f^[k] x0 = f^[μ + (k - μ)] x0 := by rw [show μ + (k - μ) = k by omega]
  have e2 : f^[2 * k] x0 = f^[μ + (2 * k - μ)] x0 := by
    rw [show μ + (2 * k - μ) = 2 * k by omega]
  rw [e1, e2, hmod (k - μ), hmod (2 * k - μ)]
  have hsub : 2 * k - μ = (k - μ) + k := by omega
  have hmod2 : (2 * k - μ) % lam = (k - μ) % lam := by
    rw [hsub, Nat.add_mod, hkmod, add_zero, Nat.mod_mod]
  rw [hmod2]

/-- **Floyd total-step bound**: the tortoise/hare iteration count `k ≤ μ + lam` gives a total
of `3 * k ≤ 3 * (μ + lam)` function applications. -/
theorem floyd_steps {α : Type*} (f : α → α) (x0 : α) (μ lam : ℕ) (hlam : 0 < lam)
    (hcyc : f^[μ] x0 = f^[μ + lam] x0) :
    ∃ k, 3 * k ≤ 3 * (μ + lam) ∧ f^[k] x0 = f^[2 * k] x0 := by
  obtain ⟨k, hk, hmeet⟩ := floyd_meeting f x0 μ lam hlam hcyc
  exact ⟨k, by omega, hmeet⟩

/-- **Brent power-of-two bound**: under the same cycle hypothesis there is a power of two
`p = 2^i` with `μ ≤ p ≤ 2 * (μ + lam) + 1` and `f^[p] x0 = f^[p + lam] x0` (the hare's
power-of-two checkpoint lies on the cycle and repeats after one period). -/
theorem brent_power_of_two {α : Type*} (f : α → α) (x0 : α) (μ lam : ℕ) (hlam : 0 < lam)
    (hcyc : f^[μ] x0 = f^[μ + lam] x0) :
    ∃ i : ℕ, μ ≤ 2 ^ i ∧ 2 ^ i ≤ 2 * (μ + lam) + 1 ∧ f^[2 ^ i] x0 = f^[2 ^ i + lam] x0 := by
  have hmod := iterate_mod f x0 μ lam hlam hcyc
  have hex : ∃ i, μ ≤ 2 ^ i := ⟨μ, Nat.le_of_lt Nat.lt_two_pow_self⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, μ ≤ 2 ^ i ∧ ∀ j < i, 2 ^ j < μ := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro j hj
    have := Nat.find_min hex hj
    omega
  refine ⟨i, hi, ?_, ?_⟩
  · -- 2^i <= 2*(mu+lam)+1
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0, pow_zero]
      omega
    · have hprev : 2 ^ (i - 1) < μ := hmin (i - 1) (by omega)
      have h2 : 2 ^ i = 2 * 2 ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]
        ring
      omega
  · -- f^[2^i] x0 = f^[2^i + lam] x0
    have h1 : f^[2 ^ i] x0 = f^[μ + (2 ^ i - μ)] x0 := by
      rw [show μ + (2 ^ i - μ) = 2 ^ i by omega]
    have h2 : f^[2 ^ i + lam] x0 = f^[μ + (2 ^ i + lam - μ)] x0 := by
      rw [show μ + (2 ^ i + lam - μ) = 2 ^ i + lam by omega]
    rw [h1, h2, hmod (2 ^ i - μ), hmod (2 ^ i + lam - μ)]
    have hsub : 2 ^ i + lam - μ = (2 ^ i - μ) + lam := by omega
    have hmod2 : (2 ^ i + lam - μ) % lam = (2 ^ i - μ) % lam := by
      rw [hsub, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
    rw [hmod2]

/-- **ZMod r collision extraction**: if `a1 + b1 n = a2 + b2 n` in `ZMod r` with
`b2 ≠ b1`, then `n = (a1 - a2) * (b2 - b1)⁻¹`. -/
theorem collision_extract {r : ℕ} [Fact (Nat.Prime r)] (a1 b1 a2 b2 n : ZMod r)
    (h : a1 + b1 * n = a2 + b2 * n) (hne : b2 - b1 ≠ 0) :
    n = (a1 - a2) * (b2 - b1)⁻¹ := by
  have h1 : (b2 - b1) * n = a1 - a2 := by
    linear_combination -h
  calc n = (b2 - b1)⁻¹ * ((b2 - b1) * n) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (b2 - b1)⁻¹ * (a1 - a2) := by rw [h1]
    _ = (a1 - a2) * (b2 - b1)⁻¹ := by ring

/-- **Finite-r GGM 1/2-probability lower bound**: if `(C(t+2,2) + 1) / r ≥ 1/2` then
`r ≤ 2 * C(t+2,2) + 2`. -/
theorem ggm_lower_bound (r t : ℕ) (hr : 0 < r)
    (h : (1 : ℚ) / 2 ≤ ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ)) :
    r ≤ 2 * Nat.choose (t + 2) 2 + 2 := by
  have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have h' : (r : ℚ) * (1 / 2) ≤ ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hrq)
    have h2 : (r : ℚ) * (((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ))
        = ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
      field_simp
    rwa [h2] at h1
  have h2 : (r : ℚ) ≤ 2 * ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by linarith
  have h3 : (r : ℚ) ≤ ((2 * Nat.choose (t + 2) 2 + 2 : ℕ) : ℚ) := by
    have hcast : ((2 * Nat.choose (t + 2) 2 + 2 : ℕ) : ℚ)
        = 2 * ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hcast]
    linarith
  exact_mod_cast h3

end CycleBounds
