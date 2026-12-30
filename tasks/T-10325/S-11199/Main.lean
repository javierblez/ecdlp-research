-- T-10325: ECDLP.R1100.H2 — Multi-Instance Amortized Preprocessing Cubic AM-GM Barrier
-- Proves: 27 * M^2 * r <= 4 * (P + M * T)^3 for all P, S, T, M, r : ℕ with S <= P and r <= S * T^2.
-- Uses only standard Mathlib axioms/tactics, zero `sorry`.
--
-- Key algebraic identity (over ℤ):
--   4 (P + M T)^3 - 27 P M^2 T^2 = (P + 4 M T) (2 P - M T)^2 >= 0
-- hence 27 P M^2 T^2 <= 4 (P + M T)^3.

import Mathlib
import Mathlib.Tactic

/-- Exact cubic AM-GM identity over the integers:
    4 (P + M T)^3 - 27 P M^2 T^2 = (P + 4 M T) (2 P - M T)^2. -/
theorem cubic_amgm_identity {P M T : ℕ} :
    (4 : ℤ) * ((P : ℤ) + (M : ℤ) * (T : ℤ)) ^ 3 - 27 * (P : ℤ) * (M : ℤ) ^ 2 * (T : ℤ) ^ 2 =
    ((P : ℤ) + 4 * (M : ℤ) * (T : ℤ)) * ((2 : ℤ) * (P : ℤ) - (M : ℤ) * (T : ℤ)) ^ 2 := by
  ring

/-- Consequence: 27 P M^2 T^2 <= 4 (P + M T)^3 over the integers. -/
theorem cubic_amgm_int {P M T : ℕ} :
    (27 : ℤ) * (P : ℤ) * (M : ℤ) ^ 2 * (T : ℤ) ^ 2 ≤ 4 * ((P : ℤ) + (M : ℤ) * (T : ℤ)) ^ 3 := by
  have h₁ : (4 : ℤ) * ((P : ℤ) + (M : ℤ) * (T : ℤ)) ^ 3 - 27 * (P : ℤ) * (M : ℤ) ^ 2 * (T : ℤ) ^ 2 =
      ((P : ℤ) + 4 * (M : ℤ) * (T : ℤ)) * ((2 : ℤ) * (P : ℤ) - (M : ℤ) * (T : ℤ)) ^ 2 := by
    rw [cubic_amgm_identity]
    <;> rfl
  have h₂ : 0 ≤ ((P : ℤ) + 4 * (M : ℤ) * (T : ℤ)) * ((2 : ℤ) * (P : ℤ) - (M : ℤ) * (T : ℤ)) ^ 2 := by
    have h₃ : 0 ≤ (P : ℤ) + 4 * (M : ℤ) * (T : ℤ) := by positivity
    have h₄ : 0 ≤ ((2 : ℤ) * (P : ℤ) - (M : ℤ) * (T : ℤ)) ^ 2 := by positivity
    nlinarith
  have h₃ : (27 : ℤ) * (P : ℤ) * (M : ℤ) ^ 2 * (T : ℤ) ^ 2 ≤ 4 * ((P : ℤ) + (M : ℤ) * (T : ℤ)) ^ 3 := by
    linarith [h₁, h₂]
  exact h₃

/-- Natural-number form of the cubic AM-GM barrier: 27 P M^2 T^2 <= 4 (P + M T)^3. -/
theorem cubic_amgm_nat {P M T : ℕ} :
    27 * P * M ^ 2 * T ^ 2 ≤ 4 * (P + M * T) ^ 3 := by
  have h : (27 : ℤ) * (P : ℤ) * (M : ℤ) ^ 2 * (T : ℤ) ^ 2 ≤ 4 * ((P : ℤ) + (M : ℤ) * (T : ℤ)) ^ 3 := by
    exact cubic_amgm_int
  exact_mod_cast h

/-- ECDLP.R1100.H2: Multi-instance amortized preprocessing cubic barrier.
--
-- Assuming preprocessing budget S <= P and per-instance online work T with r <= S * T^2,
-- the total work over M independent instances satisfies
--     27 * M^2 * r <= 4 * (P + M * T)^3.
--
-- Hence amortized work per instance W/M = Omega((r/M)^(1/3)), and amortizing over M
-- instances never yields o(sqrt(r)) single-instance total work. -/
theorem ECDLP_R1100_H2 {P S T M r : ℕ} (hS : S ≤ P) (hr : r ≤ S * T ^ 2) :
    27 * M ^ 2 * r ≤ 4 * (P + M * T) ^ 3 := by
  have h₁ : r ≤ P * T ^ 2 := by
    calc
      r ≤ S * T ^ 2 := hr
      _ ≤ P * T ^ 2 := by
        -- S ≤ P implies S * T^2 ≤ P * T^2
        have h₂ : S * T ^ 2 ≤ P * T ^ 2 := Nat.mul_le_mul_right (T ^ 2) hS
        linarith
      _ = P * T ^ 2 := by rfl

  have h₂ : M ^ 2 * r ≤ P * M ^ 2 * T ^ 2 := by
    calc
      M ^ 2 * r ≤ M ^ 2 * (P * T ^ 2) := by
        exact Nat.mul_le_mul_left (M ^ 2) h₁
      _ = P * M ^ 2 * T ^ 2 := by
        simp [mul_assoc, mul_comm, mul_left_comm]
        <;> ring_nf
        <;> simp [mul_assoc, mul_comm, mul_left_comm]

  have h₃ : 27 * P * M ^ 2 * T ^ 2 ≤ 4 * (P + M * T) ^ 3 := by
    exact cubic_amgm_nat

  calc
    27 * M ^ 2 * r = 27 * (M ^ 2 * r) := by ring
    _ ≤ 27 * (P * M ^ 2 * T ^ 2) := by exact Nat.mul_le_mul_left 27 h₂
    _ = 27 * P * M ^ 2 * T ^ 2 := by ring
    _ ≤ 4 * (P + M * T) ^ 3 := h₃
