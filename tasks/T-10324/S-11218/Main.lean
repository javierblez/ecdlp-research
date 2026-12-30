-- T-10324: ECDLP.R1100.H1 — Single-Instance Preprocessing Total-Work Conservation
-- Proves both clauses over naturals P, S, T, r under S <= P:
--   (a) r <= S * T   implies 4 * r <= (P + T)^2
--   (b) r <= S * T^2 implies 27 * r <= 4 * (P + T)^3
-- Only standard Mathlib axioms/tactics; zero `sorry`.

import Mathlib
import Mathlib.Tactic

/-- Exact quadratic AM-GM identity over the integers:
    (S + T)^2 - 4 S T = (S - T)^2. -/
theorem quadratic_amgm_identity {S T : ℕ} :
    ((S : ℤ) + (T : ℤ)) ^ 2 - 4 * (S : ℤ) * (T : ℤ) = ((S : ℤ) - (T : ℤ)) ^ 2 := by
  ring

/-- Quadratic AM-GM over the naturals: 4 S T <= (S + T)^2. -/
theorem quadratic_amgm_nat {S T : ℕ} :
    4 * S * T <= (S + T) ^ 2 := by
  have h₁ : (4 : ℤ) * (S : ℤ) * (T : ℤ) <= ((S : ℤ) + (T : ℤ)) ^ 2 := by
    have hid := quadratic_amgm_identity (S := S) (T := T)
    have hsq : (0 : ℤ) <= ((S : ℤ) - (T : ℤ)) ^ 2 := by positivity
    linarith
  exact_mod_cast h₁

/-- Exact cubic AM-GM identity over the integers:
    4 (S + T)^3 - 27 S T^2 = (S + 4 T) (2 S - T)^2. -/
theorem cubic_amgm_identity {S T : ℕ} :
    (4 : ℤ) * ((S : ℤ) + (T : ℤ)) ^ 3 - 27 * (S : ℤ) * (T : ℤ) ^ 2 =
    ((S : ℤ) + 4 * (T : ℤ)) * ((2 : ℤ) * (S : ℤ) - (T : ℤ)) ^ 2 := by
  ring

/-- Cubic AM-GM over the integers: 27 S T^2 <= 4 (S + T)^3. -/
theorem cubic_amgm_int {S T : ℕ} :
    (27 : ℤ) * (S : ℤ) * (T : ℤ) ^ 2 <= 4 * ((S : ℤ) + (T : ℤ)) ^ 3 := by
  have hid := cubic_amgm_identity (S := S) (T := T)
  have hfac : 0 <= ((S : ℤ) + 4 * (T : ℤ)) * ((2 : ℤ) * (S : ℤ) - (T : ℤ)) ^ 2 := by
    have h1 : (0 : ℤ) <= (S : ℤ) + 4 * (T : ℤ) := by positivity
    have h2 : (0 : ℤ) <= ((2 : ℤ) * (S : ℤ) - (T : ℤ)) ^ 2 := by positivity
    nlinarith
  linarith

/-- Cubic AM-GM over the naturals: 27 S T^2 <= 4 (S + T)^3. -/
theorem cubic_amgm_nat {S T : ℕ} :
    27 * S * T ^ 2 <= 4 * (S + T) ^ 3 := by
  have h : (27 : ℤ) * (S : ℤ) * (T : ℤ) ^ 2 <= 4 * ((S : ℤ) + (T : ℤ)) ^ 3 :=
    cubic_amgm_int
  exact_mod_cast h

/-- Clause (a): under r <= S T and S <= P, total work W = P + T satisfies
    4 r <= (P + T)^2. -/
theorem H1_quadratic {P S T r : ℕ} (hS : S <= P) (hr : r <= S * T) :
    4 * r <= (P + T) ^ 2 := by
  have h₁ : S * T <= P * T := Nat.mul_le_mul_right T hS
  have h₂ : r <= P * T := le_trans hr h₁
  have h₃ : 4 * r <= 4 * (P * T) := Nat.mul_le_mul_left 4 h₂
  have h₄ : 4 * (P * T) <= (P + T) ^ 2 := by
    calc
      4 * (P * T) = 4 * P * T := by ring
      _ <= (P + T) ^ 2 := quadratic_amgm_nat
  exact le_trans h₃ h₄

/-- Clause (b): under r <= S T^2 and S <= P, total work W = P + T satisfies
    27 r <= 4 (P + T)^3. -/
theorem H1_cubic {P S T r : ℕ} (hS : S <= P) (hr : r <= S * T ^ 2) :
    27 * r <= 4 * (P + T) ^ 3 := by
  have hST : S + T <= P + T := Nat.add_le_add_right hS T
  have hpow : (S + T) ^ 3 <= (P + T) ^ 3 := Nat.pow_le_pow_left hST 3
  have h₁ : 4 * (S + T) ^ 3 <= 4 * (P + T) ^ 3 := Nat.mul_le_mul_left 4 hpow
  have h₂ : 27 * r <= 27 * (S * T ^ 2) := Nat.mul_le_mul_left 27 hr
  have h₃ : 27 * (S * T ^ 2) <= 4 * (S + T) ^ 3 := by
    calc
      27 * (S * T ^ 2) = 27 * S * T ^ 2 := by ring
      _ <= 4 * (S + T) ^ 3 := cubic_amgm_nat
  exact le_trans h₂ (le_trans h₃ h₁)

namespace ECDLP
namespace R1100

/-- Combined statement `ECDLP.R1100.H1`: both total-work conservation clauses
    hold under the corresponding tradeoff hypothesis and S <= P. -/
theorem H1 {P S T r : ℕ} (hS : S <= P) (hr1 : r <= S * T) (hr2 : r <= S * T ^ 2) :
    4 * r <= (P + T) ^ 2 ∧ 27 * r <= 4 * (P + T) ^ 3 :=
  ⟨H1_quadratic hS hr1, H1_cubic hS hr2⟩

end R1100
end ECDLP

/-- Flat alias for compatibility with prior wave naming conventions. -/
theorem ECDLP_R1100_H1 {P S T r : ℕ} (hS : S <= P) (hr1 : r <= S * T)
    (hr2 : r <= S * T ^ 2) :
    4 * r <= (P + T) ^ 2 ∧ 27 * r <= 4 * (P + T) ^ 3 :=
  ECDLP.R1100.H1 hS hr1 hr2
