import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace R175_j0_3

theorem eisenstein_norm_identity (a b : ℤ) :
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  ring

theorem eisenstein_norm_nonneg (a b : ℤ) :
    0 ≤ a ^ 2 - a * b + b ^ 2 := by
  have h := eisenstein_norm_identity a b
  have h1 : 0 ≤ (2 * a - b) ^ 2 := sq_nonneg (2 * a - b)
  have h2 : 0 ≤ b ^ 2 := sq_nonneg b
  linarith

theorem eisenstein_norm_eq_zero (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h0
    have h := eisenstein_norm_identity a b
    have h1 : 0 ≤ (2 * a - b) ^ 2 := sq_nonneg (2 * a - b)
    have h2 : 0 ≤ b ^ 2 := sq_nonneg b
    have hb2 : b ^ 2 = 0 := by linarith
    have hb : b = 0 := by nlinarith
    have ha2 : (2 * a - b) ^ 2 = 0 := by linarith
    have ha : a = 0 := by nlinarith
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

end R175_j0_3
