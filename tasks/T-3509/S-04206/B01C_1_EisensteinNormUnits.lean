import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B01C_1

/-- Norm on the Eisenstein integer ring `ℤ[ω]` (`ω^2 + ω + 1 = 0`, `N(a + b*ω) = a^2 - a*b + b^2`). -/
def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Multiplicativity of the Eisenstein norm under `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`. -/
theorem eisNorm_mul (a b c d : ℤ) :
    eisNorm (a * c - b * d) (a * d + b * c - b * d) = eisNorm a b * eisNorm c d := by
  unfold eisNorm
  ring

/-- Four times the Eisenstein norm decomposes as `(2a - b)^2 + 3b^2`. -/
theorem four_mul_eisNorm (a b : ℤ) :
    4 * eisNorm a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  unfold eisNorm
  ring

/-- Non-negativity and definiteness of the Eisenstein norm. -/
theorem eisNorm_nonneg (a b : ℤ) : 0 ≤ eisNorm a b := by
  have h := four_mul_eisNorm a b
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

theorem eisNorm_eq_zero_iff (a b : ℤ) : eisNorm a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h4 := four_mul_eisNorm a b
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha : a = 0 := by subst hb; nlinarith [sq_nonneg a]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    unfold eisNorm
    ring

/-- Exact 6-unit classification of `ℤ[ω]^×` (the `G_6` CM automorphism group of `j = 0` curves). -/
theorem eisNorm_eq_one_iff (a b : ℤ) :
    eisNorm a b = 1 ↔
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
      (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  constructor
  · intro h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by
      have := four_mul_eisNorm a b; linarith
    have hb_sq : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
    have hb_lo : -1 ≤ b := by nlinarith
    have hb_hi : b ≤ 1 := by nlinarith
    have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have ha_lo : -1 ≤ a := by nlinarith
      have ha_hi : a ≤ 0 := by nlinarith
      have : a = 0 ∨ a = -1 := by omega
      rcases this with rfl | rfl
      · right; right; right; left; exact ⟨rfl, rfl⟩
      · right; right; right; right; right; exact ⟨rfl, rfl⟩
    · have ha_lo : -1 ≤ a := by nlinarith
      have ha_hi : a ≤ 1 := by nlinarith
      have ha_ne : a ≠ 0 := by intro h0; subst h0; nlinarith
      have : a = 1 ∨ a = -1 := by omega
      rcases this with rfl | rfl
      · left; exact ⟨rfl, rfl⟩
      · right; left; exact ⟨rfl, rfl⟩
    · have ha_lo : 0 ≤ a := by nlinarith
      have ha_hi : a ≤ 1 := by nlinarith
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · right; right; left; exact ⟨rfl, rfl⟩
      · right; right; right; right; left; exact ⟨rfl, rfl⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (unfold eisNorm; ring)

end B01C_1
