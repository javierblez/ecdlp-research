import Mathlib.Tactic

/-!
# Cournot, Bertrand, Stackelberg, Lerner Index, and Cobb-Douglas

Five industrial-organization and microeconomics theorems:
1. Symmetric Cournot duopoly Nash equilibrium exact quadratic optimality gap.
2. Bertrand duopoly paradox: marginal-cost pricing P = c gives zero economic profit.
3. Stackelberg leader profit (a-c)^2/8 strictly beats Cournot profit (a-c)^2/9.
4. Lerner monopoly markup index equals inverse elasticity 1 / e at MR = MC.
5. Cobb-Douglas constant returns to scale under proportional input scaling.
-/

namespace CournotBertrandStackelbergLernerCobb

/-- Symmetric Cournot duopoly Nash equilibrium optimality gap equals (x - q*)^2. -/
theorem cournot_nash_optimality_gap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c x : K) :
    let q := (a - c) / 3
    q = (a - q - c) / 2 ∧
    (a - q - q - c) * q - (a - x - q - c) * x = (x - q) ^ 2 ∧
    (a - x - q - c) * x ≤ (a - q - q - c) * q := by
  dsimp only
  have hg : (a - (a - c) / 3 - (a - c) / 3 - c) * ((a - c) / 3) -
      (a - x - (a - c) / 3 - c) * x = (x - (a - c) / 3) ^ 2 := by ring
  exact ⟨by ring, hg, by nlinarith [sq_nonneg (x - (a - c) / 3)]⟩

/-- Bertrand paradox: pricing at marginal cost yields zero profit; zero profit forces P = c or q = 0. -/
theorem bertrand_zero_profit_domain {K : Type*} [Field K] (c q : K) :
    (c - c) * q = 0 ∧ (∀ P : K, (P - c) * q = 0 → P = c ∨ q = 0) := by
  refine ⟨by ring, fun P h => ?_⟩
  rcases mul_eq_zero.mp h with h1 | h2
  · left; linear_combination h1
  · right; exact h2

/-- Stackelberg leader profit (a-c)^2/8 strictly exceeds Cournot profit (a-c)^2/9 for a > c. -/
theorem stackelberg_profit_dominates {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c : K) (hac : c < a) :
    (a - c) ^ 2 / 9 < (a - c) ^ 2 / 8 ∧ (a - c) / 3 < (a - c) / 2 := by
  have hd : 0 < a - c := sub_pos.mpr hac
  have hsq : 0 < (a - c) ^ 2 := sq_pos_of_pos hd
  constructor <;> linarith

/-- Lerner monopoly index L = (P - MC)/P equals 1/e at marginal-revenue equality. -/
theorem lerner_markup_identity {K : Type*} [Field K]
    (P MC e : K) (hP : P ≠ 0) (he : e ≠ 0) (hfoc : P * (1 - 1 / e) = MC) :
    (P - MC) / P = 1 / e := by
  field_simp [hP, he] at hfoc ⊢
  linear_combination hfoc

/-- Cobb-Douglas production function satisfies exact degree-(a+b) homogeneity. -/
theorem cobb_douglas_homogeneity {K : Type*} [CommRing K] (A k l s : K) (a b : ℕ) :
    A * (s * k) ^ a * (s * l) ^ b = s ^ (a + b) * (A * k ^ a * l ^ b) := by
  rw [mul_pow, mul_pow, pow_add]
  ring

end CournotBertrandStackelbergLernerCobb
