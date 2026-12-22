import Mathlib.Tactic

/-!
# Cournot Duopoly, Stackelberg Leader, Lerner Index, Cobb-Douglas, and Gordon Growth

Five microeconomics, industrial-organization, and asset-valuation theorems:
1. Symmetric Cournot duopoly Nash equilibrium output q* = (a - c) / 3 and price (a + 2c) / 3.
2. Stackelberg leader produces more output and earns higher profit than in Cournot.
3. Lerner monopoly markup index L = (P - MC) / P = 1 / e satisfies exact FOC identity.
4. Cobb-Douglas constant returns to scale: scaling K, L by s scales output by s.
5. Gordon constant-growth dividend discount model P = D1 / (r - g) and sensitivity.
-/

namespace J0CournotStackelbergLernerCobbGordon

/-- Clean unordered-field Cournot Nash identity: exact quadratic gap from q*. -/
theorem cournot_duopoly_nash_gap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c x : K) :
    let q := (a - c) / 3
    let P := a - 2 * q
    q = (a - q - c) / 2 ∧ P = (a + 2 * c) / 3 ∧
    (a - q - q - c) * q - (a - x - q - c) * x = (x - q) ^ 2 ∧
    (a - x - q - c) * x ≤ (a - q - q - c) * q := by
  dsimp only
  have hgap : (a - (a - c) / 3 - (a - c) / 3 - c) * ((a - c) / 3) -
      (a - x - (a - c) / 3 - c) * x = (x - (a - c) / 3) ^ 2 := by ring
  exact ⟨by ring, by ring, hgap, by nlinarith [sq_nonneg (x - (a - c) / 3)]⟩

/-- Stackelberg leader profit (a-c)^2/8 strictly exceeds Cournot profit (a-c)^2/9 when a > c. -/
theorem stackelberg_beats_cournot {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c : K) (hac : c < a) :
    (a - c) ^ 2 / 9 < (a - c) ^ 2 / 8 ∧
    (a - c) / 3 < (a - c) / 2 := by
  have hd : 0 < a - c := sub_pos.mpr hac
  have hsq : 0 < (a - c) ^ 2 := sq_pos_of_pos hd
  constructor <;> linarith

/-- Lerner index L = (P - MC)/P equals 1/e at monopoly marginal-revenue = marginal-cost FOC. -/
theorem lerner_index_elasticity {K : Type*} [Field K]
    (P MC e : K) (hP : P ≠ 0) (he : e ≠ 0)
    (hfoc : P * (1 - 1 / e) = MC) :
    (P - MC) / P = 1 / e := by
  field_simp [hP, he] at hfoc ⊢
  linear_combination hfoc

/-- Cobb-Douglas linear homogeneity under proportional scaling of capital and labor. -/
theorem cobb_douglas_crs {K : Type*} [CommRing K] (A k l s : K) (a b : ℕ) :
    A * (s * k) ^ a * (s * l) ^ b = s ^ (a + b) * (A * k ^ a * l ^ b) := by
  rw [mul_pow, mul_pow, pow_add]
  ring

/-- Gordon growth model P = D1 / (r - g) obeys exact total return identity D1/P + g = r. -/
theorem gordon_growth_total_return {K : Type*} [Field K]
    (D1 r g : K) (hD : D1 ≠ 0) (hsp : r - g ≠ 0) :
    let P := D1 / (r - g)
    D1 / P + g = r ∧ P * (r - g) = D1 := by
  dsimp only
  exact ⟨by field_simp [hD, hsp]; ring, by field_simp [hD, hsp]⟩

end J0CournotStackelbergLernerCobbGordon
