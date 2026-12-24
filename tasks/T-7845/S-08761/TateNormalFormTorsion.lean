import Mathlib

/-!
# T-7845: Tate Normal Form `E(b, c) : y² + (1 - c)xy - by = x³ - bx²`
# and Universal Torsion Families `X₁(4)`, `X₁(5)`, `X₁(6)`, `X₁(7)`

Formalizes the Tate normal form `E(b, c)` as a Mathlib `WeierstrassCurve F`
over any field `F`, proving on `WeierstrassCurve.Affine.Point`:
1. `P = (0, 0)` lies on `E(b, c)` and is nonsingular iff `b ≠ 0`, with `-P = (0, b)`.
2. Exact affine coordinates of `2 • P = (b, b * c)`, `-(2 • P) = (b, 0)`,
   `3 • P = (c, b - c)`, `-(3 • P) = (c, c^2)`, and (for `c ≠ 0`)
   `-(4 • P) = (b * (b - c) / c^2, b * (b - c)^2 / c^3)`.
3. Exact algebraic `iff` characterizations of the universal torsion families:
   - `X₁(4)`: `4 • P = 0 ↔ c = 0` (with `b ≠ 0`)
   - `X₁(5)`: `5 • P = 0 ↔ b = c` (with `b ≠ 0, c ≠ 0`)
   - `X₁(6)`: `6 • P = 0 ↔ b = c + c^2` (with `b ≠ 0, c ≠ 0, b ≠ c`)
   - `X₁(7)`: `7 • P = 0 ↔ b * (b - c) = c^3` (with `b ≠ 0, c ≠ 0, b ≠ c`),
     plus exact bijection with the rational parametrization `b = d^3 - d^2`,
     `c = d^2 - d` (`d ≠ 0, 1`).
4. Exact factored discriminant formulas and nonvanishing smoothness criteria
   `Δ ≠ 0 ↔ ...` for all four universal families.
-/

namespace TateNormalFormTorsion

open WeierstrassCurve WeierstrassCurve.Affine

section Definitions

variable {F : Type*} [Field F]

/-- The Tate normal form `E(b, c) : y² + (1 - c)xy - by = x³ - bx²`. -/
def tateCurve (b c : F) : WeierstrassCurve F where
  a₁ := 1 - c
  a₂ := -b
  a₃ := -b
  a₄ := 0
  a₆ := 0

/-- Helper transferring a `Point.some` equality across equal coordinates. -/
private lemma some_eq_of_coords {W : WeierstrassCurve.Affine F}
    {x₁ y₁ x₂ y₂ : F} {h₁ : W.Nonsingular x₁ y₁}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    ∃ h₂ : W.Nonsingular x₂ y₂, Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
  subst hx
  subst hy
  exact ⟨h₁, rfl⟩

/-- `P = (0, 0)` always satisfies the Weierstrass equation of `E(b, c)`. -/
theorem tate_P_equation (b c : F) : (tateCurve b c).toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [tateCurve]

/-- `P = (0, 0)` is nonsingular on `E(b, c)` if and only if `b ≠ 0`. -/
theorem tate_P_nonsingular_iff (b c : F) :
    (tateCurve b c).toAffine.Nonsingular 0 0 ↔ b ≠ 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  simp [tateCurve, WeierstrassCurve.Affine.equation_iff, ne_comm]

/-- The canonical torsion point `P = (0, 0)` on `(tateCurve b c).toAffine.Point`. -/
def tateP (b c : F) (hb : b ≠ 0) : (tateCurve b c).toAffine.Point :=
  Point.some 0 0 ((tate_P_nonsingular_iff b c).mpr hb)

/-- Exact affine coordinates of `-P = (0, b)`. -/
theorem tate_neg_P (b c : F) (hb : b ≠ 0) :
    ∃ hneg : (tateCurve b c).toAffine.Nonsingular 0 b,
      -(tateP b c hb) = Point.some 0 b hneg := by
  unfold tateP
  rw [Point.neg_some]
  apply some_eq_of_coords rfl
  simp [tateCurve, WeierstrassCurve.Affine.negY]

/-- Helper: tangent slope at `P = (0, 0)` equals `0`. -/
private lemma tate_slope_P_P [DecidableEq F] (b c : F) (hb : b ≠ 0) :
    (tateCurve b c).toAffine.slope 0 0 0 0 = 0 := by
  have hny : (0 : F) ≠ (tateCurve b c).toAffine.negY 0 0 := by
    simp [tateCurve, WeierstrassCurve.Affine.negY, hb.symm]
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
  simp [tateCurve]

/-- Exact affine coordinates of `2 • P = (b, b * c)`. -/
theorem tate_two_P [DecidableEq F] (b c : F) (hb : b ≠ 0) :
    ∃ h2 : (tateCurve b c).toAffine.Nonsingular b (b * c),
      2 • tateP b c hb = Point.some b (b * c) h2 := by
  have hny : (0 : F) ≠ (tateCurve b c).toAffine.negY 0 0 := by
    simp [tateCurve, WeierstrassCurve.Affine.negY, hb.symm]
  rw [two_nsmul]
  unfold tateP
  rw [Point.add_of_Y_ne hny]
  apply some_eq_of_coords
  · rw [tate_slope_P_P b c hb]
    simp [tateCurve, WeierstrassCurve.Affine.addX]
  · rw [tate_slope_P_P b c hb]
    simp [tateCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.negY]
    ring

/-- Exact affine coordinates of `-(2 • P) = (b, 0)`. -/
theorem tate_neg_two_P [DecidableEq F] (b c : F) (hb : b ≠ 0) :
    ∃ h2n : (tateCurve b c).toAffine.Nonsingular b 0,
      -(2 • tateP b c hb) = Point.some b 0 h2n := by
  rcases tate_two_P b c hb with ⟨h2, h2eq⟩
  rw [h2eq, Point.neg_some]
  apply some_eq_of_coords rfl
  simp [tateCurve, WeierstrassCurve.Affine.negY]
  ring

/-- Exact affine coordinates of `3 • P = (c, b - c)` (valid for all `b ≠ 0`,
including when `c ≠ 0` and `b ≠ c`). -/
theorem tate_three_P [DecidableEq F] (b c : F) (hb : b ≠ 0) :
    ∃ h3 : (tateCurve b c).toAffine.Nonsingular c (b - c),
      3 • tateP b c hb = Point.some c (b - c) h3 := by
  rcases tate_two_P b c hb with ⟨h2, h2eq⟩
  have hslope : (tateCurve b c).toAffine.slope b 0 (b * c) 0 = c := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hb]
    field_simp [hb]
    ring
  have h3split : (3 : ℕ) • tateP b c hb = 2 • tateP b c hb + tateP b c hb := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
  rw [h3split, h2eq]
  unfold tateP
  rw [Point.add_of_X_ne hb]
  apply some_eq_of_coords
  · rw [hslope]
    simp [tateCurve, WeierstrassCurve.Affine.addX]
    ring
  · rw [hslope]
    simp [tateCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.negY]
    ring

/-- Exact affine coordinates of `-(3 • P) = (c, c^2)`. -/
theorem tate_neg_three_P [DecidableEq F] (b c : F) (hb : b ≠ 0) :
    ∃ h3n : (tateCurve b c).toAffine.Nonsingular c (c ^ 2),
      -(3 • tateP b c hb) = Point.some c (c ^ 2) h3n := by
  rcases tate_three_P b c hb with ⟨h3, h3eq⟩
  rw [h3eq, Point.neg_some]
  apply some_eq_of_coords rfl
  simp [tateCurve, WeierstrassCurve.Affine.negY]
  ring

/-- Exact affine coordinates of `-(4 • P) = (b*(b - c)/c^2, b*(b - c)^2/c^3)`
when `b ≠ 0` and `c ≠ 0`. -/
theorem tate_neg_four_P [DecidableEq F] (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ h4n : (tateCurve b c).toAffine.Nonsingular (b * (b - c) / c ^ 2) (b * (b - c) ^ 2 / c ^ 3),
      -(4 • tateP b c hb) =
        Point.some (b * (b - c) / c ^ 2) (b * (b - c) ^ 2 / c ^ 3) h4n := by
  rcases tate_three_P b c hb with ⟨h3, h3eq⟩
  have hslope : (tateCurve b c).toAffine.slope c 0 (b - c) 0 = (b - c) / c := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hc]
    field_simp [hc]
    ring
  have h4split : (4 : ℕ) • tateP b c hb = 3 • tateP b c hb + tateP b c hb := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul]
  rw [h4split, h3eq]
  unfold tateP
  rw [Point.add_of_X_ne hc, Point.neg_some]
  apply some_eq_of_coords
  · rw [hslope]
    simp [tateCurve, WeierstrassCurve.Affine.addX]
    field_simp [hc]
    ring
  · rw [hslope]
    simp [tateCurve, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.addX]
    field_simp [hc]
    ring

end Definitions

section UniversalTorsionFamilies

variable {F : Type*} [Field F]

/-- **`X₁(4)` universal family**: for `b ≠ 0`, `4 • P = 0 ↔ c = 0`. -/
theorem tate_order4_iff [DecidableEq F] (b c : F) (hb : b ≠ 0) :
    4 • tateP b c hb = 0 ↔ c = 0 := by
  rcases tate_two_P b c hb with ⟨h2, h2eq⟩
  rcases tate_neg_two_P b c hb with ⟨h2n, h2neq⟩
  have h4 : (4 : ℕ) • tateP b c hb = 0 ↔ (2 : ℕ) • tateP b c hb = -((2 : ℕ) • tateP b c hb) := by
    have hsplit : (4 : ℕ) • tateP b c hb = (2 : ℕ) • tateP b c hb + (2 : ℕ) • tateP b c hb := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul]
    rw [hsplit, add_eq_zero_iff_eq_neg]
  rw [h4, h2neq, h2eq, Point.some.injEq]
  constructor
  · rintro ⟨_, hbc⟩
    exact (mul_eq_zero.mp hbc).resolve_left hb
  · intro hc
    exact ⟨rfl, by rw [hc, mul_zero]⟩

/-- **`X₁(5)` universal family**: for `b ≠ 0` and `c ≠ 0`, `5 • P = 0 ↔ b = c`. -/
theorem tate_order5_iff [DecidableEq F] (b c : F) (hb : b ≠ 0) (_hc : c ≠ 0) :
    5 • tateP b c hb = 0 ↔ b = c := by
  rcases tate_three_P b c hb with ⟨h3, h3eq⟩
  rcases tate_neg_two_P b c hb with ⟨h2n, h2neq⟩
  have h5 : (5 : ℕ) • tateP b c hb = 0 ↔ (3 : ℕ) • tateP b c hb = -((2 : ℕ) • tateP b c hb) := by
    have hsplit : (5 : ℕ) • tateP b c hb = (3 : ℕ) • tateP b c hb + (2 : ℕ) • tateP b c hb := by
      rw [show (5 : ℕ) = 3 + 2 from rfl, add_nsmul]
    rw [hsplit, add_eq_zero_iff_eq_neg]
  rw [h5, h3eq, h2neq, Point.some.injEq]
  constructor
  · rintro ⟨hcb, _⟩
    exact hcb.symm
  · intro hbc
    exact ⟨hbc.symm, sub_eq_zero.mpr hbc⟩

/-- **`X₁(6)` universal family**: for `b ≠ 0`, `c ≠ 0`, `b ≠ c`,
`6 • P = 0 ↔ b = c + c^2`. -/
theorem tate_order6_iff [DecidableEq F] (b c : F) (hb : b ≠ 0) (_hc : c ≠ 0) (_hbc : b ≠ c) :
    6 • tateP b c hb = 0 ↔ b = c + c ^ 2 := by
  rcases tate_three_P b c hb with ⟨h3, h3eq⟩
  rcases tate_neg_three_P b c hb with ⟨h3n, h3neq⟩
  have h6 : (6 : ℕ) • tateP b c hb = 0 ↔ (3 : ℕ) • tateP b c hb = -((3 : ℕ) • tateP b c hb) := by
    have hsplit : (6 : ℕ) • tateP b c hb = (3 : ℕ) • tateP b c hb + (3 : ℕ) • tateP b c hb := by
      rw [show (6 : ℕ) = 3 + 3 from rfl, add_nsmul]
    rw [hsplit, add_eq_zero_iff_eq_neg]
  rw [h6, h3neq, h3eq, Point.some.injEq]
  constructor
  · rintro ⟨_, hy⟩
    linear_combination hy
  · intro h
    exact ⟨rfl, by linear_combination h⟩

/-- **`X₁(7)` universal family**: for `b ≠ 0`, `c ≠ 0`, `b ≠ c`,
`7 • P = 0 ↔ b * (b - c) = c^3`. -/
theorem tate_order7_iff [DecidableEq F] (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) (_hbc : b ≠ c) :
    7 • tateP b c hb = 0 ↔ b * (b - c) = c ^ 3 := by
  rcases tate_three_P b c hb with ⟨h3, h3eq⟩
  rcases tate_neg_four_P b c hb hc with ⟨h4n, h4neq⟩
  have h7 : (7 : ℕ) • tateP b c hb = 0 ↔ -((4 : ℕ) • tateP b c hb) = (3 : ℕ) • tateP b c hb := by
    have hsplit : (7 : ℕ) • tateP b c hb = (3 : ℕ) • tateP b c hb + (4 : ℕ) • tateP b c hb := by
      rw [show (7 : ℕ) = 3 + 4 from rfl, add_nsmul]
    rw [hsplit, add_eq_zero_iff_eq_neg, eq_comm]
  rw [h7, h4neq, h3eq, Point.some.injEq]
  constructor
  · rintro ⟨hx, _⟩
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hdiv := (div_eq_iff hc2).mp hx
    linear_combination hdiv
  · intro h7eq
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
    constructor
    · rw [div_eq_iff hc2]
      linear_combination h7eq
    · rw [div_eq_iff hc3]
      linear_combination (b - c) * h7eq

/-- **Rational parametrization of `X₁(7)`**: `b * (b - c) = c^3` with `b, c ≠ 0, b ≠ c`
holds if and only if there exists `d ≠ 0, 1` with `b = d^3 - d^2` and `c = d^2 - d`. -/
theorem tate_order7_parametrization_iff (b c : F) :
    (b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c ∧ b * (b - c) = c ^ 3) ↔
      ∃ d : F, d ≠ 0 ∧ d ≠ 1 ∧ b = d ^ 3 - d ^ 2 ∧ c = d ^ 2 - d := by
  constructor
  · rintro ⟨hb, hc, hbc, h7eq⟩
    refine ⟨b / c, div_ne_zero hb hc, ?_, ?_, ?_⟩
    · intro hd1
      exact hbc ((div_eq_one_iff_eq hc).mp hd1)
    · field_simp [hc]
      linear_combination -h7eq
    · field_simp [hc]
      linear_combination -h7eq
  · rintro ⟨d, hd0, hd1, rfl, rfl⟩
    have hdsub : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfac : d ^ 3 - d ^ 2 = d ^ 2 * (d - 1) := by ring
      rw [hfac]
      exact mul_ne_zero (pow_ne_zero 2 hd0) hdsub
    · have hfac : d ^ 2 - d = d * (d - 1) := by ring
      rw [hfac]
      exact mul_ne_zero hd0 hdsub
    · intro heq
      have hfac : (d ^ 3 - d ^ 2) - (d ^ 2 - d) = d * (d - 1) ^ 2 := by ring
      have hzero : d * (d - 1) ^ 2 = 0 := by rw [← hfac, sub_eq_zero.mpr heq]
      exact mul_ne_zero hd0 (pow_ne_zero 2 hdsub) hzero
    · ring

/-- Direct `7 • P = 0` for the rational `X₁(7)` curve `E(d^3 - d^2, d^2 - d)` with `d ≠ 0, 1`. -/
theorem tate_order7_rational_curve [DecidableEq F] (d : F) (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    have hb : d ^ 3 - d ^ 2 ≠ 0 := by
      have h : d ^ 3 - d ^ 2 = d ^ 2 * (d - 1) := by ring
      rw [h]; exact mul_ne_zero (pow_ne_zero 2 hd0) (sub_ne_zero.mpr hd1)
    7 • tateP (d ^ 3 - d ^ 2) (d ^ 2 - d) hb = 0 := by
  intro hb
  have hc : d ^ 2 - d ≠ 0 := by
    have h : d ^ 2 - d = d * (d - 1) := by ring
    rw [h]; exact mul_ne_zero hd0 (sub_ne_zero.mpr hd1)
  have hbc : d ^ 3 - d ^ 2 ≠ d ^ 2 - d := by
    intro heq
    have h : (d ^ 3 - d ^ 2) - (d ^ 2 - d) = d * (d - 1) ^ 2 := by ring
    exact mul_ne_zero hd0 (pow_ne_zero 2 (sub_ne_zero.mpr hd1)) (by rw [← h, sub_eq_zero.mpr heq])
  rw [tate_order7_iff (d ^ 3 - d ^ 2) (d ^ 2 - d) hb hc hbc]
  ring

end UniversalTorsionFamilies

section Discriminants

variable {F : Type*} [Field F]

/-- Factored discriminant of `X₁(4)`: `Δ(E(b, 0)) = b^4 * (1 + 16 * b)`. -/
theorem tate_disc_X1_4 (b : F) :
    (tateCurve b 0).Δ = b ^ 4 * (1 + 16 * b) := by
  simp [tateCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Smoothness criterion for `X₁(4)`: `Δ(E(b, 0)) ≠ 0 ↔ b ≠ 0 ∧ 1 + 16 * b ≠ 0`. -/
theorem tate_smooth_X1_4_iff (b : F) :
    (tateCurve b 0).Δ ≠ 0 ↔ b ≠ 0 ∧ 1 + 16 * b ≠ 0 := by
  rw [tate_disc_X1_4, mul_ne_zero_iff, pow_ne_zero_iff (by decide : 4 ≠ 0)]

/-- Factored discriminant of `X₁(5)`: `Δ(E(b, b)) = b^5 * (b^2 - 11 * b - 1)`. -/
theorem tate_disc_X1_5 (b : F) :
    (tateCurve b b).Δ = b ^ 5 * (b ^ 2 - 11 * b - 1) := by
  simp [tateCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Smoothness criterion for `X₁(5)`: `Δ(E(b, b)) ≠ 0 ↔ b ≠ 0 ∧ b^2 - 11 * b - 1 ≠ 0`. -/
theorem tate_smooth_X1_5_iff (b : F) :
    (tateCurve b b).Δ ≠ 0 ↔ b ≠ 0 ∧ b ^ 2 - 11 * b - 1 ≠ 0 := by
  rw [tate_disc_X1_5, mul_ne_zero_iff, pow_ne_zero_iff (by decide : 5 ≠ 0)]

/-- Factored discriminant of `X₁(6)`: `Δ(E(c + c^2, c)) = c^6 * (c + 1)^3 * (9 * c + 1)`. -/
theorem tate_disc_X1_6 (c : F) :
    (tateCurve (c + c ^ 2) c).Δ = c ^ 6 * (c + 1) ^ 3 * (9 * c + 1) := by
  simp [tateCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Smoothness criterion for `X₁(6)`: `Δ(E(c + c^2, c)) ≠ 0 ↔ c ≠ 0 ∧ c + 1 ≠ 0 ∧ 9 * c + 1 ≠ 0`. -/
theorem tate_smooth_X1_6_iff (c : F) :
    (tateCurve (c + c ^ 2) c).Δ ≠ 0 ↔ c ≠ 0 ∧ c + 1 ≠ 0 ∧ 9 * c + 1 ≠ 0 := by
  rw [tate_disc_X1_6, mul_ne_zero_iff, mul_ne_zero_iff,
    pow_ne_zero_iff (by decide : 6 ≠ 0), pow_ne_zero_iff (by decide : 3 ≠ 0), and_assoc]

/-- Factored discriminant of `X₁(7)`:
`Δ(E(d^3 - d^2, d^2 - d)) = d^7 * (d - 1)^7 * (d^3 - 8 * d^2 + 5 * d + 1)`. -/
theorem tate_disc_X1_7 (d : F) :
    (tateCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ =
      d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) := by
  simp [tateCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Smoothness criterion for `X₁(7)`:
`Δ(E(d^3 - d^2, d^2 - d)) ≠ 0 ↔ d ≠ 0 ∧ d ≠ 1 ∧ d^3 - 8 * d^2 + 5 * d + 1 ≠ 0`. -/
theorem tate_smooth_X1_7_iff (d : F) :
    (tateCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ ≠ 0 ↔
      d ≠ 0 ∧ d ≠ 1 ∧ d ^ 3 - 8 * d ^ 2 + 5 * d + 1 ≠ 0 := by
  rw [tate_disc_X1_7, mul_ne_zero_iff, mul_ne_zero_iff,
    pow_ne_zero_iff (by decide : 7 ≠ 0), pow_ne_zero_iff (by decide : 7 ≠ 0),
    sub_ne_zero, and_assoc]

end Discriminants

end TateNormalFormTorsion
