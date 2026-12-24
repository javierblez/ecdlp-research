import Mathlib

/-!
# T-7828: 4-Torsion Division Polynomial `f₄(x)`, Exact Order-4 Characterization,
Separability Bézout Identity, and `|E[4]| ≤ 16` on Mathlib `WeierstrassCurve.Affine.Point`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) over any field `F` with
`(2 : F) ≠ 0` and `(3 : F) ≠ 0` on nonsingular short Weierstrass curves
`shortW a b : y² = x³ + a x + b` (`D := 4 a³ + 27 b² ≠ 0`):

1. **Reduced 4-torsion polynomial `f4Poly a b`**:
   `f₄(x) = x⁶ + 5 a x⁴ + 20 b x³ - 5 a² x² - 4 a b x - 8 b² - a³`, monic of degree `6`.
2. **Exact doubling & exact-order-4 characterization on Mathlib `WeierstrassCurve.Affine.Point`**:
   - `two_smul_eq_zero_iff`: `2 • P = 0 ↔ y = 0` for affine `P = (x, y)`.
   - `doubling_y_eq_f4`: exact identity `8 y³ · y(2 • P) = f₄(x)` for `y ≠ 0`.
   - `exact_order_four_iff`: `2 • P ≠ 0 ∧ 4 • P = 0 ↔ y ≠ 0 ∧ f₄(x) = 0`.
3. **Explicit Bézout coprimality & separability identities in `F[X]`**:
   - `f4_g_bezout`: `U₁ * f₄ + V₁ * (x³ + a x + b) = C ((4 a³ + 27 b²)²)` (exact integer identity,
     constant `1`!), proving `IsCoprime (f4Poly a b) (gPoly a b)` and `f₄(x) = 0 → x³ + a x + b ≠ 0`.
   - `f4_derivative_bezout`: `U₂ * f₄ + V₂ * derivative f₄ = C (32 * (4 a³ + 27 b²)²)` (exact
     integer identity, constant `32 = 2⁵`), proving `IsCoprime (f4Poly a b) (derivative (f4Poly a b))`
     and `Polynomial.Separable (f4Poly a b)` whenever `(2 : F) ≠ 0` and `4 a³ + 27 b² ≠ 0`.
4. **Finite cardinality bounds & doubling-fiber coset structure**:
   - `card_two_torsion_le_four`: every finite subset `S ⊆ E[2]` has `S.card ≤ 4`.
   - `card_four_torsion_le_sixteen`: every finite subset `S ⊆ E[4]` has `S.card ≤ 16`.
   - `doubling_fiber_coset` & `card_doubling_fiber_le_four`: for every `Q`, `{P | 2 • P = Q}` is
     empty or a translate of `E[2]` of cardinality `≤ 4`.
-/

open WeierstrassCurve
open WeierstrassCurve.Affine (Point)
open Polynomial

namespace FourTorsion

section PolynomialsAndBezout

variable {F : Type*} [Field F]

/-- Cubic RHS polynomial `g(x) = x³ + a x + b` of the short Weierstrass curve. -/
noncomputable def gPoly (a b : F) : F[X] :=
  X ^ 3 + C a * X + C b

/-- Reduced 4-torsion division polynomial
`f₄(x) = x⁶ + 5 a x⁴ + 20 b x³ - 5 a² x² - 4 a b x - 8 b² - a³`. -/
noncomputable def f4Poly (a b : F) : F[X] :=
  X ^ 6 + C (5 * a) * X ^ 4 + C (20 * b) * X ^ 3 - C (5 * a ^ 2) * X ^ 2 -
    C (4 * a * b) * X - C (8 * b ^ 2 + a ^ 3)

lemma eval_gPoly (a b x : F) :
    (gPoly a b).eval x = x ^ 3 + a * x + b := by
  simp [gPoly]

lemma eval_f4Poly (a b x : F) :
    (f4Poly a b).eval x =
      x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
        4 * a * b * x - 8 * b ^ 2 - a ^ 3 := by
  simp only [f4Poly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

lemma gPoly_monic (a b : F) : (gPoly a b).Monic := by
  unfold gPoly
  have h1 : (X ^ 3 : F[X]).Monic := monic_X_pow 3
  have hdeg : (C a * X + C b : F[X]).degree < (X ^ 3 : F[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le a) (by decide)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  rw [add_assoc]
  exact h1.add_of_left hdeg

lemma gPoly_natDegree (a b : F) : (gPoly a b).natDegree = 3 := by
  unfold gPoly
  rw [add_assoc]
  have hdeg : (C a * X + C b : F[X]).degree < (X ^ 3 : F[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le a) (by decide)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

lemma gPoly_ne_zero (a b : F) : gPoly a b ≠ 0 :=
  (gPoly_monic a b).ne_zero

lemma f4Poly_tail_degree_lt (a b : F) :
    (C (5 * a) * X ^ 4 + C (20 * b) * X ^ 3 - C (5 * a ^ 2) * X ^ 2 -
      C (4 * a * b) * X - C (8 * b ^ 2 + a ^ 3) : F[X]).degree < (X ^ 6 : F[X]).degree := by
  rw [degree_X_pow]
  have h4 : (C (5 * a) * X ^ 4 : F[X]).degree < (6 : WithBot ℕ) :=
    lt_of_le_of_lt (degree_C_mul_X_pow_le 4 _) (by decide)
  have h3 : (C (20 * b) * X ^ 3 : F[X]).degree < (6 : WithBot ℕ) :=
    lt_of_le_of_lt (degree_C_mul_X_pow_le 3 _) (by decide)
  have h2 : (C (5 * a ^ 2) * X ^ 2 : F[X]).degree < (6 : WithBot ℕ) :=
    lt_of_le_of_lt (degree_C_mul_X_pow_le 2 _) (by decide)
  have h1 : (C (4 * a * b) * X : F[X]).degree < (6 : WithBot ℕ) :=
    lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
  have h0 : (C (8 * b ^ 2 + a ^ 3) : F[X]).degree < (6 : WithBot ℕ) :=
    lt_of_le_of_lt degree_C_le (by decide)
  have h43 : (C (5 * a) * X ^ 4 + C (20 * b) * X ^ 3 : F[X]).degree < (6 : WithBot ℕ) :=
    lt_of_le_of_lt (degree_add_le _ _) (max_lt h4 h3)
  have h432 : (C (5 * a) * X ^ 4 + C (20 * b) * X ^ 3 - C (5 * a ^ 2) * X ^ 2 : F[X]).degree <
      (6 : WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt h43 h2)
  have h4321 : (C (5 * a) * X ^ 4 + C (20 * b) * X ^ 3 - C (5 * a ^ 2) * X ^ 2 -
      C (4 * a * b) * X : F[X]).degree < (6 : WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt h432 h1)
  exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt h4321 h0)

lemma f4Poly_eq_X6_add (a b : F) :
    f4Poly a b = X ^ 6 +
      (C (5 * a) * X ^ 4 + C (20 * b) * X ^ 3 - C (5 * a ^ 2) * X ^ 2 -
        C (4 * a * b) * X - C (8 * b ^ 2 + a ^ 3)) := by
  simp only [f4Poly]
  ring

lemma f4Poly_monic (a b : F) : (f4Poly a b).Monic := by
  rw [f4Poly_eq_X6_add]
  exact (monic_X_pow 6).add_of_left (f4Poly_tail_degree_lt a b)

lemma f4Poly_natDegree (a b : F) : (f4Poly a b).natDegree = 6 := by
  rw [f4Poly_eq_X6_add, natDegree_add_eq_left_of_degree_lt (f4Poly_tail_degree_lt a b),
      natDegree_X_pow]

lemma f4Poly_ne_zero (a b : F) : f4Poly a b ≠ 0 :=
  (f4Poly_monic a b).ne_zero

lemma derivative_f4Poly (a b : F) :
    Polynomial.derivative (f4Poly a b) =
      C (6 : F) * X ^ 5 + C (20 * a) * X ^ 3 + C (60 * b) * X ^ 2 -
        C (10 * a ^ 2) * X - C (4 * a * b) := by
  simp only [f4Poly, map_sub, map_add, derivative_mul, derivative_C,
    derivative_X_pow, derivative_X, zero_mul, zero_add, mul_one]
  simp only [map_mul, map_pow, map_natCast, map_ofNat, Nat.cast_ofNat]
  ring

/-- Exact Bézout cofactor `U₁` for `U₁ * f₄ + V₁ * g = C ((4 a³ + 27 b²)²)`. -/
noncomputable def bezoutU1 (a b : F) : F[X] :=
  C (-16 * a ^ 3 - 27 * b ^ 2) + C (27 * a * b) * X - C (18 * a ^ 2) * X ^ 2

/-- Exact Bézout cofactor `V₁` for `U₁ * f₄ + V₁ * g = C ((4 a³ + 27 b²)²)`. -/
noncomputable def bezoutV1 (a b : F) : F[X] :=
  C (61 * a ^ 3 * b + 513 * b ^ 3) - C (98 * a ^ 4 + 405 * a * b ^ 2) * X +
    C (234 * a ^ 2 * b) * X ^ 2 + C (88 * a ^ 3 + 27 * b ^ 2) * X ^ 3 -
    C (27 * a * b) * X ^ 4 + C (18 * a ^ 2) * X ^ 5

/-- Part (3a): Exact integer-coefficient Bézout identity `U₁ * f₄ + V₁ * g = C ((4 a³ + 27 b²)²)`
with unit leading constant `1` (holds in every characteristic). -/
theorem f4_g_bezout (a b : F) :
    bezoutU1 a b * f4Poly a b + bezoutV1 a b * gPoly a b =
      C ((4 * a ^ 3 + 27 * b ^ 2) ^ 2) := by
  simp only [bezoutU1, bezoutV1, f4Poly, gPoly, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]
  ring

/-- `f4Poly` and `gPoly` are coprime whenever `4 a³ + 27 b² ≠ 0`. -/
theorem f4_g_isCoprime {a b : F} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    IsCoprime (f4Poly a b) (gPoly a b) := by
  have hD2 : (4 * a ^ 3 + 27 * b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  refine ⟨C ((4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * bezoutU1 a b,
          C ((4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * bezoutV1 a b, ?_⟩
  calc
    C ((4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * bezoutU1 a b * f4Poly a b +
        C ((4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * bezoutV1 a b * gPoly a b
        = C ((4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ *
            (bezoutU1 a b * f4Poly a b + bezoutV1 a b * gPoly a b) := by ring
    _ = C ((4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * C ((4 * a ^ 3 + 27 * b ^ 2) ^ 2) := by
          rw [f4_g_bezout]
    _ = C (((4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * (4 * a ^ 3 + 27 * b ^ 2) ^ 2) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hD2, map_one]

/-- No root of `f₄(x)` can be a root of `g(x) = x³ + a x + b` when `4 a³ + 27 b² ≠ 0`. -/
theorem g_eval_ne_zero_of_f4_eval_eq_zero {a b x : F} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hf4 : (f4Poly a b).eval x = 0) :
    x ^ 3 + a * x + b ≠ 0 := by
  intro hg
  have h := congrArg (Polynomial.eval x) (f4_g_bezout a b)
  simp only [eval_add, eval_mul, eval_C, hf4, mul_zero, zero_add] at h
  rw [eval_gPoly, hg, mul_zero] at h
  exact pow_ne_zero 2 hD h.symm

/-- Exact Bézout cofactor `U₂` for `U₂ * f₄ + V₂ * f₄' = C (32 * (4 a³ + 27 b²)²)`. -/
noncomputable def bezoutU2 (a b : F) : F[X] :=
  C (-512 * a ^ 3 - 2916 * b ^ 2) + C (990 * a * b) * X + C (540 * a ^ 2) * X ^ 2 -
    C (270 * b) * X ^ 3 + C (180 * a) * X ^ 4

/-- Exact Bézout cofactor `V₂` for `U₂ * f₄ + V₂ * f₄' = C (32 * (4 a³ + 27 b²)²)`. -/
noncomputable def bezoutV2 (a b : F) : F[X] :=
  C (25 * a ^ 2 * b) + C (202 * a ^ 3 + 936 * b ^ 2) * X - C (390 * a * b) * X ^ 2 -
    C (140 * a ^ 2) * X ^ 3 + C (45 * b) * X ^ 4 - C (30 * a) * X ^ 5

/-- Part (3b): Exact integer-coefficient separability Bézout identity
`U₂ * f₄ + V₂ * f₄' = C (32 * (4 a³ + 27 b²)²)` with constant `32 = 2⁵`. -/
theorem f4_derivative_bezout (a b : F) :
    bezoutU2 a b * f4Poly a b + bezoutV2 a b * Polynomial.derivative (f4Poly a b) =
      C (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2) := by
  rw [derivative_f4Poly]
  simp only [bezoutU2, bezoutV2, f4Poly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

/-- `f4Poly a b` is separable whenever `(2 : F) ≠ 0` and `4 a³ + 27 b² ≠ 0` (even in char 3 or 5!). -/
theorem f4Poly_separable {a b : F} (h2 : (2 : F) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Polynomial.Separable (f4Poly a b) := by
  have h32 : (32 : F) ≠ 0 := by
    have h : (32 : F) = 2 ^ 5 := by norm_num
    rw [h]; exact pow_ne_zero 5 h2
  have hc : 32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2 ≠ 0 := mul_ne_zero h32 (pow_ne_zero 2 hD)
  refine ⟨C (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * bezoutU2 a b,
          C (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * bezoutV2 a b, ?_⟩
  calc
    C (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * bezoutU2 a b * f4Poly a b +
        C (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * bezoutV2 a b * Polynomial.derivative (f4Poly a b)
        = C (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ *
            (bezoutU2 a b * f4Poly a b + bezoutV2 a b * Polynomial.derivative (f4Poly a b)) := by
          ring
    _ = C (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * C (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2) := by
          rw [f4_derivative_bezout]
    _ = C ((32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)⁻¹ * (32 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2)) := by
          rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hc, map_one]

end PolynomialsAndBezout

section TorsionCharacterizationAndBounds

variable {F : Type*} [Field F] [DecidableEq F]

/-- Short Weierstrass curve `y² = x³ + a x + b`. -/
def shortW (a b : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

omit [DecidableEq F] in
lemma shortW_equation (a b x y : F) :
    (shortW a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp only [shortW]
  constructor <;> intro h <;> linear_combination h

omit [DecidableEq F] in
lemma shortW_negY (a b x y : F) : (shortW a b).negY x y = -y := by
  simp [Affine.negY, shortW]

omit [DecidableEq F] in
lemma shortW_Δ (a b : F) : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Exact `2`-torsion criterion for an affine point `P = (x, y)` on `shortW a b`. -/
theorem two_smul_eq_zero_iff {a b x y : F} (h2 : (2 : F) ≠ 0)
    (h : (shortW a b).Nonsingular x y) :
    (2 : ℕ) • (Point.some x y h : (shortW a b).Point) = 0 ↔ y = 0 := by
  rw [two_nsmul]
  by_cases hy : y = 0
  · constructor
    · intro _; exact hy
    · intro _
      exact Point.add_of_Y_eq rfl (by rw [shortW_negY, hy, neg_zero])
  · have hyn : y ≠ (shortW a b).negY x y := by
      rw [shortW_negY]
      intro hc
      exact hy ((mul_eq_zero.mp (show 2 * y = 0 by linear_combination hc)).resolve_left h2)
    rw [Point.add_of_Y_ne hyn]
    constructor
    · intro hc; rw [Point.zero_def] at hc; cases hc
    · intro h0; exact absurd h0 hy

omit [DecidableEq F] in
/-- Exact algebraic doubling `y`-coordinate identity `8 y³ · y(2 • P) = f₄(x)`. -/
theorem doubling_y_eq_f4 {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a * x + b) :
    let L : F := (3 * x ^ 2 + a) / (2 * y)
    let x2 : F := L ^ 2 - 2 * x
    let y2 : F := -(L * (x2 - x) + y)
    8 * y ^ 3 * y2 = (f4Poly a b).eval x := by
  intro L x2 y2
  rw [eval_f4Poly]
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have hL : 2 * y * L = 3 * x ^ 2 + a := mul_div_cancel₀ _ h2y
  have h8 : 8 * y ^ 3 * y2 =
      3 * x * (2 * y * L) * (4 * y ^ 2) - (2 * y * L) ^ 3 - 8 * y ^ 4 := by
    simp only [y2, x2]
    ring
  rw [h8, hL]
  linear_combination (12 * x * (3 * x ^ 2 + a) - 8 * (y ^ 2 + x ^ 3 + a * x + b)) * heq

/-- Part (2): Exact-order-4 characterization directly on Mathlib `WeierstrassCurve.Affine.Point`:
for any affine point `P = Point.some x y h` on `shortW a b` (`(2 : F) ≠ 0`),
`2 • P ≠ 0 ∧ 4 • P = 0 ↔ y ≠ 0 ∧ (f4Poly a b).eval x = 0`. -/
theorem exact_order_four_iff {a b x y : F} (h2 : (2 : F) ≠ 0)
    (h : (shortW a b).Nonsingular x y) :
    let P : (shortW a b).Point := Point.some x y h
    (2 : ℕ) • P ≠ 0 ∧ (4 : ℕ) • P = 0 ↔ y ≠ 0 ∧ (f4Poly a b).eval x = 0 := by
  intro P
  have h2iff : (2 : ℕ) • P = 0 ↔ y = 0 := two_smul_eq_zero_iff h2 h
  constructor
  · rintro ⟨h2ne, h4eq⟩
    have hy : y ≠ 0 := fun hy0 => h2ne (h2iff.mpr hy0)
    have hyn : y ≠ (shortW a b).negY x y := by
      rw [shortW_negY]
      intro hc
      exact hy ((mul_eq_zero.mp (show 2 * y = 0 by linear_combination hc)).resolve_left h2)
    have h2P : (2 : ℕ) • P =
        Point.some ((shortW a b).addX x x ((shortW a b).slope x x y y))
          ((shortW a b).addY x x y ((shortW a b).slope x x y y))
          (Affine.nonsingular_add h h (fun hc => hyn hc.2)) := by
      rw [two_nsmul]
      exact Point.add_of_Y_ne hyn
    have h4eq' : (2 : ℕ) • ((2 : ℕ) • P) = 0 := by
      rw [← mul_nsmul]; exact h4eq
    rw [h2P, two_smul_eq_zero_iff h2] at h4eq'
    have hsl : (shortW a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
      rw [Affine.slope_of_Y_ne rfl hyn, shortW_negY]
      simp only [shortW]
      congr 1 <;> ring
    have hy2_eq : (shortW a b).addY x x y ((shortW a b).slope x x y y) =
        -(((3 * x ^ 2 + a) / (2 * y)) * (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x - x) + y) := by
      rw [Affine.addY, Affine.negAddY, Affine.addX, shortW_negY, hsl]
      simp only [shortW]
      ring
    have heq : y ^ 2 = x ^ 3 + a * x + b := (shortW_equation a b x y).mp h.1
    have hmul := doubling_y_eq_f4 h2 hy heq
    rw [hy2_eq] at h4eq'
    refine ⟨hy, ?_⟩
    rw [← hmul, h4eq', mul_zero]
  · rintro ⟨hy, hf4⟩
    have h2ne : (2 : ℕ) • P ≠ 0 := fun h0 => hy (h2iff.mp h0)
    have hyn : y ≠ (shortW a b).negY x y := by
      rw [shortW_negY]
      intro hc
      exact hy ((mul_eq_zero.mp (show 2 * y = 0 by linear_combination hc)).resolve_left h2)
    have h2P : (2 : ℕ) • P =
        Point.some ((shortW a b).addX x x ((shortW a b).slope x x y y))
          ((shortW a b).addY x x y ((shortW a b).slope x x y y))
          (Affine.nonsingular_add h h (fun hc => hyn hc.2)) := by
      rw [two_nsmul]
      exact Point.add_of_Y_ne hyn
    have hsl : (shortW a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
      rw [Affine.slope_of_Y_ne rfl hyn, shortW_negY]
      simp only [shortW]
      congr 1 <;> ring
    have hy2_eq : (shortW a b).addY x x y ((shortW a b).slope x x y y) =
        -(((3 * x ^ 2 + a) / (2 * y)) * (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x - x) + y) := by
      rw [Affine.addY, Affine.negAddY, Affine.addX, shortW_negY, hsl]
      simp only [shortW]
      ring
    have heq : y ^ 2 = x ^ 3 + a * x + b := (shortW_equation a b x y).mp h.1
    have hmul := doubling_y_eq_f4 h2 hy heq
    rw [hf4] at hmul
    have h8y3 : 8 * y ^ 3 ≠ 0 := by
      have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
      exact mul_ne_zero h8 (pow_ne_zero 3 hy)
    have hy2_zero : (shortW a b).addY x x y ((shortW a b).slope x x y y) = 0 := by
      rw [hy2_eq]
      exact (mul_eq_zero.mp hmul).resolve_left h8y3
    refine ⟨h2ne, ?_⟩
    have h4 : (4 : ℕ) • P = (2 : ℕ) • ((2 : ℕ) • P) := by rw [← mul_nsmul]
    rw [h4, h2P, two_smul_eq_zero_iff h2]
    exact hy2_zero

/-- Helper `x`-coordinate projection (`0` at `Point.zero`, `x` at `Point.some x y h`). -/
def ptX {a b : F} : (shortW a b).Point → F
  | Point.zero => 0
  | Point.some x _ _ => x

/-- For any `x₀ : F`, at most 2 affine points on `shortW a b` share `x`-coordinate `x₀`. -/
lemma card_filter_ptX_le_two {a b : F} (S : Finset (shortW a b).Point) (x₀ : F)
    (hno0 : (0 : (shortW a b).Point) ∉ S) :
    (S.filter (fun P => ptX P = x₀)).card ≤ 2 := by
  by_cases hne : (S.filter (fun P => ptX P = x₀)).Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    have hP₀_mem : P₀ ∈ S := (Finset.mem_filter.mp hP₀).1
    have hP₀_x : ptX P₀ = x₀ := (Finset.mem_filter.mp hP₀).2
    cases P₀ with
    | zero => exact absurd hP₀_mem (by rwa [Point.zero_def] at hno0)
    | some x1 y1 h1 =>
      simp only [ptX] at hP₀_x
      subst hP₀_x
      have hsub : S.filter (fun P => ptX P = x1) ⊆
          {Point.some x1 y1 h1, -(Point.some x1 y1 h1 : (shortW a b).Point)} := by
        intro Q hQ
        have hQ_mem : Q ∈ S := (Finset.mem_filter.mp hQ).1
        have hQ_x : ptX Q = x1 := (Finset.mem_filter.mp hQ).2
        cases Q with
        | zero => exact absurd hQ_mem (by rwa [Point.zero_def] at hno0)
        | some x2 y2 h2 =>
          simp only [ptX] at hQ_x
          subst x2
          have heq1 := (shortW_equation a b x1 y1).mp h1.1
          have heq2 := (shortW_equation a b x1 y2).mp h2.1
          have hsq : y2 ^ 2 = y1 ^ 2 := by linear_combination heq2 - heq1
          simp only [Finset.mem_insert, Finset.mem_singleton, Point.neg_some, shortW_negY]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy | hny
          · left; exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, hy⟩
          · right; exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, hny⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Part (4a): Exact 2-torsion cardinality bound: every finite set `S` of 2-torsion points on
`shortW a b` (`(2 : F) ≠ 0`) has `S.card ≤ 4` (`1` zero + at most `3` affine 2-torsion points). -/
theorem card_two_torsion_le_four {a b : F} (h2 : (2 : F) ≠ 0)
    (S : Finset (shortW a b).Point) (hS : ∀ P ∈ S, (2 : ℕ) • P = 0) :
    S.card ≤ 4 := by
  let S0 := S.filter (fun P => P = 0)
  let S2 := S.filter (fun P => P ≠ 0)
  have hpart : S.card = S0.card + S2.card := by
    have hdisj : Disjoint S0 S2 :=
      Finset.disjoint_left.mpr fun P h1 h2' => (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1).2
    have hunion : S0 ∪ S2 = S := by
      ext P; simp only [S0, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hp : P = 0 <;> [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS0 : S0.card ≤ 1 := by
    have hsub : S0 ⊆ {0} := fun P hP => Finset.mem_singleton.mpr (Finset.mem_filter.mp hP).2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hS2 : S2.card ≤ 3 := by
    have hinj : Set.InjOn ptX (S2 : Set (shortW a b).Point) := by
      intro P hP Q hQ hxy
      have hPm := Finset.mem_filter.mp hP
      have hQm := Finset.mem_filter.mp hQ
      cases P with
      | zero => exact absurd (Point.zero_def.symm) hPm.2
      | some x1 y1 h1 =>
        cases Q with
        | zero => exact absurd (Point.zero_def.symm) hQm.2
        | some x2 y2 h2' =>
          simp only [ptX] at hxy
          have hy1 : y1 = 0 := (two_smul_eq_zero_iff h2 h1).mp (hS _ hPm.1)
          have hy2 : y2 = 0 := (two_smul_eq_zero_iff h2 h2').mp (hS _ hQm.1)
          exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hxy, hy1.trans hy2.symm⟩
    have himg : S2.image ptX ⊆ (gPoly a b).roots.toFinset := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
      have hPm := Finset.mem_filter.mp hP
      cases P with
      | zero => exact absurd Point.zero_def.symm hPm.2
      | some x1 y1 h1 =>
        simp only [ptX, Multiset.mem_toFinset, Polynomial.mem_roots (gPoly_ne_zero a b),
          Polynomial.IsRoot, eval_gPoly]
        have hy1 : y1 = 0 := (two_smul_eq_zero_iff h2 h1).mp (hS _ hPm.1)
        have heq := (shortW_equation a b x1 y1).mp h1.1
        rw [hy1] at heq
        linear_combination -heq
    calc
      S2.card = (S2.image ptX).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (gPoly a b).roots.toFinset.card := Finset.card_le_card himg
      _ ≤ (gPoly a b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (gPoly a b).natDegree := Polynomial.card_roots' _
      _ = 3 := gPoly_natDegree a b
  omega

/-- Part (4b): Exact 4-torsion cardinality bound: every finite set `S` of 4-torsion points on
`shortW a b` (`(2 : F) ≠ 0`) has `S.card ≤ 16` (`≤ 4` in `E[2]` + `≤ 12` of exact order `4`). -/
theorem card_four_torsion_le_sixteen {a b : F} (h2 : (2 : F) ≠ 0)
    (S : Finset (shortW a b).Point) (hS : ∀ P ∈ S, (4 : ℕ) • P = 0) :
    S.card ≤ 16 := by
  let S2 := S.filter (fun P => (2 : ℕ) • P = 0)
  let S4 := S.filter (fun P => (2 : ℕ) • P ≠ 0)
  have hpart : S.card = S2.card + S4.card := by
    have hdisj : Disjoint S2 S4 :=
      Finset.disjoint_left.mpr fun P h1 h2' => (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1).2
    have hunion : S2 ∪ S4 = S := by
      ext P; simp only [S2, S4, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hp : (2 : ℕ) • P = 0 <;> [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS2 : S2.card ≤ 4 :=
    card_two_torsion_le_four h2 S2 (fun P hP => (Finset.mem_filter.mp hP).2)
  have hno0 : (0 : (shortW a b).Point) ∉ S4 := by
    intro h0
    exact (Finset.mem_filter.mp h0).2 (by simp)
  have himg : S4.image ptX ⊆ (f4Poly a b).roots.toFinset := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
    have hPm := Finset.mem_filter.mp hP
    cases P with
    | zero => exact absurd (by rw [← Point.zero_def]; simp) hPm.2
    | some x1 y1 h1 =>
      simp only [ptX, Multiset.mem_toFinset, Polynomial.mem_roots (f4Poly_ne_zero a b),
        Polynomial.IsRoot]
      exact ((exact_order_four_iff h2 h1).mp ⟨hPm.2, hS _ hPm.1⟩).2
  have hS4 : S4.card ≤ 12 := by
    have hfib : S4.card ≤ ∑ x ∈ S4.image ptX, (S4.filter (fun P => ptX P = x)).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro P hP
        exact Finset.mem_biUnion.mpr ⟨ptX P, Finset.mem_image_of_mem ptX hP,
          Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
      · intro x _ y _ hxy
        exact Finset.disjoint_left.mpr fun P hPx hPy =>
          hxy ((Finset.mem_filter.mp hPx).2.symm.trans (Finset.mem_filter.mp hPy).2)
    have hsum_le : ∑ x ∈ S4.image ptX, (S4.filter (fun P => ptX P = x)).card ≤
        ∑ _x ∈ S4.image ptX, 2 :=
      Finset.sum_le_sum fun x _ => card_filter_ptX_le_two S4 x hno0
    have hroots : (S4.image ptX).card ≤ 6 :=
      calc
        (S4.image ptX).card ≤ (f4Poly a b).roots.toFinset.card := Finset.card_le_card himg
        _ ≤ (f4Poly a b).roots.card := Multiset.toFinset_card_le _
        _ ≤ (f4Poly a b).natDegree := Polynomial.card_roots' _
        _ = 6 := f4Poly_natDegree a b
    calc
      S4.card ≤ ∑ x ∈ S4.image ptX, (S4.filter (fun P => ptX P = x)).card := hfib
      _ ≤ ∑ _x ∈ S4.image ptX, 2 := hsum_le
      _ = (S4.image ptX).card * 2 := by simp
      _ ≤ 6 * 2 := Nat.mul_le_mul_right 2 hroots
      _ = 12 := by norm_num
  omega

/-- Part (4c): Exact `E[2]`-coset characterization of doubling fibers `{P | 2 • P = Q}`. -/
theorem doubling_fiber_coset {a b : F} {P₀ Q : (shortW a b).Point}
    (hP₀ : (2 : ℕ) • P₀ = Q) (P : (shortW a b).Point) :
    (2 : ℕ) • P = Q ↔ (2 : ℕ) • (P - P₀) = 0 := by
  rw [smul_sub, hP₀, sub_eq_zero]

/-- Part (4d): Every finite doubling fiber `{P ∈ S | 2 • P = Q}` has cardinality `≤ 4`. -/
theorem card_doubling_fiber_le_four {a b : F} (h2 : (2 : F) ≠ 0)
    (S : Finset (shortW a b).Point) (Q : (shortW a b).Point)
    (hS : ∀ P ∈ S, (2 : ℕ) • P = Q) :
    S.card ≤ 4 := by
  by_cases hne : S.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    let T := S.image (fun P => P - P₀)
    have hT_card : T.card = S.card :=
      Finset.card_image_of_injective S (fun _ _ h => sub_left_injective h)
    have hT_2 : ∀ R ∈ T, (2 : ℕ) • R = 0 := by
      intro R hR
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hR
      exact (doubling_fiber_coset (hS P₀ hP₀) P).mp (hS P hP)
    rw [← hT_card]
    exact card_two_torsion_le_four h2 T hT_2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end TorsionCharacterizationAndBounds

end FourTorsion
