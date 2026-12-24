import Mathlib

namespace ECDLP.LegendreJInvariant

open Polynomial

section Definitions

variable {F : Type*} [Field F]

/-- The Legendre elliptic curve `E_λ : y^2 = x(x - 1)(x - λ) = x^3 - (λ + 1)x^2 + λx`. -/
def legendreCurve (lam : F) : WeierstrassCurve F :=
  ⟨0, -(lam + 1), 0, lam, 0⟩

/-- Short Weierstrass coefficients obtained by depressing `x = X + (λ + 1)/3`:
    `a(λ) = -(λ^2 - λ + 1) / 3` and `b(λ) = -(λ + 1)(2λ - 1)(λ - 2) / 27`. -/
def shortA (lam : F) : F :=
  -(lam ^ 2 - lam + 1) / 3

def shortB (lam : F) : F :=
  -(lam + 1) * (2 * lam - 1) * (lam - 2) / 27

/-- Depressed short Weierstrass model `Y^2 = X^3 + a(λ)X + b(λ)` of `E_λ`. -/
def shortLegendreCurve (lam : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, shortA lam, shortB lam⟩

/-- The `x`-translation variable change `x = X + (λ + 1)/3, y = Y` (`u = 1, r = (λ + 1)/3, s = t = 0`). -/
def depressChange (lam : F) : WeierstrassCurve.VariableChange F :=
  ⟨1, (lam + 1) / 3, 0, 0⟩

/-- Exact Legendre `j`-invariant formula `j(λ) = 256 (λ^2 - λ + 1)^3 / (λ^2 (λ - 1)^2)`. -/
def legendreJ (lam : F) : F :=
  256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2)

/-- The six `S_3` cross-ratio transformations of `λ`. -/
def s3OrbitList (lam : F) : List F :=
  [lam, 1 - lam, 1 / lam, 1 / (1 - lam), (lam - 1) / lam, lam / (lam - 1)]

/-- The `S_3` cross-ratio orbit as a `Finset F`. -/
def s3Orbit [DecidableEq F] (lam : F) : Finset F :=
  {lam, 1 - lam, 1 / lam, 1 / (1 - lam), (lam - 1) / lam, lam / (lam - 1)}

end Definitions

/-! ### Part 1: Explicit `AddEquiv` to Depressed Short Weierstrass Form -/

section WeierstrassEquiv

variable {F : Type*} [Field F]

private theorem ne_zero_27 (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  have h : (27 : F) = 3 ^ 3 := by norm_num
  rw [h]
  exact pow_ne_zero 3 h3

/-- Applying `depressChange lam` (`x = X + (λ + 1)/3`) to `legendreCurve lam` yields
    exactly `shortLegendreCurve lam` whenever `3 ≠ 0` in `F`. -/
theorem depressChange_legendreCurve (h3 : (3 : F) ≠ 0) (lam : F) :
    depressChange lam • legendreCurve lam = shortLegendreCurve lam := by
  have h27 := ne_zero_27 h3
  ext
  · simp [depressChange, legendreCurve, shortLegendreCurve, WeierstrassCurve.variableChange_def]
  · simp [depressChange, legendreCurve, shortLegendreCurve, WeierstrassCurve.variableChange_def]
    field_simp [h3]
    ring
  · simp [depressChange, legendreCurve, shortLegendreCurve, WeierstrassCurve.variableChange_def]
  · simp [depressChange, legendreCurve, shortLegendreCurve, shortA,
      WeierstrassCurve.variableChange_def]
    field_simp [h3]
    ring
  · simp [depressChange, legendreCurve, shortLegendreCurve, shortB,
      WeierstrassCurve.variableChange_def]
    field_simp [h3, h27]
    ring

private theorem legendre_equation_iff_short (h3 : (3 : F) ≠ 0) (lam x y : F) :
    (legendreCurve lam).toAffine.Equation x y ↔
      (shortLegendreCurve lam).toAffine.Equation (x - (lam + 1) / 3) y := by
  have h27 := ne_zero_27 h3
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.toAffine,
    legendreCurve, shortLegendreCurve, shortA, shortB]
  constructor <;> intro h
  · have h' : y ^ 2 = x ^ 3 + -(lam + 1) * x ^ 2 + lam * x := by
      linear_combination h
    have hrhs : (x - (lam + 1) / 3) ^ 3 + -(lam ^ 2 - lam + 1) / 3 * (x - (lam + 1) / 3) +
        -(lam + 1) * (2 * lam - 1) * (lam - 2) / 27 = x ^ 3 + -(lam + 1) * x ^ 2 + lam * x := by
      field_simp [h3, h27]; ring
    linear_combination h' - hrhs
  · have h' : y ^ 2 = (x - (lam + 1) / 3) ^ 3 + -(lam ^ 2 - lam + 1) / 3 * (x - (lam + 1) / 3) +
        -(lam + 1) * (2 * lam - 1) * (lam - 2) / 27 := by
      linear_combination h
    have hrhs : (x - (lam + 1) / 3) ^ 3 + -(lam ^ 2 - lam + 1) / 3 * (x - (lam + 1) / 3) +
        -(lam + 1) * (2 * lam - 1) * (lam - 2) / 27 = x ^ 3 + -(lam + 1) * x ^ 2 + lam * x := by
      field_simp [h3, h27]; ring
    linear_combination h' + hrhs

private theorem legendre_nonsingular_iff_short (h3 : (3 : F) ≠ 0) (lam x y : F) :
    (legendreCurve lam).toAffine.Nonsingular x y ↔
      (shortLegendreCurve lam).toAffine.Nonsingular (x - (lam + 1) / 3) y := by
  have heq := legendre_equation_iff_short h3 lam x y
  simp only [WeierstrassCurve.Affine.nonsingular_iff', heq]
  have hdx : 0 * y - (3 * x ^ 2 + 2 * -(lam + 1) * x + lam) =
      0 * y - (3 * (x - (lam + 1) / 3) ^ 2 + 2 * 0 * (x - (lam + 1) / 3) + shortA lam) := by
    simp only [shortA]
    field_simp [h3]
    ring
  have hdy : 2 * y + 0 * x + 0 = 2 * y + 0 * (x - (lam + 1) / 3) + 0 := by ring
  simp only [WeierstrassCurve.toAffine, legendreCurve, shortLegendreCurve, hdx, hdy]

private theorem legendre_slope_eq_short [DecidableEq F] (h3 : (3 : F) ≠ 0) (lam x₁ x₂ y₁ y₂ : F) :
    (legendreCurve lam).toAffine.slope x₁ x₂ y₁ y₂ =
      (shortLegendreCurve lam).toAffine.slope (x₁ - (lam + 1) / 3) (x₂ - (lam + 1) / 3) y₁ y₂ := by
  simp only [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.toAffine, legendreCurve, shortLegendreCurve, shortA,
    zero_mul, mul_zero, sub_zero, add_zero]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    by_cases hy : y₁ = -y₂
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      have hnum : 3 * x₁ ^ 2 + 2 * -(lam + 1) * x₁ + lam =
          3 * (x₁ - (lam + 1) / 3) ^ 2 + -(lam ^ 2 - lam + 1) / 3 := by
        field_simp [h3]; ring
      rw [hnum]
  · have hxs : x₁ - (lam + 1) / 3 ≠ x₂ - (lam + 1) / 3 := by
      intro h; exact hx (by linear_combination h)
    simp only [hx, hxs, ↓reduceIte]
    congr 1
    ring

private theorem legendre_addX_sub (h3 : (3 : F) ≠ 0) (lam x₁ x₂ L : F) :
    (legendreCurve lam).toAffine.addX x₁ x₂ L - (lam + 1) / 3 =
      (shortLegendreCurve lam).toAffine.addX (x₁ - (lam + 1) / 3) (x₂ - (lam + 1) / 3) L := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine,
    legendreCurve, shortLegendreCurve]
  field_simp [h3]
  ring

private theorem legendre_addY_eq (h3 : (3 : F) ≠ 0) (lam x₁ x₂ y₁ L : F) :
    (legendreCurve lam).toAffine.addY x₁ x₂ y₁ L =
      (shortLegendreCurve lam).toAffine.addY (x₁ - (lam + 1) / 3) (x₂ - (lam + 1) / 3) y₁ L := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine,
    legendreCurve, shortLegendreCurve]
  field_simp [h3]
  ring

/-- Forward map `(x, y) ↦ (x - (λ + 1)/3, y)` on Mathlib's `WeierstrassCurve.Affine.Point`. -/
def legendreToShortFn (h3 : (3 : F) ≠ 0) (lam : F) :
    (legendreCurve lam).toAffine.Point → (shortLegendreCurve lam).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (x - (lam + 1) / 3) y ((legendre_nonsingular_iff_short h3 lam x y).mp h)

/-- Inverse map `(X, Y) ↦ (X + (λ + 1)/3, Y)` on Mathlib's `WeierstrassCurve.Affine.Point`. -/
def shortToLegendreFn (h3 : (3 : F) ≠ 0) (lam : F) :
    (shortLegendreCurve lam).toAffine.Point → (legendreCurve lam).toAffine.Point
  | .zero => .zero
  | .some X Y h =>
    .some (X + (lam + 1) / 3) Y ((legendre_nonsingular_iff_short h3 lam (X + (lam + 1) / 3) Y).mpr (by
      simpa [add_sub_cancel_right] using h))

/-- Explicit group isomorphism (`AddEquiv`) between Mathlib's `WeierstrassCurve.Affine.Point`
    for the Legendre curve `E_λ : y^2 = x^3 - (λ + 1)x^2 + λx` and its depressed short
    Weierstrass model `Y^2 = X^3 + a(λ)X + b(λ)` for any field `F` with `3 ≠ 0`. -/
def legendreToShortAddEquiv [DecidableEq F] (h3 : (3 : F) ≠ 0) (lam : F) :
    (legendreCurve lam).toAffine.Point ≃+ (shortLegendreCurve lam).toAffine.Point where
  toFun := legendreToShortFn h3 lam
  invFun := shortToLegendreFn h3 lam
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp [legendreToShortFn, shortToLegendreFn]
  right_inv P := by
    cases P with
    | zero => rfl
    | some X Y h =>
      simp [legendreToShortFn, shortToLegendreFn]
  map_add' P Q := by
    cases P with
    | zero =>
      change legendreToShortFn h3 lam (0 + Q) = 0 + legendreToShortFn h3 lam Q
      rw [zero_add, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change legendreToShortFn h3 lam (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) =
          legendreToShortFn h3 lam (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 0
        rw [add_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (legendreCurve lam).toAffine.negY x₂ y₂
        · rcases hxy with ⟨hx, hy⟩
          have hx' : x₁ - (lam + 1) / 3 = x₂ - (lam + 1) / 3 := by rw [hx]
          have hy' : y₁ = (shortLegendreCurve lam).toAffine.negY (x₂ - (lam + 1) / 3) y₂ := by
            simpa [WeierstrassCurve.Affine.negY, legendreCurve, shortLegendreCurve] using hy
          have hL := WeierstrassCurve.Affine.Point.add_of_Y_eq (h₁ := h₁) (h₂ := h₂) hx hy
          have hR := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := (legendre_nonsingular_iff_short h3 lam x₁ y₁).mp h₁)
            (h₂ := (legendre_nonsingular_iff_short h3 lam x₂ y₂).mp h₂) hx' hy'
          change legendreToShortFn h3 lam (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
            WeierstrassCurve.Affine.Point.some (x₁ - (lam + 1) / 3) y₁
              ((legendre_nonsingular_iff_short h3 lam x₁ y₁).mp h₁) +
            WeierstrassCurve.Affine.Point.some (x₂ - (lam + 1) / 3) y₂
              ((legendre_nonsingular_iff_short h3 lam x₂ y₂).mp h₂)
          rw [hL, hR]
          rfl
        · by_cases hx : x₁ = x₂
          · have hy : y₁ ≠ (legendreCurve lam).toAffine.negY x₂ y₂ :=
              fun hy => hxy ⟨hx, hy⟩
            have hy' : y₁ ≠ (shortLegendreCurve lam).toAffine.negY (x₂ - (lam + 1) / 3) y₂ := by
              simpa [WeierstrassCurve.Affine.negY, legendreCurve, shortLegendreCurve] using hy
            have hL := WeierstrassCurve.Affine.Point.add_of_Y_ne (h₁ := h₁) (h₂ := h₂) hy
            have hR := WeierstrassCurve.Affine.Point.add_of_Y_ne
              (h₁ := (legendre_nonsingular_iff_short h3 lam x₁ y₁).mp h₁)
              (h₂ := (legendre_nonsingular_iff_short h3 lam x₂ y₂).mp h₂) hy'
            change legendreToShortFn h3 lam (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
              WeierstrassCurve.Affine.Point.some (x₁ - (lam + 1) / 3) y₁
                ((legendre_nonsingular_iff_short h3 lam x₁ y₁).mp h₁) +
              WeierstrassCurve.Affine.Point.some (x₂ - (lam + 1) / 3) y₂
                ((legendre_nonsingular_iff_short h3 lam x₂ y₂).mp h₂)
            rw [hL, hR]
            simp only [legendreToShortFn, WeierstrassCurve.Affine.Point.some.injEq]
            rw [← legendre_slope_eq_short h3 lam x₁ x₂ y₁ y₂]
            exact ⟨legendre_addX_sub h3 lam x₁ x₂ _, legendre_addY_eq h3 lam x₁ x₂ y₁ _⟩
          · have hx' : x₁ - (lam + 1) / 3 ≠ x₂ - (lam + 1) / 3 := by
              intro h; exact hx (by linear_combination h)
            have hL := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hx
            have hR := WeierstrassCurve.Affine.Point.add_of_X_ne
              (h₁ := (legendre_nonsingular_iff_short h3 lam x₁ y₁).mp h₁)
              (h₂ := (legendre_nonsingular_iff_short h3 lam x₂ y₂).mp h₂) hx'
            change legendreToShortFn h3 lam (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
              WeierstrassCurve.Affine.Point.some (x₁ - (lam + 1) / 3) y₁
                ((legendre_nonsingular_iff_short h3 lam x₁ y₁).mp h₁) +
              WeierstrassCurve.Affine.Point.some (x₂ - (lam + 1) / 3) y₂
                ((legendre_nonsingular_iff_short h3 lam x₂ y₂).mp h₂)
            rw [hL, hR]
            simp only [legendreToShortFn, WeierstrassCurve.Affine.Point.some.injEq]
            rw [← legendre_slope_eq_short h3 lam x₁ x₂ y₁ y₂]
            exact ⟨legendre_addX_sub h3 lam x₁ x₂ _, legendre_addY_eq h3 lam x₁ x₂ y₁ _⟩

end WeierstrassEquiv

/-! ### Part 2: Exact Discriminant, `c₄`, and `j`-Invariant Formula -/

section JInvariant

variable {F : Type*} [Field F]

theorem legendreCurve_c4 (lam : F) :
    (legendreCurve lam).c₄ = 16 * (lam ^ 2 - lam + 1) := by
  simp [legendreCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem legendreCurve_disc (lam : F) :
    (legendreCurve lam).Δ = 16 * lam ^ 2 * (lam - 1) ^ 2 := by
  simp [legendreCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem legendreCurve_disc_ne_zero (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (legendreCurve lam).Δ ≠ 0 := by
  rw [legendreCurve_disc]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 h0)) (pow_ne_zero 2 (sub_ne_zero.mpr h1))

/-- Exact `j`-invariant formula for the Legendre curve `E_λ`:
    `c₄^3 / Δ = 256 * (λ^2 - λ + 1)^3 / (λ^2 * (λ - 1)^2)`. -/
theorem legendreCurve_j_eq (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (legendreCurve lam).c₄ ^ 3 / (legendreCurve lam).Δ = legendreJ lam := by
  rw [legendreCurve_c4, legendreCurve_disc, legendreJ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp [h16, h0, hsub]
  ring

/-- Matches Mathlib's `WeierstrassCurve.j` on `IsElliptic` directly. -/
theorem legendreCurve_elliptic_j_eq (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) [hE : (legendreCurve lam).IsElliptic] :
    (legendreCurve lam).j = legendreJ lam := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    ← div_eq_inv_mul]
  exact legendreCurve_j_eq h2 h0 h1

theorem shortLegendreCurve_j_eq (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (shortLegendreCurve lam).c₄ ^ 3 / (shortLegendreCurve lam).Δ = legendreJ lam := by
  rw [← depressChange_legendreCurve h3 lam]
  simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    depressChange, Units.val_one, one_pow, inv_one, one_mul]
  exact legendreCurve_j_eq h2 h0 h1

end JInvariant

/-! ### Part 3: `S_3` Cross-Ratio Invariance & Exact Degree-6 Factorization in `F[T]` -/

section S3AndFactorization

variable {F : Type*} [Field F]

theorem legendreJ_one_sub {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    legendreJ (1 - lam) = legendreJ lam := by
  unfold legendreJ
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h1s : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [h0, hsub, h1s]
  ring

theorem legendreJ_inv {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    legendreJ (1 / lam) = legendreJ lam := by
  unfold legendreJ
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h1s : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have hinv_sub : 1 / lam - 1 ≠ 0 := by
    intro h
    have h' : 1 / lam = 1 := sub_eq_zero.mp h
    rw [div_eq_iff h0] at h'
    exact h1 (by linear_combination -h')
  field_simp [h0, hsub, h1s, hinv_sub]
  ring

theorem legendreJ_inv_one_sub {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    legendreJ (1 / (1 - lam)) = legendreJ lam := by
  have h1s : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have h1s1 : 1 - lam ≠ 1 := by
    intro h
    exact h0 (by linear_combination -h)
  rw [legendreJ_inv h1s h1s1, legendreJ_one_sub h0 h1]

theorem legendreJ_sub_one_div {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    legendreJ ((lam - 1) / lam) = legendreJ lam := by
  have heq : (lam - 1) / lam = 1 - 1 / lam := by
    field_simp [h0]
  have hinv0 : 1 / lam ≠ 0 := div_ne_zero one_ne_zero h0
  have hinv1 : 1 / lam ≠ 1 := by
    intro h
    rw [div_eq_iff h0] at h
    exact h1 (by linear_combination -h)
  rw [heq, legendreJ_one_sub hinv0 hinv1, legendreJ_inv h0 h1]

theorem legendreJ_div_sub_one {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    legendreJ (lam / (lam - 1)) = legendreJ lam := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have heq : lam / (lam - 1) = 1 / ((lam - 1) / lam) := by
    field_simp [h0, hsub]
  have hq0 : (lam - 1) / lam ≠ 0 := div_ne_zero hsub h0
  have hq1 : (lam - 1) / lam ≠ 1 := by
    intro h
    rw [div_eq_iff h0] at h
    have : (-1 : F) = 0 := by linear_combination h
    exact neg_ne_zero.mpr one_ne_zero this
  rw [heq, legendreJ_inv hq0 hq1, legendreJ_sub_one_div h0 h1]

/-- Bundled `S_3` cross-ratio invariance across all 6 transformations. -/
theorem legendreJ_s3_invariant {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    ∀ μ ∈ s3OrbitList lam, legendreJ μ = legendreJ lam := by
  intro μ hμ
  simp only [s3OrbitList, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact legendreJ_one_sub h0 h1
  · exact legendreJ_inv h0 h1
  · exact legendreJ_inv_one_sub h0 h1
  · exact legendreJ_sub_one_div h0 h1
  · exact legendreJ_div_sub_one h0 h1

/-- Fast generic `CommRing` helper to distribute 4 cleared denominators without calling `ring` on `Polynomial F`. -/
private theorem deg6_distribute {R : Type*} [CommRing R]
    (a b c d k p0 p1 p2 p3 p4 p5 : R) :
    -(a * b * c * d) * (k * p0 * p1 * p2 * p3 * p4 * p5) =
      -(k * p0 * p1 * (a * p2) * (b * p3) * (c * p4) * (d * p5)) := by
  ring

/-- Fast generic `CommRing` polynomial identity underlying the degree-6 fiber factorization
    (parameterized by scalar `c` so `Polynomial.C 256` never triggers `OfNat` reduction). -/
private theorem deg6_commRing_identity {R : Type*} [CommRing R] (c t y : R) :
    (y ^ 2 * (y - 1) ^ 2) * (c * (t ^ 2 - t + 1) ^ 3) -
      (c * (y ^ 2 - y + 1) ^ 3) * t ^ 2 * (t - 1) ^ 2 =
    -(c * (t - y) * (t - (1 - y)) *
      (y * t - 1) * ((1 - y) * t - 1) *
      (y * t - (y - 1)) * ((y - 1) * t - y)) := by
  ring

private theorem mul_assoc3 {R : Type*} [CommRing R] (a b c d : R) :
    a * (b * c * d) = (a * b) * c * d := by
  ring

/-- Generalized degree-6 fiber factorization for any scalar `c : F`, avoiding `OfNat 256` unfolding. -/
private theorem legendre_degree6_factorization_aux (c : F) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (C c * (X ^ 2 - X + 1) ^ 3 -
        C (c * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2)) * X ^ 2 * (X - 1) ^ 2 :
        Polynomial F) =
      C c *
        (X - C lam) *
        (X - C (1 - lam)) *
        (X - C (1 / lam)) *
        (X - C (1 / (1 - lam))) *
        (X - C ((lam - 1) / lam)) *
        (X - C (lam / (lam - 1))) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h1s : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have hd : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 hsub)
  apply mul_left_cancel₀ (C_ne_zero.mpr hd)
  have hj : C (lam ^ 2 * (lam - 1) ^ 2) *
      C (c * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2)) =
      C (c * (lam ^ 2 - lam + 1) ^ 3) := by
    rw [← C_mul, mul_div_cancel₀ _ hd]
  have hf1 : C lam * (X - C (1 / lam)) = C lam * X - 1 := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h0, map_one]
  have hf2 : C (1 - lam) * (X - C (1 / (1 - lam))) = C (1 - lam) * X - 1 := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h1s, map_one]
  have hf3 : C lam * (X - C ((lam - 1) / lam)) = C lam * X - C (lam - 1) := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h0]
  have hf4 : C (lam - 1) * (X - C (lam / (lam - 1))) = C (lam - 1) * X - C lam := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hsub]
  have hsplit : C (lam ^ 2 * (lam - 1) ^ 2) =
      -(C lam * C (1 - lam) * C lam * C (lam - 1)) := by
    rw [← C_mul, ← C_mul, ← C_mul, ← C_neg]
    congr 1
    ring
  have hC_d : C (lam ^ 2 * (lam - 1) ^ 2) = C lam ^ 2 * (C lam - 1) ^ 2 := by
    rw [C.map_mul, C.map_pow, C.map_pow, C_sub, C.map_one]
  have hC_num : C (c * (lam ^ 2 - lam + 1) ^ 3) =
      C c * (C lam ^ 2 - C lam + 1) ^ 3 := by
    rw [C.map_mul, C.map_pow, C.map_add, C_sub, C.map_pow, C.map_one]
  have hC_1sub : C (1 - lam) = 1 - C lam := by rw [C_sub, C.map_one]
  have hC_sub1 : C (lam - 1) = C lam - 1 := by rw [C_sub, C.map_one]
  have hlhs : C (lam ^ 2 * (lam - 1) ^ 2) *
      (C c * (X ^ 2 - X + 1) ^ 3 -
        C (c * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2)) * X ^ 2 * (X - 1) ^ 2) =
      (C lam ^ 2 * (C lam - 1) ^ 2) * (C c * (X ^ 2 - X + 1) ^ 3) -
        (C c * (C lam ^ 2 - C lam + 1) ^ 3) * X ^ 2 * (X - 1) ^ 2 := by
    rw [mul_sub, mul_assoc3, hj, hC_num, hC_d]
  have hrhs : C (lam ^ 2 * (lam - 1) ^ 2) *
      (C c * (X - C lam) * (X - C (1 - lam)) * (X - C (1 / lam)) *
        (X - C (1 / (1 - lam))) * (X - C ((lam - 1) / lam)) * (X - C (lam / (lam - 1)))) =
      -(C c * (X - C lam) * (X - (1 - C lam)) *
        (C lam * X - 1) * ((1 - C lam) * X - 1) *
        (C lam * X - (C lam - 1)) * ((C lam - 1) * X - C lam)) := by
    have hdist := deg6_distribute
      (C lam) (C (1 - lam)) (C lam) (C (lam - 1))
      (C c) (X - C lam) (X - C (1 - lam)) (X - C (1 / lam))
      (X - C (1 / (1 - lam))) (X - C ((lam - 1) / lam)) (X - C (lam / (lam - 1)))
    rw [hsplit, hdist, hf1, hf2, hf3, hf4, hC_1sub, hC_sub1]
  rw [hlhs, hrhs]
  exact deg6_commRing_identity (C c) (X : Polynomial F) (C lam)

/-- Exact degree-6 fiber polynomial factorization in `Polynomial F` (valid over EVERY field `F`,
    including finite fields):
    `256 (T^2 - T + 1)^3 - j(λ) T^2 (T - 1)^2 = 256 ∏_{σ ∈ S_3} (T - σ(λ))`. -/
theorem legendre_degree6_factorization {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (C (256 : F) * (X ^ 2 - X + 1) ^ 3 - C (legendreJ lam) * X ^ 2 * (X - 1) ^ 2 : Polynomial F) =
      C (256 : F) *
        (X - C lam) *
        (X - C (1 - lam)) *
        (X - C (1 / lam)) *
        (X - C (1 / (1 - lam))) *
        (X - C ((lam - 1) / lam)) *
        (X - C (lam / (lam - 1))) :=
  legendre_degree6_factorization_aux (256 : F) h0 h1

/-- Exact fiber characterization: for `μ, λ ≠ 0, 1`, `j(μ) = j(λ)` if and only if
    `μ` lies in the `S_3` cross-ratio orbit of `λ`. -/
theorem legendreJ_eq_iff_mem_orbit (h2 : (2 : F) ≠ 0) {lam μ : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) :
    legendreJ μ = legendreJ lam ↔ μ ∈ s3OrbitList lam := by
  constructor
  · intro heq
    have hfac := congrArg (Polynomial.eval μ) (legendre_degree6_factorization h0 h1)
    simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one] at hfac
    have hzero : 256 * (μ ^ 2 - μ + 1) ^ 3 - legendreJ lam * μ ^ 2 * (μ - 1) ^ 2 = 0 := by
      rw [← heq, legendreJ]
      have hmul : 256 * (μ ^ 2 - μ + 1) ^ 3 / (μ ^ 2 * (μ - 1) ^ 2) * μ ^ 2 * (μ - 1) ^ 2 =
          256 * (μ ^ 2 - μ + 1) ^ 3 := by
        field_simp [hμ0, sub_ne_zero.mpr hμ1]
      rw [hmul, sub_self]
    rw [hzero] at hfac
    have h256 : (256 : F) ≠ 0 := by
      have : (256 : F) = 2 ^ 8 := by norm_num
      rw [this]; exact pow_ne_zero 8 h2
    have hprod := hfac.symm
    simp only [mul_eq_zero, h256, false_or, sub_eq_zero] at hprod
    simp only [s3OrbitList, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · exact legendreJ_s3_invariant h0 h1 μ

end S3AndFactorization

/-! ### Part 4: Exact Orbit-Size Classification (`j = 1728`, `j = 0`, Generic `j ≠ 0, 1728`) -/

section OrbitClassification

variable {F : Type*} [Field F]

/-- Algebraic identity governing `j(λ) = 1728`:
    `256 (λ^2 - λ + 1)^3 - 1728 λ^2 (λ - 1)^2 = 64 (λ + 1)^2 (2λ - 1)^2 (λ - 2)^2`. -/
theorem legendre_j_sub_1728_num (lam : F) :
    256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2) =
      64 * (lam + 1) ^ 2 * (2 * lam - 1) ^ 2 * (lam - 2) ^ 2 := by
  ring

/-- `j(λ) = 1728 ↔ λ ∈ {-1, 2, 1/2}` for `char F ≠ 2` and `λ ≠ 0, 1`. -/
theorem legendreJ_eq_1728_iff (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    legendreJ lam = 1728 ↔ lam = -1 ∨ lam = 2 ∨ lam = 1 / 2 := by
  have hd : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1))
  have h64 : (64 : F) ≠ 0 := by
    have : (64 : F) = 2 ^ 6 := by norm_num
    rw [this]; exact pow_ne_zero 6 h2
  rw [legendreJ, div_eq_iff hd, ← sub_eq_zero, legendre_j_sub_1728_num]
  simp only [mul_eq_zero, h64, false_or, pow_eq_zero_iff (by norm_num : 2 ≠ 0)]
  constructor
  · rintro ((h | h) | h)
    · left; linear_combination h
    · right; right; rw [eq_div_iff h2]; linear_combination h
    · right; left; linear_combination h
  · rintro (rfl | rfl | rfl)
    · left; left; ring
    · right; ring
    · left; right; field_simp [h2]; ring

/-- Orbit-size 3 theorem for `j(λ) = 1728` when `char F ≠ 2, 3`:
    `s3Orbit lam = {-1, 2, 1/2}` and `(s3Orbit lam).card = 3`. -/
theorem legendre_orbit_card_1728 [DecidableEq F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) (hj : legendreJ lam = 1728) :
    s3Orbit lam = {-1, 2, 1 / 2} ∧ (s3Orbit lam).card = 3 := by
  have hmem := (legendreJ_eq_1728_iff h2 h0 h1).mp hj
  have hne1 : (-1 : F) ≠ 2 := by
    intro h; exact h3 (by linear_combination -h)
  have hne2 : (-1 : F) ≠ 1 / 2 := by
    intro h; rw [eq_div_iff h2] at h; exact h3 (by linear_combination -h)
  have hne3 : (2 : F) ≠ 1 / 2 := by
    intro h; rw [eq_div_iff h2] at h; exact h3 (by linear_combination h)
  have horb : s3Orbit lam = {-1, 2, 1 / 2} := by
    rcases hmem with rfl | rfl | rfl
    · unfold s3Orbit
      have hc : (1 : F) / (1 - (-1)) = 1 / 2 := by norm_num
      have he : (-1 : F) / ((-1) - 1) = 1 / 2 := by field_simp [h2]; ring
      have hd : ((-1 : F) - 1) / (-1) = 2 := by norm_num
      have hb : (1 : F) / (-1) = -1 := by norm_num
      have ha : (1 : F) - (-1) = 2 := by ring
      rw [hc, he, hd, hb, ha]
      ext x; simp
    · unfold s3Orbit
      have hb : (1 : F) / (1 - 2) = -1 := by norm_num
      have hc : ((2 : F) - 1) / 2 = 1 / 2 := by norm_num
      have hd : (2 : F) / (2 - 1) = 2 := by norm_num
      have ha : (1 : F) - 2 = -1 := by ring
      rw [hb, hc, hd, ha]
      ext x; simp; tauto
    · unfold s3Orbit
      have hc : (1 : F) / (1 - 1 / 2) = 2 := by field_simp [h2]; ring
      have hd : ((1 : F) / 2 - 1) / (1 / 2) = -1 := by field_simp [h2]; ring
      have he : ((1 : F) / 2) / ((1 : F) / 2 - 1) = -1 := by field_simp [h2]; ring
      have hb : (1 : F) / (1 / 2) = 2 := by field_simp [h2]
      have ha : (1 : F) - 1 / 2 = 1 / 2 := by field_simp [h2]; ring
      rw [hc, hd, he, hb, ha]
      ext x; simp; tauto
  refine ⟨horb, ?_⟩
  rw [horb,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1, hne2⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact hne3),
    Finset.card_singleton]

/-- `j(λ) = 0 ↔ λ^2 - λ + 1 = 0` for `char F ≠ 2` and `λ ≠ 0, 1`. -/
theorem legendreJ_eq_zero_iff (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    legendreJ lam = 0 ↔ lam ^ 2 - lam + 1 = 0 := by
  have hd : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1))
  have h256 : (256 : F) ≠ 0 := by
    have : (256 : F) = 2 ^ 8 := by norm_num
    rw [this]; exact pow_ne_zero 8 h2
  rw [legendreJ, div_eq_zero_iff]
  simp only [hd, or_false, mul_eq_zero, h256, false_or,
    pow_eq_zero_iff (by norm_num : 3 ≠ 0)]

/-- Orbit-size 2 theorem for `j(λ) = 0` when `char F ≠ 2, 3`:
    `s3Orbit lam = {lam, 1 - lam}` and `(s3Orbit lam).card = 2`. -/
theorem legendre_orbit_card_zero [DecidableEq F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) (hj : legendreJ lam = 0) :
    s3Orbit lam = {lam, 1 - lam} ∧ (s3Orbit lam).card = 2 := by
  have hpoly : lam ^ 2 - lam + 1 = 0 := (legendreJ_eq_zero_iff h2 h0 h1).mp hj
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h1s : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have hinv : 1 / lam = 1 - lam := by
    rw [div_eq_iff h0]; linear_combination hpoly
  have hinv1 : 1 / (1 - lam) = lam := by
    rw [div_eq_iff h1s]; linear_combination hpoly
  have hq1 : (lam - 1) / lam = lam := by
    rw [div_eq_iff h0]; linear_combination -hpoly
  have hq2 : lam / (lam - 1) = 1 - lam := by
    rw [div_eq_iff hsub]; linear_combination hpoly
  have horb : s3Orbit lam = {lam, 1 - lam} := by
    unfold s3Orbit
    rw [hinv, hinv1, hq1, hq2]
    ext x; simp
  have hne : lam ≠ 1 - lam := by
    intro heq
    have h2l : 2 * lam = 1 := by linear_combination heq
    have : (3 : F) = 0 := by linear_combination 4 * hpoly - (2 * lam - 1) * h2l
    exact h3 this
  refine ⟨horb, ?_⟩
  rw [horb,
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne),
    Finset.card_singleton]

/-- Generic orbit-size 6 theorem: when `char F ≠ 2`, `λ ≠ 0, 1`, `j(λ) ≠ 0`, and `j(λ) ≠ 1728`,
    all 6 cross-ratio images in `s3Orbit lam` are pairwise distinct (`(s3Orbit lam).card = 6`). -/
theorem legendre_orbit_card_generic [DecidableEq F] (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hj0 : legendreJ lam ≠ 0) (hj1728 : legendreJ lam ≠ 1728) :
    (s3Orbit lam).card = 6 := by
  have hpoly : lam ^ 2 - lam + 1 ≠ 0 :=
    mt (legendreJ_eq_zero_iff h2 h0 h1).mpr hj0
  have h1728 : ¬ (lam = -1 ∨ lam = 2 ∨ lam = 1 / 2) :=
    mt (legendreJ_eq_1728_iff h2 h0 h1).mpr hj1728
  have hm1 : lam + 1 ≠ 0 := fun h => h1728 (Or.inl (by linear_combination h))
  have hm2 : lam - 2 ≠ 0 := fun h => h1728 (Or.inr (Or.inl (by linear_combination h)))
  have hhalf : 2 * lam - 1 ≠ 0 := fun h =>
    h1728 (Or.inr (Or.inr (by rw [eq_div_iff h2]; linear_combination h)))
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h1s : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have d01 : lam ≠ 1 - lam := fun h => hhalf (by linear_combination h)
  have d02 : lam ≠ 1 / lam := fun h => by
    rw [eq_div_iff h0] at h
    have : (lam - 1) * (lam + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with ha | hb
    · exact hsub ha
    · exact hm1 hb
  have d03 : lam ≠ 1 / (1 - lam) := fun h => by
    rw [eq_div_iff h1s] at h
    exact hpoly (by linear_combination -h)
  have d04 : lam ≠ (lam - 1) / lam := fun h => by
    rw [eq_div_iff h0] at h
    exact hpoly (by linear_combination h)
  have d05 : lam ≠ lam / (lam - 1) := fun h => by
    rw [eq_div_iff hsub] at h
    have : lam * (lam - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with ha | hb
    · exact h0 ha
    · exact hm2 hb
  have d12 : 1 - lam ≠ 1 / lam := fun h => by
    rw [eq_div_iff h0] at h
    exact hpoly (by linear_combination -h)
  have d13 : 1 - lam ≠ 1 / (1 - lam) := fun h => by
    rw [eq_div_iff h1s] at h
    have : lam * (lam - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with ha | hb
    · exact h0 ha
    · exact hm2 hb
  have d14 : 1 - lam ≠ (lam - 1) / lam := fun h => by
    rw [eq_div_iff h0] at h
    have : (lam - 1) * (lam + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with ha | hb
    · exact hsub ha
    · exact hm1 hb
  have d15 : 1 - lam ≠ lam / (lam - 1) := fun h => by
    rw [eq_div_iff hsub] at h
    exact hpoly (by linear_combination -h)
  have d23 : 1 / lam ≠ 1 / (1 - lam) := fun h => by
    rw [div_eq_div_iff h0 h1s] at h
    exact hhalf (by linear_combination -h)
  have d24 : 1 / lam ≠ (lam - 1) / lam := fun h => by
    rw [div_eq_div_iff h0 h0] at h
    have : lam * (lam - 2) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with ha | hb
    · exact h0 ha
    · exact hm2 hb
  have d25 : 1 / lam ≠ lam / (lam - 1) := fun h => by
    rw [div_eq_div_iff h0 hsub] at h
    exact hpoly (by linear_combination -h)
  have d34 : 1 / (1 - lam) ≠ (lam - 1) / lam := fun h => by
    rw [div_eq_div_iff h1s h0] at h
    exact hpoly (by linear_combination h)
  have d35 : 1 / (1 - lam) ≠ lam / (lam - 1) := fun h => by
    rw [div_eq_div_iff h1s hsub] at h
    have : (lam - 1) * (lam + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with ha | hb
    · exact hsub ha
    · exact hm1 hb
  have d45 : (lam - 1) / lam ≠ lam / (lam - 1) := fun h => by
    rw [div_eq_div_iff h0 hsub] at h
    exact hhalf (by linear_combination -h)
  unfold s3Orbit
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨d01, d02, d03, d04, d05⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨d12, d13, d14, d15⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨d23, d24, d25⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨d34, d35⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]
        exact d45),
      Finset.card_singleton]

end OrbitClassification

end ECDLP.LegendreJInvariant
