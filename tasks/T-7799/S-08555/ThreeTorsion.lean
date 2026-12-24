import Mathlib

/-!
# 3-Torsion Division Polynomial `ψ₃`, Inflection-Point Characterization, and `|E[3]| ∈ {1, 3, 9}`

For any short Weierstrass elliptic curve `E : y^2 = x^3 + a*x + b` over a field `F`
with `(2 : F) ≠ 0`, `(3 : F) ≠ 0`, and non-vanishing discriminant `4*a^3 + 27*b^2 ≠ 0`,
we formalize directly on Mathlib's `WeierstrassCurve.Affine.Point`:

1. The 3-torsion division polynomial `psi3 a b = 3*X^4 + 6*a*X^2 + 12*b*X - a^2`,
   its exact degree `natDegree (psi3 a b) = 4`, and its derivative `12 * (X^3 + a*X + b)`.
2. Explicit polynomial Bézout identities proving `IsCoprime (psi3 a b) (X^3 + a*X + b)`
   and separability `IsCoprime (psi3 a b) (derivative (psi3 a b))` (`Separable (psi3 a b)`).
3. The exact inflection-point / 3-torsion theorem directly on `WeierstrassCurve.Affine.Point`:
   `3 • Point.some x y h = 0 ↔ y ≠ 0 ∧ (psi3 a b).eval x = 0`
   (and equivalently `↔ (psi3 a b).eval x = 0` when `4*a^3 + 27*b^2 ≠ 0`).
4. Finiteness and cardinality classification of the 3-torsion subgroup `E[3]`:
   `Finite (threeTorsion a b)`, `Nat.card (threeTorsion a b) ≤ 9`,
   every nonzero element of `E[3]` has exact additive order `3`,
   and `Nat.card (threeTorsion a b) ∈ ({1, 3, 9} : Set ℕ)`.
-/

open Polynomial WeierstrassCurve

namespace ThreeTorsion

section CurveDefinitions

variable {F : Type*} [Field F]

/-- Short Weierstrass affine curve `y^2 = x^3 + a*x + b` over `F`. -/
def swCurve (a b : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Right-hand cubic polynomial `f(X) = X^3 + a*X + b`. -/
noncomputable def fPoly (a b : F) : F[X] :=
  X ^ 3 + C a * X + C b

/-- 3-torsion division polynomial `ψ₃(X) = 3*X^4 + 6*a*X^2 + 12*b*X - a^2`. -/
noncomputable def psi3 (a b : F) : F[X] :=
  C 3 * X ^ 4 + C (6 * a) * X ^ 2 + C (12 * b) * X - C (a ^ 2)

@[simp]
theorem fPoly_eval (a b x : F) : (fPoly a b).eval x = x ^ 3 + a * x + b := by
  simp [fPoly]

@[simp]
theorem psi3_eval (a b x : F) :
    (psi3 a b).eval x = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2 := by
  simp [psi3]

lemma sw_negY (a b x y : F) : (swCurve a b).negY x y = -y := by
  simp [swCurve, WeierstrassCurve.Affine.negY]

lemma sw_equation_iff (a b x y : F) :
    (swCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp [swCurve, WeierstrassCurve.Affine.equation_iff]

lemma sw_polynomialY (a b x y : F) :
    (swCurve a b).polynomialY.evalEval x y = 2 * y := by
  simp [swCurve, WeierstrassCurve.Affine.evalEval_polynomialY]

lemma sw_polynomialX (a b x y : F) :
    (swCurve a b).polynomialX.evalEval x y = -(3 * x ^ 2 + a) := by
  simp [swCurve, WeierstrassCurve.Affine.evalEval_polynomialX]

lemma sw_nonsingular_of_eq {a b x y : F} (h2 : (2 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (heq : y ^ 2 = x ^ 3 + a * x + b) :
    (swCurve a b).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨(sw_equation_iff a b x y).mpr heq, ?_⟩
  simp only [swCurve, zero_mul, sub_zero]
  by_contra h
  push Not at h
  rcases h with ⟨hx0, hy0⟩
  have hy : y = 0 := by
    have h2y : 2 * y = 0 := by linear_combination hy0
    exact (mul_eq_zero.mp h2y).resolve_left h2
  have hx : 3 * x ^ 2 + a = 0 := by linear_combination -hx0
  have hcub : x ^ 3 + a * x + b = 0 := by
    rw [← heq, hy]
    ring
  apply hΔ
  linear_combination (4 * a ^ 2 + 15 * a * x ^ 2 + 9 * x ^ 4) * hx +
    (27 * b - 27 * x ^ 3 - 27 * a * x) * hcub

end CurveDefinitions

section DivisionPolynomial

variable {F : Type*} [Field F]

/-- Coefficient 4 of `psi3 a b` is `3`. -/
theorem psi3_coeff_four (a b : F) : (psi3 a b).coeff 4 = 3 := by
  simp only [psi3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

/-- `psi3 a b` is nonzero whenever `char F ≠ 3`. -/
theorem psi3_ne_zero (a b : F) (h3 : (3 : F) ≠ 0) : psi3 a b ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : F[X] => p.coeff 4) h0
  rw [psi3_coeff_four, Polynomial.coeff_zero] at hc
  exact h3 hc

/-- The degree of `psi3 a b` is at most 4. -/
theorem psi3_natDegree_le (a b : F) : (psi3 a b).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [psi3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have h4 : n ≠ 4 := by omega
  have h2 : n ≠ 2 := by omega
  have h1 : n ≠ 1 := by omega
  have h0 : n ≠ 0 := by omega
  simp [h4, h2, h1, h0]

/-- Exact degree of `psi3 a b` is `4` whenever `(3 : F) ≠ 0`. -/
theorem psi3_natDegree (a b : F) (h3 : (3 : F) ≠ 0) : (psi3 a b).natDegree = 4 := by
  apply le_antisymm (psi3_natDegree_le a b)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [psi3_coeff_four]
  exact h3

/-- Formal derivative of `psi3` is `12 * (X^3 + a*X + b)`. -/
theorem psi3_derivative (a b : F) :
    Polynomial.derivative (psi3 a b) = C 12 * fPoly a b := by
  simp only [psi3, fPoly, map_sub, map_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X_pow, Polynomial.derivative_X]
  simp only [map_mul, map_ofNat, Nat.cast_ofNat]
  ring

/-- Exact polynomial Bézout identity relating `psi3` and `fPoly` to the discriminant `4*a^3 + 27*b^2`. -/
theorem psi3_fPoly_bezout_identity (a b : F) :
    (-C 3 * X ^ 2 - C (4 * a)) * psi3 a b +
    (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)) * fPoly a b =
    C (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [psi3, fPoly, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- `psi3 a b` and `fPoly a b` are coprime whenever `4*a^3 + 27*b^2 ≠ 0`. -/
theorem psi3_isCoprime_fPoly (a b : F) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    IsCoprime (psi3 a b) (fPoly a b) := by
  refine ⟨C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (-C 3 * X ^ 2 - C (4 * a)),
          C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)), ?_⟩
  calc
    C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (-C 3 * X ^ 2 - C (4 * a)) * psi3 a b +
      C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)) * fPoly a b
      = C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ *
          ((-C 3 * X ^ 2 - C (4 * a)) * psi3 a b +
           (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)) * fPoly a b) := by ring
    _ = C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * C (4 * a ^ 3 + 27 * b ^ 2) := by
          rw [psi3_fPoly_bezout_identity]
    _ = C ((4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (4 * a ^ 3 + 27 * b ^ 2)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hΔ, map_one]

/-- Exact polynomial Bézout identity relating `psi3` and `derivative (psi3)`. -/
theorem psi3_derivative_bezout_identity (a b : F) :
    C 12 * (-C 3 * X ^ 2 - C (4 * a)) * psi3 a b +
    (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)) * Polynomial.derivative (psi3 a b) =
    C (12 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  rw [psi3_derivative]
  calc
    C 12 * (-C 3 * X ^ 2 - C (4 * a)) * psi3 a b +
      (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)) * (C 12 * fPoly a b)
      = C 12 * ((-C 3 * X ^ 2 - C (4 * a)) * psi3 a b +
          (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)) * fPoly a b) := by ring
    _ = C 12 * C (4 * a ^ 3 + 27 * b ^ 2) := by rw [psi3_fPoly_bezout_identity]
    _ = C (12 * (4 * a ^ 3 + 27 * b ^ 2)) := by rw [← map_mul]

/-- `psi3 a b` and its derivative are coprime whenever `(2 : F) ≠ 0`, `(3 : F) ≠ 0`, and `Δ ≠ 0`. -/
theorem psi3_isCoprime_derivative (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    IsCoprime (psi3 a b) (Polynomial.derivative (psi3 a b)) := by
  have h12 : (12 : F) ≠ 0 := by
    have h12eq : (12 : F) = 2 * 2 * 3 := by ring
    rw [h12eq]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have hc : (12 * (4 * a ^ 3 + 27 * b ^ 2) : F) ≠ 0 := mul_ne_zero h12 hΔ
  refine ⟨C (12 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (C 12 * (-C 3 * X ^ 2 - C (4 * a))),
          C (12 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)), ?_⟩
  calc
    C (12 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (C 12 * (-C 3 * X ^ 2 - C (4 * a))) * psi3 a b +
      C (12 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)) *
        Polynomial.derivative (psi3 a b)
      = C (12 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ *
          (C 12 * (-C 3 * X ^ 2 - C (4 * a)) * psi3 a b +
           (C 9 * X ^ 3 + C (21 * a) * X + C (27 * b)) * Polynomial.derivative (psi3 a b)) := by ring
    _ = C (12 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * C (12 * (4 * a ^ 3 + 27 * b ^ 2)) := by
          rw [psi3_derivative_bezout_identity]
    _ = C ((12 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (12 * (4 * a ^ 3 + 27 * b ^ 2))) := by
          rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hc, map_one]

/-- `psi3 a b` is separable whenever `(2 : F) ≠ 0`, `(3 : F) ≠ 0`, and `4*a^3 + 27*b^2 ≠ 0`. -/
theorem psi3_separable (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (psi3 a b).Separable :=
  psi3_isCoprime_derivative a b h2 h3 hΔ

/-- No root of `psi3` is a root of the 2-torsion cubic `fPoly` when `4*a^3 + 27*b^2 ≠ 0`. -/
theorem fPoly_eval_ne_zero_of_psi3_eval_eq_zero {a b x : F}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hpsi : (psi3 a b).eval x = 0) :
    (fPoly a b).eval x ≠ 0 := by
  intro hf
  have hbez := congrArg (Polynomial.eval x) (psi3_fPoly_bezout_identity a b)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    hpsi, hf, mul_zero, add_zero] at hbez
  exact hΔ hbez.symm

/-- Conversely, no root of `fPoly` is a root of `psi3` when `4*a^3 + 27*b^2 ≠ 0`. -/
theorem psi3_eval_ne_zero_of_fPoly_eval_eq_zero {a b x : F}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hf : (fPoly a b).eval x = 0) :
    (psi3 a b).eval x ≠ 0 := fun hpsi =>
  fPoly_eval_ne_zero_of_psi3_eval_eq_zero hΔ hpsi hf

end DivisionPolynomial

section InflectionCharacterization

variable {F : Type*} [Field F] [DecidableEq F]

/-- Explicit tangent slope for doubling a point `(x, y)` with `y ≠ 0` on `swCurve a b`. -/
lemma sw_slope_self {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (swCurve a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
  have hyn : y ≠ (swCurve a b).negY x y := by
    rw [sw_negY]
    intro h
    apply hy
    have h2y : 2 * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2y).resolve_left h2
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyn, sw_negY]
  simp only [swCurve]
  ring

/-- Explicit doubling formula `2 • Point.some x y h` when `y ≠ 0`. -/
lemma sw_two_nsmul_some {a b x y : F} (h : (swCurve a b).Nonsingular x y)
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    let s := (3 * x ^ 2 + a) / (2 * y)
    let x₂ := s ^ 2 - 2 * x
    let y₂ := -(y + s * (x₂ - x))
    ∃ h₂ : (swCurve a b).Nonsingular x₂ y₂,
      2 • (WeierstrassCurve.Affine.Point.some x y h : (swCurve a b).Point) =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  have hyn : y ≠ (swCurve a b).negY x y := by
    rw [sw_negY]
    intro heq
    apply hy
    have h2y : 2 * y = 0 := by linear_combination heq
    exact (mul_eq_zero.mp h2y).resolve_left h2
  have hadd :
      (WeierstrassCurve.Affine.Point.some x y h : (swCurve a b).Point) +
        WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some
        ((swCurve a b).addX x x ((swCurve a b).slope x x y y))
        ((swCurve a b).addY x x y ((swCurve a b).slope x x y y))
        (WeierstrassCurve.Affine.nonsingular_add h h (fun hc => hyn hc.2)) :=
    WeierstrassCurve.Affine.Point.add_of_Y_ne hyn
  have hsl : (swCurve a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) :=
    sw_slope_self h2 hy
  have haddX : (swCurve a b).addX x x ((swCurve a b).slope x x y y) =
      ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x := by
    rw [hsl]
    simp only [swCurve, WeierstrassCurve.Affine.addX]
    ring
  have haddY : (swCurve a b).addY x x y ((swCurve a b).slope x x y y) =
      -(y + ((3 * x ^ 2 + a) / (2 * y)) *
        ((((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) - x)) := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, sw_negY]
    rw [haddX, hsl]
    ring
  have hns : (swCurve a b).Nonsingular
      (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x)
      (-(y + ((3 * x ^ 2 + a) / (2 * y)) *
        ((((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) - x))) := by
    rw [← haddY, ← haddX]
    exact WeierstrassCurve.Affine.nonsingular_add h h (fun hc => hyn hc.2)
  refine ⟨hns, ?_⟩
  rw [two_nsmul, hadd]
  exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨haddX, haddY⟩

/-- Any 2-torsion affine point `(x, 0)` is never 3-torsion (`3 • P ≠ 0`). -/
lemma sw_three_nsmul_ne_zero_of_y_eq_zero {a b x y : F}
    (h : (swCurve a b).Nonsingular x y) (hy : y = 0) :
    3 • (WeierstrassCurve.Affine.Point.some x y h : (swCurve a b).Point) ≠ 0 := by
  have hyn : y = (swCurve a b).negY x y := by
    rw [sw_negY, hy, neg_zero]
  have h20 : 2 • (WeierstrassCurve.Affine.Point.some x y h : (swCurve a b).Point) = 0 := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hyn
  have h3 : 3 • (WeierstrassCurve.Affine.Point.some x y h : (swCurve a b).Point) =
      WeierstrassCurve.Affine.Point.some x y h := by
    calc
      3 • (WeierstrassCurve.Affine.Point.some x y h : (swCurve a b).Point)
        = (2 + 1) • WeierstrassCurve.Affine.Point.some x y h := rfl
      _ = 2 • WeierstrassCurve.Affine.Point.some x y h +
            1 • WeierstrassCurve.Affine.Point.some x y h := add_nsmul _ 2 1
      _ = 0 + WeierstrassCurve.Affine.Point.some x y h := by rw [h20, one_nsmul]
      _ = WeierstrassCurve.Affine.Point.some x y h := zero_add _
  rw [h3]
  intro h0
  cases h0

/-- Equivalence `3 • P = 0 ↔ 2 • P = -P` in any additive group. -/
lemma three_nsmul_eq_zero_iff_two_nsmul_eq_neg {G : Type*} [AddCommGroup G] (P : G) :
    3 • P = 0 ↔ 2 • P = -P := by
  have h3 : 3 • P = 2 • P + P := by
    calc
      3 • P = (2 + 1) • P := rfl
      _ = 2 • P + 1 • P := add_nsmul P 2 1
      _ = 2 • P + P := by rw [one_nsmul]
  rw [h3, add_eq_zero_iff_eq_neg]

/-- Inflection-point / 3-torsion theorem directly on `WeierstrassCurve.Affine.Point`:
for any affine nonsingular point `P = Point.some x y h` over a field with `(2 : F) ≠ 0`,
`3 • P = 0 ↔ y ≠ 0 ∧ (psi3 a b).eval x = 0`. -/
theorem three_nsmul_eq_zero_iff {a b x y : F} (h : (swCurve a b).Nonsingular x y)
    (h2 : (2 : F) ≠ 0) :
    3 • (WeierstrassCurve.Affine.Point.some x y h : (swCurve a b).Point) = 0 ↔
      y ≠ 0 ∧ (psi3 a b).eval x = 0 := by
  have heq : y ^ 2 = x ^ 3 + a * x + b := (sw_equation_iff a b x y).mp h.left
  constructor
  · intro h3
    have hy : y ≠ 0 := fun hy0 => sw_three_nsmul_ne_zero_of_y_eq_zero h hy0 h3
    refine ⟨hy, ?_⟩
    rw [three_nsmul_eq_zero_iff_two_nsmul_eq_neg] at h3
    obtain ⟨h₂, h2P⟩ := sw_two_nsmul_some h h2 hy
    rw [h2P, WeierstrassCurve.Affine.Point.neg_some] at h3
    have hx₂ : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x = x :=
      (WeierstrassCurve.Affine.Point.some.inj h3).1
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
    have hnum : (3 * x ^ 2 + a) ^ 2 = 3 * x * (2 * y) ^ 2 := by
      have hsq : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 = 3 * x := by linear_combination hx₂
      rw [div_pow] at hsq
      exact (div_eq_iff (pow_ne_zero 2 h2y)).mp hsq
    rw [psi3_eval]
    linear_combination -hnum - 12 * x * heq
  · rintro ⟨hy, hpsi⟩
    rw [three_nsmul_eq_zero_iff_two_nsmul_eq_neg]
    obtain ⟨h₂, h2P⟩ := sw_two_nsmul_some h h2 hy
    rw [h2P, WeierstrassCurve.Affine.Point.neg_some]
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
    have hpsi' : 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2 = 0 := by
      simpa [psi3_eval] using hpsi
    have hx₂ : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x = x := by
      have hnum : (3 * x ^ 2 + a) ^ 2 = 3 * x * (2 * y) ^ 2 := by
        linear_combination -hpsi' - 12 * x * heq
      have hsq : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 = 3 * x := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 h2y)]
        exact hnum
      linear_combination hsq
    have hy₂ : -(y + ((3 * x ^ 2 + a) / (2 * y)) *
        ((((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) - x)) = (swCurve a b).negY x y := by
      rw [hx₂, sub_self, mul_zero, add_zero, sw_negY]
    exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hx₂, hy₂⟩

/-- When the curve is nonsingular (`4*a^3 + 27*b^2 ≠ 0`), `y ≠ 0` is automatic from `psi3(x) = 0`,
giving the unconditional characterization `3 • Point.some x y h = 0 ↔ (psi3 a b).eval x = 0`. -/
theorem three_nsmul_eq_zero_iff_psi3 {a b x y : F} (h : (swCurve a b).Nonsingular x y)
    (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    3 • (WeierstrassCurve.Affine.Point.some x y h : (swCurve a b).Point) = 0 ↔
      (psi3 a b).eval x = 0 := by
  rw [three_nsmul_eq_zero_iff h h2]
  refine ⟨fun hp => hp.2, fun hpsi => ⟨?_, hpsi⟩⟩
  intro hy0
  have heq : y ^ 2 = x ^ 3 + a * x + b := (sw_equation_iff a b x y).mp h.left
  have hf0 : (fPoly a b).eval x = 0 := by
    rw [fPoly_eval, ← heq, hy0]
    ring
  exact fPoly_eval_ne_zero_of_psi3_eval_eq_zero hΔ hpsi hf0

/-- Global point characterization on all of `(swCurve a b).Point`:
`3 • P = 0` iff `P = 0` or `P` is an affine point whose `x`-coordinate is a root of `psi3`. -/
theorem three_nsmul_eq_zero_iff_point {a b : F} (h2 : (2 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (P : (swCurve a b).Point) :
    3 • P = 0 ↔ P = 0 ∨ ∃ x y h, P = WeierstrassCurve.Affine.Point.some x y h ∧
      (psi3 a b).eval x = 0 := by
  cases P with
  | zero =>
    exact ⟨fun _ => Or.inl rfl, fun _ => smul_zero 3⟩
  | some x y h =>
    constructor
    · intro h3
      right
      exact ⟨x, y, h, rfl, (three_nsmul_eq_zero_iff_psi3 h h2 hΔ).mp h3⟩
    · rintro (h0 | ⟨x', y', h', heq, hpsi⟩)
      · cases h0
      · obtain ⟨rfl, rfl⟩ := WeierstrassCurve.Affine.Point.some.inj heq
        exact (three_nsmul_eq_zero_iff_psi3 h h2 hΔ).mpr hpsi

/-- 2-torsion and 3-torsion intersect trivially (`{0}`). -/
theorem two_and_three_torsion_trivial {a b : F} (P : (swCurve a b).Point)
    (h2P : 2 • P = 0) (h3P : 3 • P = 0) : P = 0 := by
  have h1 : 3 • P = 2 • P + P := by
    calc
      3 • P = (2 + 1) • P := rfl
      _ = 2 • P + 1 • P := add_nsmul P 2 1
      _ = 2 • P + P := by rw [one_nsmul]
  rw [h3P, h2P, zero_add] at h1
  exact h1.symm

end InflectionCharacterization

section ThreeTorsionSubgroup

variable {F : Type*} [Field F] [DecidableEq F]

/-- The 3-torsion subgroup `E[3] = {P ∈ E(F) | 3 • P = 0}` as an `AddSubgroup`. -/
def threeTorsion (a b : F) : AddSubgroup (swCurve a b).Point where
  carrier := {P | 3 • P = 0}
  zero_mem' := smul_zero 3
  add_mem' {P Q} hP hQ := by
    change 3 • (P + Q) = 0
    rw [smul_add, hP, hQ, add_zero]
  neg_mem' {P} hP := by
    change 3 • (-P) = 0
    rw [smul_neg, hP, neg_zero]

@[simp]
theorem mem_threeTorsion {a b : F} {P : (swCurve a b).Point} :
    P ∈ threeTorsion a b ↔ 3 • P = 0 := Iff.rfl

/-- Every element of `threeTorsion a b` satisfies `3 • P = 0` inside the subgroup. -/
theorem threeTorsion_nsmul_eq_zero {a b : F} (P : threeTorsion a b) : 3 • P = 0 := by
  ext
  exact P.2

/-- Every nonzero element of `threeTorsion a b` has exact additive order `3`. -/
theorem threeTorsion_addOrderOf_eq_three {a b : F} (P : threeTorsion a b) (hP : P ≠ 0) :
    addOrderOf P = 3 := by
  have hdvd : addOrderOf P ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero (threeTorsion_nsmul_eq_zero P)
  have hne1 : addOrderOf P ≠ 1 := by
    intro h1
    apply hP
    have h1P := addOrderOf_nsmul_eq_zero P
    rw [h1, one_nsmul] at h1P
    exact h1P
  exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

/-- The number of distinct roots of `psi3 a b` in `F` is at most 4. -/
theorem psi3_roots_toFinset_card_le (a b : F) (h3 : (3 : F) ≠ 0) :
    (psi3 a b).roots.toFinset.card ≤ 4 := by
  calc
    (psi3 a b).roots.toFinset.card ≤ (psi3 a b).roots.card := Multiset.toFinset_card_le _
    _ ≤ (psi3 a b).natDegree := Polynomial.card_roots' _
    _ = 4 := psi3_natDegree a b h3

/-- Helper: pick a canonical square root of `fPoly(x)` when one exists, else `0`. -/
noncomputable def chosenY (a b x : F) : F := by
  classical
  exact if h : ∃ y : F, y ^ 2 = (fPoly a b).eval x then Classical.choose h else 0

omit [DecidableEq F] in
lemma eq_chosenY_or_neg_chosenY {a b x y : F} (hy : y ^ 2 = (fPoly a b).eval x) :
    y = chosenY a b x ∨ y = -chosenY a b x := by
  classical
  have hex : ∃ z : F, z ^ 2 = (fPoly a b).eval x := ⟨y, hy⟩
  have hch : (chosenY a b x) ^ 2 = (fPoly a b).eval x := by
    unfold chosenY
    split_ifs
    exact Classical.choose_spec hex
  have hsq : y ^ 2 = (chosenY a b x) ^ 2 := hy.trans hch.symm
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Explicit injection from `E[3]` into `Option (roots(psi3) × Bool)`. -/
noncomputable def threeTorsionEncode (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    threeTorsion a b → Option ({x : F // x ∈ (psi3 a b).roots.toFinset} × Bool)
  | ⟨WeierstrassCurve.Affine.Point.zero, _⟩ => none
  | ⟨WeierstrassCurve.Affine.Point.some x y h, h3P⟩ =>
      some (⟨x, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (psi3_ne_zero a b h3), Polynomial.IsRoot]
        exact ((three_nsmul_eq_zero_iff h h2).mp h3P).2⟩,
        decide (y = chosenY a b x))

/-- `threeTorsionEncode` is injective. -/
theorem threeTorsionEncode_injective (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Function.Injective (threeTorsionEncode a b h2 h3) := by
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      simp only [threeTorsionEncode] at hPQ
      exact absurd hPQ (by simp)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      simp only [threeTorsionEncode] at hPQ
      exact absurd hPQ (by simp)
    | some x₂ y₂ h₂ =>
      simp only [threeTorsionEncode, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hPQ
      rcases hPQ with ⟨rfl, hb⟩
      have heq₁ : y₁ ^ 2 = (fPoly a b).eval x₁ := by
        rw [fPoly_eval]
        exact (sw_equation_iff a b x₁ y₁).mp h₁.left
      have heq₂ : y₂ ^ 2 = (fPoly a b).eval x₁ := by
        rw [fPoly_eval]
        exact (sw_equation_iff a b x₁ y₂).mp h₂.left
      have hy₁ := eq_chosenY_or_neg_chosenY heq₁
      have hy₂ := eq_chosenY_or_neg_chosenY heq₂
      have hy_eq : y₁ = y₂ := by
        by_cases h1c : y₁ = chosenY a b x₁
        · have h2c : y₂ = chosenY a b x₁ := by
            have hdec : decide (y₂ = chosenY a b x₁) = true := by
              rw [← hb, decide_eq_true_eq]
              exact h1c
            exact of_decide_eq_true hdec
          exact h1c.trans h2c.symm
        · have h2c : y₂ ≠ chosenY a b x₁ := by
            intro h2eq
            have hdec : decide (y₁ = chosenY a b x₁) = true := by
              rw [hb, decide_eq_true_eq]
              exact h2eq
            exact h1c (of_decide_eq_true hdec)
          exact (hy₁.resolve_left h1c).trans (hy₂.resolve_left h2c).symm
      subst hy_eq
      rfl

/-- The 3-torsion subgroup `E[3]` is finite whenever `(2 : F) ≠ 0` and `(3 : F) ≠ 0`. -/
theorem threeTorsion_finite (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Finite (threeTorsion a b) :=
  Finite.of_injective (threeTorsionEncode a b h2 h3) (threeTorsionEncode_injective a b h2 h3)

/-- The 3-torsion subgroup has cardinality at most `9`. -/
theorem threeTorsion_card_le_nine (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (threeTorsion a b) ≤ 9 := by
  have hle := Nat.card_le_card_of_injective
    (threeTorsionEncode a b h2 h3) (threeTorsionEncode_injective a b h2 h3)
  have hcod : Nat.card (Option ({x : F // x ∈ (psi3 a b).roots.toFinset} × Bool)) =
      (psi3 a b).roots.toFinset.card * 2 + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_bool]
  rw [hcod] at hle
  have hroots := psi3_roots_toFinset_card_le a b h3
  omega

/-- Every prime divisor of `Nat.card (threeTorsion a b)` must equal `3`. -/
theorem threeTorsion_prime_dvd_card_eq_three (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ Nat.card (threeTorsion a b)) : q = 3 := by
  have : Finite (threeTorsion a b) := threeTorsion_finite a b h2 h3
  let _ : Fintype (threeTorsion a b) := Fintype.ofFinite (threeTorsion a b)
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨P, hord⟩ := exists_prime_addOrderOf_dvd_card q hdvd
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hord
    exact hq.ne_one hord.symm
  rw [threeTorsion_addOrderOf_eq_three P hP0] at hord
  exact hord.symm

/-- Exact cardinality classification: `Nat.card (threeTorsion a b) ∈ {1, 3, 9}`. -/
theorem threeTorsion_card_mem (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (threeTorsion a b) ∈ ({1, 3, 9} : Set ℕ) := by
  have : Finite (threeTorsion a b) := threeTorsion_finite a b h2 h3
  have hpos : 0 < Nat.card (threeTorsion a b) := Nat.card_pos
  have hle : Nat.card (threeTorsion a b) ≤ 9 := threeTorsion_card_le_nine a b h2 h3
  have hprime := fun {q : ℕ} (hq : q.Prime) (hd : q ∣ Nat.card (threeTorsion a b)) =>
    threeTorsion_prime_dvd_card_eq_three a b h2 h3 hq hd
  set n := Nat.card (threeTorsion a b)
  have hne2 : n ≠ 2 := fun h => by
    have hq3 : 2 = 3 := hprime Nat.prime_two (by rw [h])
    omega
  have hne4 : n ≠ 4 := fun h => by
    have hq3 : 2 = 3 := hprime Nat.prime_two (by rw [h]; decide)
    omega
  have hne5 : n ≠ 5 := fun h => by
    have hq3 : 5 = 3 := hprime Nat.prime_five (by rw [h])
    omega
  have hne6 : n ≠ 6 := fun h => by
    have hq3 : 2 = 3 := hprime Nat.prime_two (by rw [h]; decide)
    omega
  have hne7 : n ≠ 7 := fun h => by
    have hq3 : 7 = 3 := hprime (by decide : Nat.Prime 7) (by rw [h])
    omega
  have hne8 : n ≠ 8 := fun h => by
    have hq3 : 2 = 3 := hprime Nat.prime_two (by rw [h]; decide)
    omega
  have hcases : n = 1 ∨ n = 3 ∨ n = 9 := by omega
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hcases

/-- Equivalent power-of-3 form: `∃ k ≤ 2, Nat.card (threeTorsion a b) = 3 ^ k`
(elementary abelian 3-group of `𝔽₃`-dimension at most 2). -/
theorem threeTorsion_card_eq_three_pow (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∃ k ≤ 2, Nat.card (threeTorsion a b) = 3 ^ k := by
  have hmem := threeTorsion_card_mem a b h2 h3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h3c | h9
  · exact ⟨0, by omega, by simpa using h1⟩
  · exact ⟨1, by omega, by simpa using h3c⟩
  · exact ⟨2, by omega, by simpa using h9⟩

end ThreeTorsionSubgroup

end ThreeTorsion
