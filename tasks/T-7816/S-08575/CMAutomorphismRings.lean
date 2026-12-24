import Mathlib

/-!
# T-7816: CM Automorphism Rings `ℤ[i]` (`j = 1728`) and `ℤ[ω]` (`j = 0`) on Mathlib `Affine.Point`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) directly on Mathlib
`WeierstrassCurve.Affine.Point` over any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`:

1. **Gaussian CM on `E_a : y² = x³ + a x` (`a ≠ 0`, `i² = -1`)**:
   - `endoI`: explicit `AddEquiv` group automorphism `(x, y) ↦ (-x, i y)` on `(cm1728Curve a).Point`.
   - `endoI_endoI`, `endoI_char_eq`, `endoI_iter_four`: `endoI (endoI P) = -P`,
     `endoI (endoI P) + P = 0`, and `endoI^[4] P = P`.
   - `gaussEndo`, `gaussEndo_mul`, `gaussEndo_norm`: induced ring homomorphism `ℤ[i] → End(E_a)`
     and exact Gaussian norm composition `φ(m, -n) (φ(m, n) P) = (m² + n²) • P`.
2. **Eisenstein CM on `E_b : y² = x³ + b` (`b ≠ 0`, `ω² + ω + 1 = 0`)**:
   - `endoW`: explicit `AddEquiv` group automorphism `(x, y) ↦ (ω x, y)` on `(cm0Curve b).Point`.
   - `endoW_char_eq`, `endoW_iter_three`, `negEndoW_iter_six`: `endoW (endoW P) + endoW P + P = 0`,
     `endoW^[3] P = P`, and `(-endoW)^[6] P = P`.
   - `eisenEndo`, `eisenEndo_mul`, `eisenEndo_norm`: induced ring homomorphism `ℤ[ω] → End(E_b)`
     and exact Eisenstein norm composition `ψ(m - n, -n) (ψ(m, n) P) = (m² - m n + n²) • P`.
3. **Finite-field existence & fixed-point / orbit-size congruences over `ZMod p`**:
   - `exists_sq_eq_neg_one_zmod`: `p % 4 = 1 → ∃ i : ZMod p, i² = -1`.
   - `exists_primitive_cube_root_zmod`: `p % 3 = 1 → ∃ ω : ZMod p, ω² + ω + 1 = 0`.
   - `endoI_fix_iff`, `endoW_fix_iff`: exact fixed-point sets.
   - `cm1728_card_even`, `cm1728_card_mod_four_nonsquare`, `cm1728_card_mod_four_square`,
     and `cm0_card_mod_three`: exact mod-4 and mod-3 point-count congruences.
-/

open WeierstrassCurve
open WeierstrassCurve.Affine (Point)

namespace CMAutomorphismRings

section Curves

variable {F : Type*} [Field F]

/-- Short Weierstrass curve `y² = x³ + a x + b`. -/
def shortCurve (a b : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- `j = 1728` curve `E_a : y² = x³ + a x`. -/
abbrev cm1728Curve (a : F) : WeierstrassCurve.Affine F := shortCurve a 0

/-- `j = 0` curve `E_b : y² = x³ + b`. -/
abbrev cm0Curve (b : F) : WeierstrassCurve.Affine F := shortCurve 0 b

/-- Total x-coordinate extractor on `W.Point`. -/
def ptX {W : WeierstrassCurve.Affine F} : W.Point → F
  | Point.zero => 0
  | Point.some x _ _ => x

/-- Total y-coordinate extractor on `W.Point`. -/
def ptY {W : WeierstrassCurve.Affine F} : W.Point → F
  | Point.zero => 0
  | Point.some _ y _ => y

lemma point_some_ext {W : WeierstrassCurve.Affine F} {x1 y1 x2 y2 : F}
    {h1 : W.Nonsingular x1 y1} {h2 : W.Nonsingular x2 y2}
    (hx : x1 = x2) (hy : y1 = y2) :
    (Point.some x1 y1 h1 : W.Point) = Point.some x2 y2 h2 :=
  (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩

lemma shortCurve_equation (a b x y : F) :
    (shortCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp only [shortCurve]
  constructor <;> intro h <;> linear_combination h

lemma shortCurve_negY (a b x y : F) : (shortCurve a b).negY x y = -y := by
  simp [Affine.negY, shortCurve]

lemma shortCurve_discriminant (a b : F) :
    (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma cm1728_discriminant_ne_zero {a : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) :
    (cm1728Curve a).Δ ≠ 0 := by
  rw [shortCurve_discriminant]
  have h64 : (-64 : F) ≠ 0 := by
    have h : (-64 : F) = -(2 ^ 6) := by norm_num
    rw [h]
    exact neg_ne_zero.mpr (pow_ne_zero 6 h2)
  have hrel : -16 * (4 * a ^ 3 + 27 * (0 : F) ^ 2) = (-64) * a ^ 3 := by ring
  rw [hrel]
  exact mul_ne_zero h64 (pow_ne_zero 3 ha)

lemma cm0_discriminant_ne_zero {b : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0) :
    (cm0Curve b).Δ ≠ 0 := by
  rw [shortCurve_discriminant]
  have h432 : (-432 : F) ≠ 0 := by
    have h : (-432 : F) = -(2 ^ 4 * 3 ^ 3) := by norm_num
    rw [h]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3))
  have hrel : -16 * (4 * (0 : F) ^ 3 + 27 * b ^ 2) = (-432) * b ^ 2 := by ring
  rw [hrel]
  exact mul_ne_zero h432 (pow_ne_zero 2 hb)

end Curves

section GaussianCM

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
lemma cm1728_nonsingular_endoI {a i x y : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hi : i ^ 2 = -1) (h : (cm1728Curve a).Nonsingular x y) :
    (cm1728Curve a).Nonsingular (-x) (i * y) := by
  have hΔ := cm1728_discriminant_ne_zero h2 ha
  rw [← (cm1728Curve a).equation_iff_nonsingular_of_Δ_ne_zero hΔ] at h ⊢
  rw [shortCurve_equation] at h ⊢
  calc
    (i * y) ^ 2 = i ^ 2 * y ^ 2 := by ring
    _ = (-1) * (x ^ 3 + a * x + 0) := by rw [hi, h]
    _ = (-x) ^ 3 + a * (-x) + 0 := by ring

omit [DecidableEq F] in
lemma i_ne_zero {i : F} (hi : i ^ 2 = -1) : i ≠ 0 := by
  intro h0
  rw [h0] at hi
  have h1 : (1 : F) = 0 := by linear_combination hi
  exact one_ne_zero h1

lemma cm1728_slope_endoI {a i x1 x2 y1 y2 : F} (hi : i ^ 2 = -1) :
    (cm1728Curve a).slope (-x1) (-x2) (i * y1) (i * y2) =
      (-i) * (cm1728Curve a).slope x1 x2 y1 y2 := by
  have hi0 : i ≠ 0 := i_ne_zero hi
  by_cases hx : x1 = x2
  · subst hx
    by_cases hy : y1 = (cm1728Curve a).negY x1 y2
    · have hy' : i * y1 = (cm1728Curve a).negY (-x1) (i * y2) := by
        rw [shortCurve_negY] at hy ⊢
        rw [hy]; ring
      rw [Affine.slope_of_Y_eq rfl hy', Affine.slope_of_Y_eq rfl hy, mul_zero]
    · have hy' : i * y1 ≠ (cm1728Curve a).negY (-x1) (i * y2) := by
        rw [shortCurve_negY] at hy ⊢
        intro heq
        apply hy
        apply mul_left_cancel₀ hi0
        linear_combination heq
      rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy,
          shortCurve_negY, shortCurve_negY]
      simp only [cm1728Curve, shortCurve]
      have hnum1 : 3 * (-x1) ^ 2 + 2 * 0 * (-x1) + a - 0 * (i * y1) = 3 * x1 ^ 2 + a := by ring
      have hnum2 : 3 * x1 ^ 2 + 2 * 0 * x1 + a - 0 * y1 = 3 * x1 ^ 2 + a := by ring
      have hd1 : i * y1 - -(i * y1) = i * (y1 - -y1) := by ring
      have hiinv : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by linear_combination -hi)
      rw [hnum1, hnum2, hd1, div_mul_eq_div_div_swap, div_eq_mul_inv, hiinv]
      ring
  · have hx' : -x1 ≠ -x2 := fun h => hx (neg_inj.mp h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hsub : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : -x1 - -x2 = -(x1 - x2) := by ring
    rw [hsub']
    field_simp [hsub]

omit [DecidableEq F] in
lemma cm1728_addX_endoI {a i x1 x2 L : F} (hi : i ^ 2 = -1) :
    (cm1728Curve a).addX (-x1) (-x2) ((-i) * L) = -(cm1728Curve a).addX x1 x2 L := by
  simp only [Affine.addX, cm1728Curve, shortCurve]
  linear_combination L ^ 2 * hi

omit [DecidableEq F] in
lemma cm1728_addY_endoI {a i x1 x2 y1 L : F} (hi : i ^ 2 = -1) :
    (cm1728Curve a).addY (-x1) (-x2) (i * y1) ((-i) * L) =
      i * (cm1728Curve a).addY x1 x2 y1 L := by
  simp only [Affine.addY, Affine.negAddY, shortCurve_negY]
  rw [cm1728_addX_endoI hi]
  ring

/-- Explicit CM action `(x, y) ↦ (-x, i y)` on `(cm1728Curve a).Point`. -/
def endoIFun {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1) :
    (cm1728Curve a).Point → (cm1728Curve a).Point
  | Point.zero => Point.zero
  | Point.some x y h => Point.some (-x) (i * y) (cm1728_nonsingular_endoI h2 ha hi h)

/-- Part (1a): Explicit Gaussian CM automorphism `endoI : E_a.Point ≃+ E_a.Point`
sending `(x, y) ↦ (-x, i y)` directly on Mathlib `WeierstrassCurve.Affine.Point`. -/
def endoI {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1) :
    (cm1728Curve a).Point ≃+ (cm1728Curve a).Point where
  toFun := endoIFun h2 ha hi
  invFun := endoIFun h2 ha (show (-i) ^ 2 = -1 by linear_combination hi)
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [endoIFun]
      apply point_some_ext (neg_neg x)
      calc (-i) * (i * y) = -(i ^ 2) * y := by ring
        _ = -(-1) * y := by rw [hi]
        _ = y := by ring
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [endoIFun]
      apply point_some_ext (neg_neg x)
      calc i * ((-i) * y) = -(i ^ 2) * y := by ring
        _ = -(-1) * y := by rw [hi]
        _ = y := by ring
  map_add' P Q := by
    cases P with
    | zero =>
      change endoIFun h2 ha hi (0 + Q) = 0 + endoIFun h2 ha hi Q
      rw [zero_add, zero_add]
    | some x1 y1 hP =>
      cases Q with
      | zero =>
        change endoIFun h2 ha hi (Point.some x1 y1 hP + 0) =
          endoIFun h2 ha hi (Point.some x1 y1 hP) + 0
        rw [add_zero, add_zero]
      | some x2 y2 hQ =>
        have hi0 : i ≠ 0 := i_ne_zero hi
        by_cases hx : x1 = x2
        · by_cases hy : y1 = (cm1728Curve a).negY x2 y2
          · have hx' : -x1 = -x2 := congrArg Neg.neg hx
            have hy' : i * y1 = (cm1728Curve a).negY (-x2) (i * y2) := by
              rw [shortCurve_negY] at hy ⊢; rw [hy]; ring
            rw [Point.add_of_Y_eq hx hy, Point.zero_def]
            simp only [endoIFun]
            rw [Point.add_of_Y_eq hx' hy', Point.zero_def]
          · have hy' : i * y1 ≠ (cm1728Curve a).negY (-x2) (i * y2) := by
              rw [shortCurve_negY] at hy ⊢
              intro heq; apply hy; apply mul_left_cancel₀ hi0; linear_combination heq
            rw [Point.add_of_Y_ne hy]
            simp only [endoIFun]
            rw [Point.add_of_Y_ne hy']
            apply point_some_ext
            · rw [cm1728_slope_endoI hi, cm1728_addX_endoI hi]
            · rw [cm1728_slope_endoI hi, cm1728_addY_endoI hi]
        · have hx' : -x1 ≠ -x2 := fun h => hx (neg_inj.mp h)
          rw [Point.add_of_X_ne hx]
          simp only [endoIFun]
          rw [Point.add_of_X_ne hx']
          apply point_some_ext
          · rw [cm1728_slope_endoI hi, cm1728_addX_endoI hi]
          · rw [cm1728_slope_endoI hi, cm1728_addY_endoI hi]

/-- `[i]² = -[1]`: `endoI (endoI P) = -P`. -/
theorem endoI_endoI {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1)
    (P : (cm1728Curve a).Point) :
    endoI h2 ha hi (endoI h2 ha hi P) = -P := by
  cases P with
  | zero =>
    change endoI h2 ha hi (endoI h2 ha hi 0) = -(0 : (cm1728Curve a).Point)
    simp
  | some x y h =>
    rw [Point.neg_some]
    change Point.some (- -x) (i * (i * y)) _ = Point.some x ((cm1728Curve a).negY x y) _
    apply point_some_ext (neg_neg x)
    rw [shortCurve_negY]
    calc i * (i * y) = i ^ 2 * y := by ring
      _ = (-1) * y := by rw [hi]
      _ = -y := by ring

/-- Characteristic equation `[i]² + [1] = 0`: `endoI (endoI P) + P = 0`. -/
theorem endoI_char_eq {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1)
    (P : (cm1728Curve a).Point) :
    endoI h2 ha hi (endoI h2 ha hi P) + P = 0 := by
  rw [endoI_endoI h2 ha hi P, neg_add_cancel]

/-- Exact 4-periodicity of `endoI`: `endoI^[4] P = P`. -/
theorem endoI_iter_four {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1)
    (P : (cm1728Curve a).Point) :
    (endoI h2 ha hi)^[4] P = P := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [endoI_endoI h2 ha hi P, map_neg, map_neg, endoI_endoI h2 ha hi P, neg_neg]

/-- Induced `ℤ[i]` endomorphism `φ(m, n)(P) = m • P + n • endoI P`. -/
def gaussEndo {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1) (m n : ℤ) :
    (cm1728Curve a).Point →+ (cm1728Curve a).Point where
  toFun P := m • P + n • endoI h2 ha hi P
  map_zero' := by simp
  map_add' P Q := by
    rw [map_add, zsmul_add, zsmul_add]
    abel

/-- Additive compatibility of `ℤ[i] → End(E_a)`. -/
theorem gaussEndo_add {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1)
    (m1 n1 m2 n2 : ℤ) (P : (cm1728Curve a).Point) :
    gaussEndo h2 ha hi (m1 + m2) (n1 + n2) P =
      gaussEndo h2 ha hi m1 n1 P + gaussEndo h2 ha hi m2 n2 P := by
  simp only [gaussEndo, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_zsmul]
  abel

/-- Multiplicative compatibility of `ℤ[i] → End(E_a)`:
`φ(m₁, n₁) ∘ φ(m₂, n₂) = φ(m₁ m₂ - n₁ n₂, m₁ n₂ + n₁ m₂)`. -/
theorem gaussEndo_mul {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1)
    (m1 n1 m2 n2 : ℤ) (P : (cm1728Curve a).Point) :
    gaussEndo h2 ha hi m1 n1 (gaussEndo h2 ha hi m2 n2 P) =
      gaussEndo h2 ha hi (m1 * m2 - n1 * n2) (m1 * n2 + n1 * m2) P := by
  simp only [gaussEndo, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_add, map_zsmul, map_zsmul, endoI_endoI h2 ha hi P,
      zsmul_add, zsmul_add, smul_neg, smul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      sub_zsmul, add_zsmul]
  abel

/-- Part (1b): Exact Gaussian norm composition:
`φ(m, -n) (φ(m, n) P) = (m² + n²) • P`. -/
theorem gaussEndo_norm {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1)
    (m n : ℤ) (P : (cm1728Curve a).Point) :
    gaussEndo h2 ha hi m (-n) (gaussEndo h2 ha hi m n P) = (m ^ 2 + n ^ 2) • P := by
  rw [gaussEndo_mul h2 ha hi m (-n) m n P]
  have hre : m * m - (-n) * n = m ^ 2 + n ^ 2 := by ring
  have him : m * n + (-n) * m = 0 := by ring
  rw [hre, him]
  simp [gaussEndo]

/-- Exact fixed-point characterization of `endoI`:
`endoI P = P ↔ P = 0 ∨ (ptX P = 0 ∧ ptY P = 0)`. -/
theorem endoI_fix_iff {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1)
    (P : (cm1728Curve a).Point) :
    endoI h2 ha hi P = P ↔ P = 0 ∨ (ptX P = 0 ∧ ptY P = 0) := by
  cases P with
  | zero =>
    exact iff_of_true (map_zero (endoI h2 ha hi)) (Or.inl rfl)
  | some x y h =>
    have hne0 : (Point.some x y h : (cm1728Curve a).Point) ≠ 0 := by intro hc; cases hc
    simp only [hne0, false_or, ptX, ptY]
    change (Point.some (-x) (i * y) _ : (cm1728Curve a).Point) = Point.some x y h ↔ x = 0 ∧ y = 0
    rw [Point.some.injEq]
    constructor
    · rintro ⟨hx, hy⟩
      have hx0 : x = 0 := by
        have h2x : 2 * x = 0 := by linear_combination -hx
        exact (mul_eq_zero.mp h2x).resolve_left h2
      have hi1 : i - 1 ≠ 0 := by
        intro hc
        have hi1' : i = 1 := sub_eq_zero.mp hc
        rw [hi1'] at hi
        exact h2 (by linear_combination hi)
      have hy0 : y = 0 := by
        have hiy : (i - 1) * y = 0 := by linear_combination hy
        exact (mul_eq_zero.mp hiy).resolve_left hi1
      exact ⟨hx0, hy0⟩
    · rintro ⟨rfl, rfl⟩
      simp

end GaussianCM

section EisensteinCM

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
lemma w_cube {w : F} (hw : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * hw

omit [DecidableEq F] in
lemma w_ne_zero {w : F} (hw : w ^ 2 + w + 1 = 0) : w ≠ 0 := by
  intro h0
  rw [h0] at hw
  exact one_ne_zero (by linear_combination hw)

omit [DecidableEq F] in
lemma w_ne_one {w : F} (h3 : (3 : F) ≠ 0) (hw : w ^ 2 + w + 1 = 0) : w ≠ 1 := by
  intro h1
  rw [h1] at hw
  exact h3 (by linear_combination hw)

omit [DecidableEq F] in
lemma w_sq_poly {w : F} (hw : w ^ 2 + w + 1 = 0) : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by
  linear_combination (w ^ 2 - w + 1) * hw

omit [DecidableEq F] in
lemma cm0_nonsingular_endoW {b w x y : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hb : b ≠ 0) (hw : w ^ 2 + w + 1 = 0) (h : (cm0Curve b).Nonsingular x y) :
    (cm0Curve b).Nonsingular (w * x) y := by
  have hΔ := cm0_discriminant_ne_zero h2 h3 hb
  rw [← (cm0Curve b).equation_iff_nonsingular_of_Δ_ne_zero hΔ] at h ⊢
  rw [shortCurve_equation] at h ⊢
  calc
    y ^ 2 = x ^ 3 + 0 * x + b := h
    _ = 1 * x ^ 3 + 0 * (w * x) + b := by ring
    _ = w ^ 3 * x ^ 3 + 0 * (w * x) + b := by rw [w_cube hw]
    _ = (w * x) ^ 3 + 0 * (w * x) + b := by ring

lemma cm0_slope_endoW {b w x1 x2 y1 y2 : F} (hw : w ^ 2 + w + 1 = 0) :
    (cm0Curve b).slope (w * x1) (w * x2) y1 y2 =
      w ^ 2 * (cm0Curve b).slope x1 x2 y1 y2 := by
  have hw0 : w ≠ 0 := w_ne_zero hw
  have hw3 : w ^ 3 = 1 := w_cube hw
  by_cases hx : x1 = x2
  · subst hx
    by_cases hy : y1 = (cm0Curve b).negY x1 y2
    · have hy' : y1 = (cm0Curve b).negY (w * x1) y2 := by
        rw [shortCurve_negY] at hy ⊢; exact hy
      rw [Affine.slope_of_Y_eq rfl hy', Affine.slope_of_Y_eq rfl hy, mul_zero]
    · have hy' : y1 ≠ (cm0Curve b).negY (w * x1) y2 := by
        rw [shortCurve_negY] at hy ⊢; exact hy
      rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy,
          shortCurve_negY, shortCurve_negY]
      simp only [cm0Curve, shortCurve]
      ring
  · have hx' : w * x1 ≠ w * x2 := fun h => hx (mul_left_cancel₀ hw0 h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hsub : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : w * x1 - w * x2 = w * (x1 - x2) := by ring
    rw [hsub']
    field_simp [hw0, hsub]
    linear_combination -(y1 - y2) * hw3

omit [DecidableEq F] in
lemma cm0_addX_endoW {b w x1 x2 L : F} (hw : w ^ 2 + w + 1 = 0) :
    (cm0Curve b).addX (w * x1) (w * x2) (w ^ 2 * L) = w * (cm0Curve b).addX x1 x2 L := by
  have hw3 : w ^ 3 = 1 := w_cube hw
  simp only [Affine.addX, cm0Curve, shortCurve]
  linear_combination (w * L ^ 2) * hw3

omit [DecidableEq F] in
lemma cm0_addY_endoW {b w x1 x2 y1 L : F} (hw : w ^ 2 + w + 1 = 0) :
    (cm0Curve b).addY (w * x1) (w * x2) y1 (w ^ 2 * L) = (cm0Curve b).addY x1 x2 y1 L := by
  have hw3 : w ^ 3 = 1 := w_cube hw
  simp only [Affine.addY, Affine.negAddY, shortCurve_negY]
  rw [cm0_addX_endoW hw]
  linear_combination -(L * ((cm0Curve b).addX x1 x2 L - x1)) * hw3

/-- Explicit CM action `(x, y) ↦ (ω x, y)` on `(cm0Curve b).Point`. -/
def endoWFun {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) :
    (cm0Curve b).Point → (cm0Curve b).Point
  | Point.zero => Point.zero
  | Point.some x y h => Point.some (w * x) y (cm0_nonsingular_endoW h2 h3 hb hw h)

/-- Part (2a): Explicit Eisenstein CM automorphism `endoW : E_b.Point ≃+ E_b.Point`
sending `(x, y) ↦ (ω x, y)` directly on Mathlib `WeierstrassCurve.Affine.Point`. -/
def endoW {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) :
    (cm0Curve b).Point ≃+ (cm0Curve b).Point where
  toFun := endoWFun h2 h3 hb hw
  invFun := endoWFun h2 h3 hb (w_sq_poly hw)
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [endoWFun]
      apply point_some_ext _ rfl
      calc w ^ 2 * (w * x) = w ^ 3 * x := by ring
        _ = 1 * x := by rw [w_cube hw]
        _ = x := one_mul x
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [endoWFun]
      apply point_some_ext _ rfl
      calc w * (w ^ 2 * x) = w ^ 3 * x := by ring
        _ = 1 * x := by rw [w_cube hw]
        _ = x := one_mul x
  map_add' P Q := by
    cases P with
    | zero =>
      change endoWFun h2 h3 hb hw (0 + Q) = 0 + endoWFun h2 h3 hb hw Q
      rw [zero_add, zero_add]
    | some x1 y1 hP =>
      cases Q with
      | zero =>
        change endoWFun h2 h3 hb hw (Point.some x1 y1 hP + 0) =
          endoWFun h2 h3 hb hw (Point.some x1 y1 hP) + 0
        rw [add_zero, add_zero]
      | some x2 y2 hQ =>
        have hw0 : w ≠ 0 := w_ne_zero hw
        by_cases hx : x1 = x2
        · by_cases hy : y1 = (cm0Curve b).negY x2 y2
          · have hx' : w * x1 = w * x2 := congrArg (w * ·) hx
            have hy' : y1 = (cm0Curve b).negY (w * x2) y2 := by
              rw [shortCurve_negY] at hy ⊢; exact hy
            rw [Point.add_of_Y_eq hx hy, Point.zero_def]
            simp only [endoWFun]
            rw [Point.add_of_Y_eq hx' hy', Point.zero_def]
          · have hy' : y1 ≠ (cm0Curve b).negY (w * x2) y2 := by
              rw [shortCurve_negY] at hy ⊢; exact hy
            rw [Point.add_of_Y_ne hy]
            simp only [endoWFun]
            rw [Point.add_of_Y_ne hy']
            apply point_some_ext
            · rw [cm0_slope_endoW hw, cm0_addX_endoW hw]
            · rw [cm0_slope_endoW hw, cm0_addY_endoW hw]
        · have hx' : w * x1 ≠ w * x2 := fun h => hx (mul_left_cancel₀ hw0 h)
          rw [Point.add_of_X_ne hx]
          simp only [endoWFun]
          rw [Point.add_of_X_ne hx']
          apply point_some_ext
          · rw [cm0_slope_endoW hw, cm0_addX_endoW hw]
          · rw [cm0_slope_endoW hw, cm0_addY_endoW hw]

/-- Characteristic equation `[ω]² + [ω] + [1] = 0`:
`endoW (endoW P) + endoW P + P = 0` for every `P : (cm0Curve b).Point`. -/
theorem endoW_char_eq {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (P : (cm0Curve b).Point) :
    endoW h2 h3 hb hw (endoW h2 h3 hb hw P) + endoW h2 h3 hb hw P + P = 0 := by
  cases P with
  | zero =>
    change endoW h2 h3 hb hw (endoW h2 h3 hb hw 0) + endoW h2 h3 hb hw 0 + 0 = 0
    simp
  | some x y h =>
    have hsum_neg : endoW h2 h3 hb hw (endoW h2 h3 hb hw (Point.some x y h)) +
        endoW h2 h3 hb hw (Point.some x y h) = -(Point.some x y h) := by
      change (Point.some (w * (w * x)) y _ : (cm0Curve b).Point) + Point.some (w * x) y _ =
        -(Point.some x y h)
      by_cases hx0 : x = 0
      · subst hx0
        have hy0 : y ≠ 0 := by
          have heq := (shortCurve_equation 0 b 0 y).mp h.1
          intro h0; rw [h0] at heq; exact hb (by linear_combination -heq)
        have hyn : y ≠ (cm0Curve b).negY (w * 0) y := by
          rw [shortCurve_negY]
          intro hc; exact hy0 ((mul_eq_zero.mp (by linear_combination hc : 2 * y = 0)).resolve_left h2)
        have hx1 : w * (w * 0) = 0 := by ring
        have hx2 : w * 0 = 0 := by ring
        rw [Point.add_of_Y_ne hyn, Point.neg_some]
        have hsl : (cm0Curve b).slope (w * (w * 0)) (w * 0) y y = 0 := by
          have heqx : w * (w * 0) = w * 0 := by ring
          rw [Affine.slope_of_Y_ne heqx hyn]
          simp [cm0Curve, shortCurve]
        apply point_some_ext
        · rw [Affine.addX, hsl]; simp [cm0Curve, shortCurve]
        · rw [Affine.addY, Affine.negAddY, hsl, shortCurve_negY, shortCurve_negY]; ring
      · have hne : w * (w * x) ≠ w * x := by
          intro heq
          have hfac : w * (w - 1) * x = 0 := by linear_combination heq
          rcases mul_eq_zero.mp hfac with hw1 | hx0'
          · rcases mul_eq_zero.mp hw1 with hw0 | h1
            · exact w_ne_zero hw hw0
            · exact w_ne_one h3 hw (sub_eq_zero.mp h1)
          · exact hx0 hx0'
        rw [Point.add_of_X_ne hne, Point.neg_some]
        have hsl : (cm0Curve b).slope (w * (w * x)) (w * x) y y = 0 := by
          rw [Affine.slope_of_X_ne hne]; simp
        apply point_some_ext
        · rw [Affine.addX, hsl]; simp only [cm0Curve, shortCurve]; linear_combination -x * hw
        · rw [Affine.addY, Affine.negAddY, hsl, shortCurve_negY, shortCurve_negY]; ring
    rw [hsum_neg, neg_add_cancel]

/-- Exact 3-periodicity of `endoW`: `endoW^[3] P = P`. -/
theorem endoW_iter_three {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (P : (cm0Curve b).Point) :
    (endoW h2 h3 hb hw)^[3] P = P := by
  cases P with
  | zero =>
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    change endoW h2 h3 hb hw (endoW h2 h3 hb hw (endoW h2 h3 hb hw 0)) = 0
    simp
  | some x y h =>
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    change (Point.some (w * (w * (w * x))) y _ : (cm0Curve b).Point) = Point.some x y h
    apply point_some_ext _ rfl
    calc w * (w * (w * x)) = w ^ 3 * x := by ring
      _ = 1 * x := by rw [w_cube hw]
      _ = x := one_mul x

/-- Order-6 CM automorphism `[-ω] : P ↦ -(endoW P)`. -/
def negEndoW {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) :
    (cm0Curve b).Point ≃+ (cm0Curve b).Point :=
  (endoW h2 h3 hb hw).trans (AddEquiv.neg (cm0Curve b).Point)

/-- Exact 6-periodicity of `[-ω]`: `negEndoW^[6] P = P`. -/
theorem negEndoW_iter_six {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (P : (cm0Curve b).Point) :
    (negEndoW h2 h3 hb hw)^[6] P = P := by
  have h3p : ∀ Q : (cm0Curve b).Point, (negEndoW h2 h3 hb hw)^[3] Q = -Q := by
    intro Q
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      negEndoW, AddEquiv.trans_apply, AddEquiv.neg_apply, map_neg, neg_neg]
    have hiter := endoW_iter_three h2 h3 hb hw Q
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hiter
    rw [hiter]
  have h6 : (negEndoW h2 h3 hb hw)^[6] P =
      (negEndoW h2 h3 hb hw)^[3] ((negEndoW h2 h3 hb hw)^[3] P) := by
    rw [← Function.iterate_add_apply]
  rw [h6, h3p, h3p, neg_neg]

/-- Induced `ℤ[ω]` endomorphism `ψ(m, n)(P) = m • P + n • endoW P`. -/
def eisenEndo {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (m n : ℤ) :
    (cm0Curve b).Point →+ (cm0Curve b).Point where
  toFun P := m • P + n • endoW h2 h3 hb hw P
  map_zero' := by simp
  map_add' P Q := by
    rw [map_add, zsmul_add, zsmul_add]
    abel

/-- Additive compatibility of `ℤ[ω] → End(E_b)`. -/
theorem eisenEndo_add {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (m1 n1 m2 n2 : ℤ) (P : (cm0Curve b).Point) :
    eisenEndo h2 h3 hb hw (m1 + m2) (n1 + n2) P =
      eisenEndo h2 h3 hb hw m1 n1 P + eisenEndo h2 h3 hb hw m2 n2 P := by
  simp only [eisenEndo, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_zsmul]
  abel

/-- Multiplicative compatibility of `ℤ[ω] → End(E_b)`:
`ψ(m₁, n₁) ∘ ψ(m₂, n₂) = ψ(m₁ m₂ - n₁ n₂, m₁ n₂ + n₁ m₂ - n₁ n₂)`. -/
theorem eisenEndo_mul {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (m1 n1 m2 n2 : ℤ) (P : (cm0Curve b).Point) :
    eisenEndo h2 h3 hb hw m1 n1 (eisenEndo h2 h3 hb hw m2 n2 P) =
      eisenEndo h2 h3 hb hw (m1 * m2 - n1 * n2) (m1 * n2 + n1 * m2 - n1 * n2) P := by
  have hw2 : endoW h2 h3 hb hw (endoW h2 h3 hb hw P) = -endoW h2 h3 hb hw P - P := by
    have hch := endoW_char_eq h2 h3 hb hw P
    have h1 : endoW h2 h3 hb hw (endoW h2 h3 hb hw P) = -(endoW h2 h3 hb hw P + P) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hch)
    rw [h1]
    abel
  simp only [eisenEndo, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_add, map_zsmul, map_zsmul, hw2,
      zsmul_add, zsmul_add, zsmul_sub, zsmul_sub, smul_neg, smul_neg,
      ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      sub_zsmul, sub_zsmul, add_zsmul]
  abel

/-- Part (2b): Exact Eisenstein norm composition:
`ψ(m - n, -n) (ψ(m, n) P) = (m² - m n + n²) • P`. -/
theorem eisenEndo_norm {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (m n : ℤ) (P : (cm0Curve b).Point) :
    eisenEndo h2 h3 hb hw (m - n) (-n) (eisenEndo h2 h3 hb hw m n P) =
      (m ^ 2 - m * n + n ^ 2) • P := by
  rw [eisenEndo_mul h2 h3 hb hw (m - n) (-n) m n P]
  have hre : (m - n) * m - (-n) * n = m ^ 2 - m * n + n ^ 2 := by ring
  have him : (m - n) * n + (-n) * m - (-n) * n = 0 := by ring
  rw [hre, him]
  simp [eisenEndo]

/-- Exact fixed-point characterization of `endoW`:
`endoW P = P ↔ P = 0 ∨ ptX P = 0`. -/
theorem endoW_fix_iff {b w : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (P : (cm0Curve b).Point) :
    endoW h2 h3 hb hw P = P ↔ P = 0 ∨ ptX P = 0 := by
  cases P with
  | zero =>
    exact iff_of_true (map_zero (endoW h2 h3 hb hw)) (Or.inl rfl)
  | some x y h =>
    have hne0 : (Point.some x y h : (cm0Curve b).Point) ≠ 0 := by intro hc; cases hc
    simp only [hne0, false_or, ptX]
    change (Point.some (w * x) y _ : (cm0Curve b).Point) = Point.some x y h ↔ x = 0
    rw [Point.some.injEq]
    constructor
    · rintro ⟨hx, _⟩
      have hfac : (w - 1) * x = 0 := by linear_combination hx
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (w_ne_one h3 hw))
    · rintro rfl
      exact ⟨mul_zero w, rfl⟩

end EisensteinCM

section FiniteFieldCongruences

/-- Generic orbit-counting lemma for a fixed-point-free order-3 bijection: `3 ∣ Fintype.card α`. -/
lemma three_dvd_card_of_free_order3 {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (h3 : ∀ x, f (f (f x)) = x) (hfree : ∀ x, f x ≠ x) :
    3 ∣ Fintype.card α := by
  let orb : α → Finset α := fun x => {x, f x, f (f x)}
  have hmem : ∀ x, x ∈ orb x := fun x => by simp [orb]
  have hf_orb : ∀ x, orb (f x) = orb x := by
    intro x
    ext z
    simp only [orb, Finset.mem_insert, Finset.mem_singleton, h3 x]
    tauto
  have hdisj : ∀ x y, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
    intro x y
    by_cases h : Disjoint (orb x) (orb y)
    · exact Or.inr h
    · left
      rw [Finset.not_disjoint_iff] at h
      obtain ⟨z, hzx, hzy⟩ := h
      have hxz : orb z = orb x := by
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hzx
        rcases hzx with rfl | rfl | rfl
        · rfl
        · exact hf_orb x
        · rw [hf_orb, hf_orb]
      have hyz : orb z = orb y := by
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hzy
        rcases hzy with rfl | rfl | rfl
        · rfl
        · exact hf_orb y
        · rw [hf_orb, hf_orb]
      exact hxz.symm.trans hyz
  have hcard3 : ∀ x, (orb x).card = 3 := by
    intro x
    have h1 : x ≠ f x := (hfree x).symm
    have h2 : x ≠ f (f x) := by
      intro hc
      exact hfree (f (f x)) (by rw [h3 x]; exact hc)
    have h3' : f x ≠ f (f x) := (hfree (f x)).symm
    simp only [orb, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, h1, h2, h3', or_self, not_false_eq_true]
  let S := Finset.univ.image orb
  have huniv : Finset.univ = S.biUnion id := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, S, Finset.mem_image, true_iff]
    exact ⟨orb x, ⟨x, trivial, rfl⟩, hmem x⟩
  have hpair : (S : Set (Finset α)).PairwiseDisjoint id := by
    intro s hs t ht hst
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht) with ⟨y, _, rfl⟩
    exact (hdisj x y).resolve_left hst
  have hcard : Fintype.card α = S.card * 3 := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion hpair]
    have hsum : ∑ s ∈ S, (id s).card = ∑ _s ∈ S, 3 := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
      exact hcard3 x
    rw [hsum, Finset.sum_const, smul_eq_mul]
  exact ⟨S.card, by omega⟩

/-- Generic orbit-counting lemma for a free order-4 bijection (`f²` fixed-point-free):
`4 ∣ Fintype.card α`. -/
lemma four_dvd_card_of_free_order4 {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (h4 : ∀ x, f (f (f (f x))) = x) (hfree2 : ∀ x, f (f x) ≠ x) :
    4 ∣ Fintype.card α := by
  let orb : α → Finset α := fun x => {x, f x, f (f x), f (f (f x))}
  have hmem : ∀ x, x ∈ orb x := fun x => by simp [orb]
  have hf_orb : ∀ x, orb (f x) = orb x := by
    intro x
    ext z
    simp only [orb, Finset.mem_insert, Finset.mem_singleton, h4 x]
    tauto
  have hdisj : ∀ x y, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
    intro x y
    by_cases h : Disjoint (orb x) (orb y)
    · exact Or.inr h
    · left
      rw [Finset.not_disjoint_iff] at h
      obtain ⟨z, hzx, hzy⟩ := h
      have hxz : orb z = orb x := by
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hzx
        rcases hzx with rfl | rfl | rfl | rfl
        · rfl
        · exact hf_orb x
        · rw [hf_orb, hf_orb]
        · rw [hf_orb, hf_orb, hf_orb]
      have hyz : orb z = orb y := by
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hzy
        rcases hzy with rfl | rfl | rfl | rfl
        · rfl
        · exact hf_orb y
        · rw [hf_orb, hf_orb]
        · rw [hf_orb, hf_orb, hf_orb]
      exact hxz.symm.trans hyz
  have hfree1 : ∀ x, f x ≠ x := by
    intro x hc
    exact hfree2 x (by rw [hc, hc])
  have hcard4 : ∀ x, (orb x).card = 4 := by
    intro x
    have h01 : x ≠ f x := (hfree1 x).symm
    have h02 : x ≠ f (f x) := (hfree2 x).symm
    have h03 : x ≠ f (f (f x)) := fun hc => hfree1 (f (f (f x))) (by rw [h4 x]; exact hc)
    have h12 : f x ≠ f (f x) := (hfree1 (f x)).symm
    have h13 : f x ≠ f (f (f x)) := (hfree2 (f x)).symm
    have h23 : f (f x) ≠ f (f (f x)) := (hfree1 (f (f x))).symm
    simp only [orb, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true]
  let S := Finset.univ.image orb
  have huniv : Finset.univ = S.biUnion id := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, S, Finset.mem_image, true_iff]
    exact ⟨orb x, ⟨x, trivial, rfl⟩, hmem x⟩
  have hpair : (S : Set (Finset α)).PairwiseDisjoint id := by
    intro s hs t ht hst
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht) with ⟨y, _, rfl⟩
    exact (hdisj x y).resolve_left hst
  have hcard : Fintype.card α = S.card * 4 := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion hpair]
    have hsum : ∑ s ∈ S, (id s).card = ∑ _s ∈ S, 4 := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
      exact hcard4 x
    rw [hsum, Finset.sum_const, smul_eq_mul]
  exact ⟨S.card, by omega⟩

/-- `Fintype` instance on `W.Point` over `ZMod p`. -/
noncomputable instance pointFintype (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve.Affine (ZMod p)) : Fintype W.Point := by
  classical
  exact Fintype.ofEquiv (Option {xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2})
    W.nonsingularPointEquiv.symm

lemma zmod_two_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.out.two_le
  exact hp2 (le_antisymm hle hge)

lemma zmod_three_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.out.two_le
  interval_cases p
  · norm_num at hdvd
  · exact hp3 rfl

/-- Part (3a): For every prime `p ≡ 1 (mod 4)`, there exists `i : ZMod p` with `i² = -1`. -/
theorem exists_sq_eq_neg_one_zmod {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ i : ZMod p, i ^ 2 = -1 := by
  have hne3 : p % 4 ≠ 3 := by omega
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hne3
  exact ⟨i, by linear_combination -hi⟩

/-- Part (3b): For every prime `p ≡ 1 (mod 3)`, there exists `ω : ZMod p` with `ω² + ω + 1 = 0`. -/
theorem exists_primitive_cube_root_zmod {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ w : ZMod p, w ^ 2 + w + 1 = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card p]
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  let m : ℕ := (p - 1) / 3
  have hm_mul : 3 * m = p - 1 := by omega
  have hm_pos : 0 < m := by omega
  have hm_lt : m < p - 1 := by omega
  let wu : (ZMod p)ˣ := g ^ m
  let w : ZMod p := (wu : ZMod p)
  have hw3 : w ^ 3 = 1 := by
    have hu3 : wu ^ 3 = 1 := by
      change (g ^ m) ^ 3 = 1
      rw [← pow_mul, mul_comm m 3, hm_mul, ← hord, pow_orderOf_eq_one]
    have hval := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hu3
    simpa [w] using hval
  have hw_ne1 : w ≠ 1 := by
    intro h1
    have hu1 : wu = 1 := Units.ext h1
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hdvd
    have hle : p - 1 ≤ m := Nat.le_of_dvd hm_pos hdvd
    omega
  have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [hw3]
      _ = 0 := sub_self 1
  exact ⟨w, (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw_ne1)⟩

/-- Part (3c): On `E_b : y² = x³ + b` over `ZMod p` with `p ≡ 1 (mod 3)` and `b ≠ 0`,
`#E_b(𝔽_p) ≡ 1 + #{y : y² = b} (mod 3)` (exact orbit decomposition under `endoW`). -/
theorem cm0_card_mod_three {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    {b : ZMod p} (hb : b ≠ 0) :
    Fintype.card (cm0Curve b).Point % 3 =
      (1 + Fintype.card {y : ZMod p // y ^ 2 = b}) % 3 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hpnot3 : p ≠ 3 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp2
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero p hpnot3
  obtain ⟨w, hw⟩ := exists_primitive_cube_root_zmod (p := p) hp3
  let φ := endoW h2 h3 hb hw
  have hsplit : Fintype.card (cm0Curve b).Point =
      Fintype.card {P : (cm0Curve b).Point // φ P = P} +
        Fintype.card {P : (cm0Curve b).Point // φ P ≠ P} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun P : (cm0Curve b).Point => φ P = P)).symm
  -- Fixed points of endoW are {0} ∪ {(0, y) | y^2 = b}
  have hΔ := cm0_discriminant_ne_zero h2 h3 hb
  let eFix : {P : (cm0Curve b).Point // φ P = P} ≃ Option {y : ZMod p // y ^ 2 = b} :=
    { toFun := fun ⟨P, hP⟩ =>
        match P with
        | Point.zero => none
        | Point.some x y hns =>
            have hx0 : x = 0 := by
              have hfx := (endoW_fix_iff h2 h3 hb hw (Point.some x y hns)).mp hP
              rcases hfx with h0 | hx
              · cases h0
              · exact hx
            some ⟨y, by
              have heq := (shortCurve_equation 0 b x y).mp hns.1
              rw [hx0] at heq
              linear_combination heq⟩
      invFun := fun o =>
        match o with
        | none => ⟨Point.zero, map_zero φ⟩
        | some ⟨y, hy⟩ =>
            have hns : (cm0Curve b).Nonsingular 0 y := by
              rw [← (cm0Curve b).equation_iff_nonsingular_of_Δ_ne_zero hΔ, shortCurve_equation]
              linear_combination hy
            ⟨Point.some 0 y hns,
              (endoW_fix_iff h2 h3 hb hw (Point.some 0 y hns)).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨P, hP⟩ => by
        cases P with
        | zero => rfl
        | some x y hns =>
          have hx0 : x = 0 := by
            have hfx := (endoW_fix_iff h2 h3 hb hw (Point.some x y hns)).mp hP
            rcases hfx with h0 | hx
            · cases h0
            · exact hx
          apply Subtype.ext
          exact point_some_ext hx0.symm rfl
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some y => rfl }
  have hcardFix : Fintype.card {P : (cm0Curve b).Point // φ P = P} =
      1 + Fintype.card {y : ZMod p // y ^ 2 = b} := by
    rw [Fintype.card_congr eFix, Fintype.card_option, add_comm]
  -- Non-fixed points are partitioned into size-3 orbits under endoW
  let fNF : {P : (cm0Curve b).Point // φ P ≠ P} → {P : (cm0Curve b).Point // φ P ≠ P} :=
    fun ⟨P, hP⟩ => ⟨φ P, fun hc => hP (φ.injective hc)⟩
  have hf3 : ∀ x, fNF (fNF (fNF x)) = x := by
    rintro ⟨P, hP⟩
    apply Subtype.ext
    have hiter := endoW_iter_three h2 h3 hb hw P
    simpa [fNF, φ, Function.iterate_succ, Function.iterate_zero] using hiter
  have hfree : ∀ x, fNF x ≠ x := by
    rintro ⟨P, hP⟩ hc
    exact hP (congrArg Subtype.val hc)
  have hdvd3 : 3 ∣ Fintype.card {P : (cm0Curve b).Point // φ P ≠ P} :=
    three_dvd_card_of_free_order3 fNF hf3 hfree
  rcases hdvd3 with ⟨k, hk⟩
  rw [hsplit, hcardFix, hk]
  omega

/-- Part (3d): On `E_a : y² = x³ + a x` over `ZMod p` with `p ≡ 1 (mod 4)` and `a ≠ 0`:
the non-2-torsion points decompose into size-4 orbits under `endoI`, so:
- `4 ∣ (#E_a(𝔽_p) - 2)` when `¬ IsSquare (-a)`,
- `4 ∣ #E_a(𝔽_p)` when `IsSquare (-a)`,
- and `#E_a(𝔽_p)` is always even (`2 ∣ #E_a(𝔽_p)`). -/
theorem cm1728_card_mod_four {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    {a : ZMod p} (ha : a ≠ 0) :
    (¬ IsSquare (-a) → 4 ∣ Fintype.card (cm1728Curve a).Point - 2) ∧
      (IsSquare (-a) → 4 ∣ Fintype.card (cm1728Curve a).Point) ∧
      2 ∣ Fintype.card (cm1728Curve a).Point := by
  classical
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp2
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_zmod (p := p) hp4
  let φ := endoI h2 ha hi
  have hΔ := cm1728_discriminant_ne_zero h2 ha
  -- Split E_a(F_p) into 2-torsion (where φ(φ P) = P, i.e., -P = P) and non-2-torsion (φ(φ P) ≠ P)
  have hsplit : Fintype.card (cm1728Curve a).Point =
      Fintype.card {P : (cm1728Curve a).Point // φ (φ P) = P} +
        Fintype.card {P : (cm1728Curve a).Point // φ (φ P) ≠ P} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun P : (cm1728Curve a).Point => φ (φ P) = P)).symm
  -- On non-2-torsion points, φ has free order 4, so 4 divides its cardinality
  let fNF : {P : (cm1728Curve a).Point // φ (φ P) ≠ P} →
      {P : (cm1728Curve a).Point // φ (φ P) ≠ P} :=
    fun ⟨P, hP⟩ => ⟨φ P, fun hc => hP (φ.injective hc)⟩
  have hf4 : ∀ x, fNF (fNF (fNF (fNF x))) = x := by
    rintro ⟨P, hP⟩
    apply Subtype.ext
    have hiter := endoI_iter_four h2 ha hi P
    simpa [fNF, φ, Function.iterate_succ, Function.iterate_zero] using hiter
  have hfree2 : ∀ x, fNF (fNF x) ≠ x := by
    rintro ⟨P, hP⟩ hc
    exact hP (congrArg Subtype.val hc)
  have hdvd4 : 4 ∣ Fintype.card {P : (cm1728Curve a).Point // φ (φ P) ≠ P} :=
    four_dvd_card_of_free_order4 fNF hf4 hfree2
  -- Characterize φ(φ P) = P as P = 0 ∨ ptY P = 0, giving Option {x : ZMod p // x^3 + a*x = 0}
  have h2t_iff : ∀ (x y : ZMod p) (hns : (cm1728Curve a).Nonsingular x y),
      φ (φ (Point.some x y hns)) = Point.some x y hns ↔ y = 0 := by
    intro x y hns
    rw [show φ (φ (Point.some x y hns)) = -(Point.some x y hns) from endoI_endoI h2 ha hi _,
        Point.neg_some, Point.some.injEq, shortCurve_negY]
    constructor
    · rintro ⟨_, hy⟩
      have h2y : 2 * y = 0 := by linear_combination -hy
      exact (mul_eq_zero.mp h2y).resolve_left h2
    · rintro rfl
      exact ⟨rfl, neg_zero⟩
  let e2T : {P : (cm1728Curve a).Point // φ (φ P) = P} ≃
      Option {x : ZMod p // x ^ 3 + a * x = 0} :=
    { toFun := fun ⟨P, hP⟩ =>
        match P with
        | Point.zero => none
        | Point.some x y hns =>
            have hy0 : y = 0 := (h2t_iff x y hns).mp hP
            some ⟨x, by
              have heq := (shortCurve_equation a 0 x y).mp hns.1
              rw [hy0] at heq
              linear_combination -heq⟩
      invFun := fun o =>
        match o with
        | none => ⟨Point.zero, by change φ (φ 0) = 0; simp⟩
        | some ⟨x, hx⟩ =>
            have hns : (cm1728Curve a).Nonsingular x 0 := by
              rw [← (cm1728Curve a).equation_iff_nonsingular_of_Δ_ne_zero hΔ, shortCurve_equation]
              linear_combination -hx
            ⟨Point.some x 0 hns, (h2t_iff x 0 hns).mpr rfl⟩
      left_inv := fun ⟨P, hP⟩ => by
        cases P with
        | zero => rfl
        | some x y hns =>
          have hy0 : y = 0 := (h2t_iff x y hns).mp hP
          apply Subtype.ext
          exact point_some_ext rfl hy0.symm
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some x => rfl }
  have hcard2T : Fintype.card {P : (cm1728Curve a).Point // φ (φ P) = P} =
      1 + Fintype.card {x : ZMod p // x ^ 3 + a * x = 0} := by
    rw [Fintype.card_congr e2T, Fintype.card_option, add_comm]
  -- Count roots of x^3 + a*x = x * (x^2 + a) = 0: always 0, plus roots of x^2 = -a
  have hroots_ns : ¬ IsSquare (-a) → Fintype.card {x : ZMod p // x ^ 3 + a * x = 0} = 1 := by
    intro hnsq
    have huniq : ∀ x : {x : ZMod p // x ^ 3 + a * x = 0}, x = ⟨0, by ring⟩ := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      have hfac : x * (x ^ 2 + a) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hfac with hx0 | hsq
      · exact hx0
      · exfalso
        apply hnsq
        exact ⟨x, by linear_combination -hsq⟩
    have : Unique {x : ZMod p // x ^ 3 + a * x = 0} :=
      { default := ⟨0, by ring⟩
        uniq := huniq }
    exact Fintype.card_unique
  have hroots_sq : IsSquare (-a) → Fintype.card {x : ZMod p // x ^ 3 + a * x = 0} = 3 := by
    rintro ⟨r, hr⟩
    have hr2 : r ^ 2 = -a := by linear_combination -hr
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0] at hr2; exact ha (by linear_combination hr2)
    have hrn : r ≠ -r := by
      intro hc; exact hr0 ((mul_eq_zero.mp (by linear_combination hc : 2 * r = 0)).resolve_left h2)
    let S3 : Finset (ZMod p) := {0, r, -r}
    have hS3_card : S3.card = 3 := by
      have h0r : (0 : ZMod p) ≠ r := hr0.symm
      have h0nr : (0 : ZMod p) ≠ -r := by intro hc; exact hr0 (by linear_combination hc)
      simp only [S3, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        Finset.card_singleton, h0r, h0nr, hrn, or_self, not_false_eq_true]
    have hset : (Finset.univ.filter (fun x : ZMod p => x ^ 3 + a * x = 0)) = S3 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S3,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hfac : x * (x - r) * (x + r) = 0 := by
          linear_combination hx - x * hr2
        rcases mul_eq_zero.mp hfac with hxr | hxp
        · rcases mul_eq_zero.mp hxr with hx0 | hxm
          · exact Or.inl hx0
          · exact Or.inr (Or.inl (sub_eq_zero.mp hxm))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hxp))
      · rintro (rfl | hx | hx)
        · ring
        · rw [hx]; linear_combination r * hr2
        · rw [hx]; linear_combination -r * hr2
    rw [Fintype.card_subtype, hset, hS3_card]
  rcases hdvd4 with ⟨k, hk⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hnsq
    rw [hsplit, hcard2T, hroots_ns hnsq, hk]
    exact ⟨k, by omega⟩
  · intro hsq
    rw [hsplit, hcard2T, hroots_sq hsq, hk]
    exact ⟨k + 1, by omega⟩
  · by_cases hsq : IsSquare (-a)
    · rw [hsplit, hcard2T, hroots_sq hsq, hk]
      exact ⟨2 * k + 2, by omega⟩
    · rw [hsplit, hcard2T, hroots_ns hsq, hk]
      exact ⟨2 * k + 1, by omega⟩

end FiniteFieldCongruences

end CMAutomorphismRings
