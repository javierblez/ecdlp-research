import Mathlib

/-!
# T-7827: Short Weierstrass `j`-Invariant Classification, Twist `AddEquiv` Isomorphisms,
Automorphism Orders `(2, 4, 6)`, and `IsAlgClosed` Isomorphism Theorem

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) over any field `F` with
`(2 : F) ≠ 0` and `(3 : F) ≠ 0`:

1. **Discriminant and `j`-invariant**:
   - `shortW a b : WeierstrassCurve.Affine F` (`y² = x³ + a x + b`).
   - Exact `Δ = -16 (4 a³ + 27 b²)`, `c₄ = -48 a`, and `c₄³ / Δ = 1728 (4 a³) / (4 a³ + 27 b²)`.
   - Exact characterizations `shortJ a b = 0 ↔ a = 0` and `shortJ a b = 1728 ↔ b = 0`.
2. **Explicit scaling `AddEquiv`**:
   - `scaleEquiv u : (shortW a b).Point ≃+ (shortW (u⁴ a) (u⁶ b)).Point` sending
     `0 ↦ 0` and `(x, y) ↦ (u² x, u³ y)` directly on Mathlib `WeierstrassCurve.Affine.Point`.
   - `shortJ_scale`: `j`-invariance under `scaleEquiv`.
3. **Exact scaling automorphism classification**:
   - `isScaleAut a b u := (u : F)⁴ * a = a ∧ (u : F)⁶ * b = b`:
     - `a ≠ 0 ∧ b ≠ 0` (`j ≠ 0, 1728`): exact set `{1, -1}` of cardinality `2`.
     - `b = 0, a ≠ 0` (`j = 1728`): `{u | u⁴ = 1}`, cardinality `4` when `∃ i, i² = -1` else `2`.
     - `a = 0, b ≠ 0` (`j = 0`): `{u | u⁶ = 1}`, cardinality `6` when `∃ ω, ω² + ω + 1 = 0` else `2`.
4. **Complete `j`-invariant twist classification & `IsAlgClosed` theorem**:
   - Sextic twist (`j = 0`), quartic twist (`j = 1728`), quadratic twist (`j ≠ 0, 1728`,
     `c = (a₁ b₂)/(a₂ b₁)`, `a₂ = c² a₁ ∧ b₂ = c³ b₁`, isomorphic via `scaleEquiv` iff `IsSquare c`).
   - `isAlgClosed_iso_of_j_eq`: over `[IsAlgClosed F]`, `shortJ a₁ b₁ = shortJ a₂ b₂ → Nonempty ((shortW a₁ b₁).Point ≃+ (shortW a₂ b₂).Point)`.
-/

open WeierstrassCurve
open WeierstrassCurve.Affine (Point)

namespace JInvariantClassification

section ShortWeierstrassInvariants

variable {F : Type*} [Field F]

/-- Short Weierstrass affine curve `y² = x³ + a x + b`. -/
def shortW (a b : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Explicit `j`-invariant formula `1728 * (4 a³) / (4 a³ + 27 b²)` for `shortW a b`. -/
def shortJ (a b : F) : F :=
  1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)

lemma shortW_equation (a b x y : F) :
    (shortW a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp only [shortW]
  constructor <;> intro h <;> linear_combination h

lemma shortW_negY (a b x y : F) : (shortW a b).negY x y = -y := by
  simp [Affine.negY, shortW]

lemma shortW_c4 (a b : F) : (shortW a b).c₄ = -48 * a := by
  simp only [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- Exact discriminant `(shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2)`. -/
theorem shortW_Δ (a b : F) : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem shortW_Δ_ne_zero_iff {a b : F} (h2 : (2 : F) ≠ 0) :
    (shortW a b).Δ ≠ 0 ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  have hm16 : (-16 : F) ≠ 0 := by
    have h : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [h]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  rw [shortW_Δ]
  exact ⟨fun h hc => h (by rw [hc, mul_zero]), fun h => mul_ne_zero hm16 h⟩

/-- Exact match between Mathlib's `c₄³ / Δ` and `shortJ a b = 1728 * (4 a³) / (4 a³ + 27 b²)`. -/
theorem shortW_c4_cube_div_Δ {a b : F} (h2 : (2 : F) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortW a b).c₄ ^ 3 / (shortW a b).Δ = shortJ a b := by
  have hm16 : (-16 : F) ≠ 0 := by
    have h : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [h]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  rw [shortW_c4, shortW_Δ, shortJ, div_eq_div_iff (mul_ne_zero hm16 hD) hD]
  ring

lemma ne_zero_1728 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : (1728 : F) ≠ 0 := by
  have h : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h]
  exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)

lemma ne_zero_4 (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  have h : (4 : F) = 2 ^ 2 := by norm_num
  rw [h]
  exact pow_ne_zero 2 h2

lemma ne_zero_27 (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  have h : (27 : F) = 3 ^ 3 := by norm_num
  rw [h]
  exact pow_ne_zero 3 h3

/-- Characterization `j = 0 ↔ a = 0` for nonsingular short Weierstrass curves (`char ≠ 2, 3`). -/
theorem shortJ_eq_zero_iff {a b : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    shortJ a b = 0 ↔ a = 0 := by
  rw [shortJ, div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · have ha3 : a ^ 3 = 0 := by
        have hfac : (1728 * 4 : F) * a ^ 3 = 0 := by linear_combination hnum
        exact (mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (ne_zero_1728 h2 h3) (ne_zero_4 h2))
      exact eq_zero_of_pow_eq_zero ha3
    · exact absurd hden hD
  · intro ha
    left
    rw [ha]
    ring

/-- Characterization `j = 1728 ↔ b = 0` for nonsingular short Weierstrass curves (`char ≠ 2, 3`). -/
theorem shortJ_eq_1728_iff {a b : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    shortJ a b = 1728 ↔ b = 0 := by
  rw [shortJ, div_eq_iff hD]
  constructor
  · intro h
    have hfac : (1728 * 27 : F) * b ^ 2 = 0 := by linear_combination -h
    have hb2 : b ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (ne_zero_1728 h2 h3) (ne_zero_27 h3))
    exact eq_zero_of_pow_eq_zero hb2
  · intro hb
    rw [hb]
    ring

/-- `j`-invariance under `(a, b) ↦ (u⁴ a, u⁶ b)` for any `u : Fˣ`. -/
theorem shortJ_scale (a b : F) (u : Fˣ) :
    shortJ ((u : F) ^ 4 * a) ((u : F) ^ 6 * b) = shortJ a b := by
  have hu12 : (u : F) ^ 12 ≠ 0 := pow_ne_zero 12 u.ne_zero
  simp only [shortJ]
  have hnum : 1728 * (4 * ((u : F) ^ 4 * a) ^ 3) = (u : F) ^ 12 * (1728 * (4 * a ^ 3)) := by ring
  have hden : 4 * ((u : F) ^ 4 * a) ^ 3 + 27 * ((u : F) ^ 6 * b) ^ 2 =
      (u : F) ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hu12]

end ShortWeierstrassInvariants

section ScalingAddEquiv

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
lemma point_some_ext {W : WeierstrassCurve.Affine F} {x1 y1 x2 y2 : F}
    {h1 : W.Nonsingular x1 y1} {h2 : W.Nonsingular x2 y2}
    (hx : x1 = x2) (hy : y1 = y2) :
    (Point.some x1 y1 h1 : W.Point) = Point.some x2 y2 h2 :=
  (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩

omit [DecidableEq F] in
lemma shortW_nonsingular_scale {a b x y : F} (u : Fˣ)
    (h : (shortW a b).Nonsingular x y) :
    (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).Nonsingular
      ((u : F) ^ 2 * x) ((u : F) ^ 3 * y) := by
  rw [Affine.nonsingular_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [shortW_equation] at h ⊢
    linear_combination (u : F) ^ 6 * h.1
  · rcases h.2 with hX | hY
    · left
      intro hc
      apply hX
      simp only [Affine.polynomialX, shortW] at hc ⊢
      have hrel : (u : F) ^ 4 * (-(3 * x ^ 2) - a) = 0 := by linear_combination hc
      have h0 := (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 4 u.ne_zero)
      linear_combination h0
    · right
      intro hc
      apply hY
      simp only [Affine.polynomialY, shortW] at hc ⊢
      have hrel : (u : F) ^ 3 * (2 * y) = 0 := by linear_combination hc
      have h0 := (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 u.ne_zero)
      linear_combination h0

/-- Scaling map `(x, y) ↦ (u² x, u³ y)` on Mathlib `WeierstrassCurve.Affine.Point`. -/
def scaleMap {a b : F} (u : Fˣ) :
    (shortW a b).Point → (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).Point
  | Point.zero => Point.zero
  | Point.some x y h => Point.some ((u : F) ^ 2 * x) ((u : F) ^ 3 * y) (shortW_nonsingular_scale u h)

lemma scaleMap_zero {a b : F} (u : Fˣ) : scaleMap (a := a) (b := b) u 0 = 0 := rfl

lemma scaleMap_add {a b : F} (u : Fˣ) (P Q : (shortW a b).Point) :
    scaleMap u (P + Q) = scaleMap u P + scaleMap u Q := by
  have hu : (u : F) ≠ 0 := u.ne_zero
  have hu2 : (u : F) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : (u : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  cases P with
  | zero => simp [scaleMap, ← Point.zero_def]
  | some x1 y1 h1 =>
    cases Q with
    | zero => simp [scaleMap, ← Point.zero_def]
    | some x2 y2 h2 =>
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = (shortW a b).negY x1 y2
        · have hy' : (u : F) ^ 3 * y1 =
              (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).negY ((u : F) ^ 2 * x1) ((u : F) ^ 3 * y2) := by
            rw [shortW_negY] at hy ⊢; rw [hy]; ring
          rw [Point.add_of_Y_eq rfl hy]
          simp only [scaleMap]
          rw [Point.add_of_Y_eq rfl hy', ← Point.zero_def]
        · have hy' : (u : F) ^ 3 * y1 ≠
              (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).negY ((u : F) ^ 2 * x1) ((u : F) ^ 3 * y2) := by
            rw [shortW_negY] at hy ⊢
            intro hc
            apply hy
            have hrel : (u : F) ^ 3 * (y1 + y2) = 0 := by linear_combination hc
            have h0 := (mul_eq_zero.mp hrel).resolve_left hu3
            linear_combination h0
          rw [Point.add_of_Y_ne hy]
          simp only [scaleMap]
          rw [Point.add_of_Y_ne hy']
          have hsl : (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).slope
              ((u : F) ^ 2 * x1) ((u : F) ^ 2 * x1) ((u : F) ^ 3 * y1) ((u : F) ^ 3 * y2) =
              (u : F) * (shortW a b).slope x1 x1 y1 y2 := by
            rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, shortW_negY, shortW_negY]
            simp only [shortW]
            have hden : y1 - -y2 ≠ 0 := by
              rw [shortW_negY] at hy
              intro hc; exact hy (by linear_combination hc)
            have hden' : (u : F) ^ 3 * y1 - -((u : F) ^ 3 * y2) ≠ 0 := by
              have h : (u : F) ^ 3 * y1 - -((u : F) ^ 3 * y2) = (u : F) ^ 3 * (y1 - -y2) := by ring
              rw [h]; exact mul_ne_zero hu3 hden
            field_simp [hu, hden, hden']
            ring
          apply point_some_ext
          · rw [Affine.addX, Affine.addX, hsl]; simp only [shortW]; ring
          · rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, Affine.addX, Affine.addX,
                shortW_negY, shortW_negY, hsl]
            simp only [shortW]; ring
      · have hx' : (u : F) ^ 2 * x1 ≠ (u : F) ^ 2 * x2 := by
          intro hc; exact hx (mul_left_cancel₀ hu2 hc)
        rw [Point.add_of_X_ne hx]
        simp only [scaleMap]
        rw [Point.add_of_X_ne hx']
        have hsl : (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).slope
            ((u : F) ^ 2 * x1) ((u : F) ^ 2 * x2) ((u : F) ^ 3 * y1) ((u : F) ^ 3 * y2) =
            (u : F) * (shortW a b).slope x1 x2 y1 y2 := by
          rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
          have hden : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
          have hden' : (u : F) ^ 2 * x1 - (u : F) ^ 2 * x2 ≠ 0 := sub_ne_zero.mpr hx'
          field_simp [hu, hden, hden']
        apply point_some_ext
        · rw [Affine.addX, Affine.addX, hsl]; simp only [shortW]; ring
        · rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, Affine.addX, Affine.addX,
              shortW_negY, shortW_negY, hsl]
          simp only [shortW]; ring

/-- Helper: transporting `shortW a1 b1` to `shortW a2 b2` when coefficients are equal. -/
def shortWCastEquiv {a1 b1 a2 b2 : F} (ha : a1 = a2) (hb : b1 = b2) :
    (shortW a1 b1).Point ≃+ (shortW a2 b2).Point := by
  subst ha; subst hb; exact AddEquiv.refl _

/-- Explicit `AddEquiv` group isomorphism
`scaleEquiv u : (shortW a b).Point ≃+ (shortW (u⁴ a) (u⁶ b)).Point`. -/
def scaleEquiv {a b : F} (u : Fˣ) :
    (shortW a b).Point ≃+ (shortW ((u : F) ^ 4 * a) ((u : F) ^ 6 * b)).Point where
  toFun := scaleMap u
  invFun P :=
    shortWCastEquiv
      (by simp [← mul_assoc, ← mul_pow])
      (by simp [← mul_assoc, ← mul_pow])
      (scaleMap u⁻¹ P)
  left_inv P := by
    cases P with
    | zero =>
      have hcast0 : ∀ {a' b' : F} (h1 : a' = a) (h2 : b' = b),
          shortWCastEquiv h1 h2 Point.zero = Point.zero := by
        intro _ _ h1 h2; subst h1; subst h2; rfl
      exact hcast0 _ _
    | some x y h =>
      have ha : ((u⁻¹ : Fˣ) : F) ^ 4 * ((u : F) ^ 4 * a) = a := by
        simp [← mul_assoc, ← mul_pow]
      have hb : ((u⁻¹ : Fˣ) : F) ^ 6 * ((u : F) ^ 6 * b) = b := by
        simp [← mul_assoc, ← mul_pow]
      change shortWCastEquiv ha hb
        (Point.some (((u⁻¹ : Fˣ) : F) ^ 2 * ((u : F) ^ 2 * x))
          (((u⁻¹ : Fˣ) : F) ^ 3 * ((u : F) ^ 3 * y)) _) = Point.some x y h
      have hx : ((u⁻¹ : Fˣ) : F) ^ 2 * ((u : F) ^ 2 * x) = x := by
        simp [← mul_assoc, ← mul_pow]
      have hy : ((u⁻¹ : Fˣ) : F) ^ 3 * ((u : F) ^ 3 * y) = y := by
        simp [← mul_assoc, ← mul_pow]
      have hcast : ∀ {a' b' : F} (h1 : a' = a) (h2 : b' = b) (x' y' : F)
          (hns : (shortW a' b').Nonsingular x' y'),
          x' = x → y' = y → shortWCastEquiv h1 h2 (Point.some x' y' hns) = Point.some x y h := by
        intro a' b' h1 h2 x' y' hns hx' hy'
        subst h1; subst h2; exact point_some_ext hx' hy'
      exact hcast ha hb _ _ _ hx hy
  right_inv Q := by
    cases Q with
    | zero =>
      have hcast0 : ∀ {a' b' : F} (h1 : a' = a) (h2 : b' = b),
          scaleMap u (shortWCastEquiv h1 h2 Point.zero) = Point.zero := by
        intro _ _ h1 h2; subst h1; subst h2; rfl
      exact hcast0 _ _
    | some X Y h =>
      have ha : ((u⁻¹ : Fˣ) : F) ^ 4 * ((u : F) ^ 4 * a) = a := by
        simp [← mul_assoc, ← mul_pow]
      have hb : ((u⁻¹ : Fˣ) : F) ^ 6 * ((u : F) ^ 6 * b) = b := by
        simp [← mul_assoc, ← mul_pow]
      have hcast : ∀ {a' b' : F} (h1 : a' = a) (h2 : b' = b) (x' y' : F)
          (hns : (shortW a' b').Nonsingular x' y'),
          (u : F) ^ 2 * x' = X → (u : F) ^ 3 * y' = Y →
          scaleMap u (shortWCastEquiv h1 h2 (Point.some x' y' hns)) = Point.some X Y h := by
        intro a' b' h1 h2 x' y' hns hx' hy'
        subst h1; subst h2
        exact point_some_ext hx' hy'
      refine hcast ha hb _ _ _ ?_ ?_
      · simp [← mul_assoc, ← mul_pow]
      · simp [← mul_assoc, ← mul_pow]
  map_add' := scaleMap_add u

/-- Explicit `AddEquiv` between `shortW a1 b1` and `shortW a2 b2` given `u⁴ a1 = a2` and `u⁶ b1 = b2`. -/
def scaleEquivOfEq {a1 b1 a2 b2 : F} (u : Fˣ)
    (ha : (u : F) ^ 4 * a1 = a2) (hb : (u : F) ^ 6 * b1 = b2) :
    (shortW a1 b1).Point ≃+ (shortW a2 b2).Point :=
  (scaleEquiv u).trans (shortWCastEquiv ha hb)

end ScalingAddEquiv

section AutomorphismClassification

variable {F : Type*} [Field F] [DecidableEq F]

/-- Predicate for scaling automorphisms `(x, y) ↦ (u² x, u³ y)` fixing `shortW a b`. -/
def isScaleAut (a b : F) (u : Fˣ) : Prop :=
  (u : F) ^ 4 * a = a ∧ (u : F) ^ 6 * b = b

/-- Every scaling automorphism induces a group automorphism of `(shortW a b).Point`. -/
def scaleAutToAddEquiv {a b : F} {u : Fˣ} (hu : isScaleAut a b u) :
    (shortW a b).Point ≃+ (shortW a b).Point :=
  scaleEquivOfEq u hu.1 hu.2

omit [DecidableEq F] in
lemma one_ne_neg_one_units (h2 : (2 : F) ≠ 0) : (1 : Fˣ) ≠ (-1 : Fˣ) := by
  intro hc
  have hval : (1 : F) = -1 := congrArg (fun x : Fˣ => (x : F)) hc
  exact h2 (by linear_combination hval)

omit [DecidableEq F] in
/-- Generic case (`a ≠ 0 ∧ b ≠ 0`, i.e. `j ≠ 0, 1728`): `isScaleAut a b u ↔ u = 1 ∨ u = -1`. -/
theorem scaleAut_generic_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (u : Fˣ) :
    isScaleAut a b u ↔ u = 1 ∨ u = -1 := by
  constructor
  · rintro ⟨h4, h6⟩
    have hu4 : (u : F) ^ 4 = 1 := by
      have h : ((u : F) ^ 4 - 1) * a = 0 := by linear_combination h4
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ha)
    have hu6 : (u : F) ^ 6 = 1 := by
      have h : ((u : F) ^ 6 - 1) * b = 0 := by linear_combination h6
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hb)
    have hu2 : (u : F) ^ 2 = 1 := by
      calc (u : F) ^ 2 = (u : F) ^ 2 * 1 := (mul_one _).symm
        _ = (u : F) ^ 2 * (u : F) ^ 4 := by rw [hu4]
        _ = (u : F) ^ 6 := by ring
        _ = 1 := hu6
    rcases sq_eq_one_iff.mp hu2 with h1 | hm1
    · left; exact Units.ext h1
    · right; exact Units.ext hm1
  · rintro (rfl | rfl) <;> constructor <;> (simp; try ring)

/-- Exact order-2 scaling automorphism set `{1, -1}` when `a ≠ 0 ∧ b ≠ 0`. -/
theorem scaleAut_generic_card {a b : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ S : Finset Fˣ, (∀ u : Fˣ, u ∈ S ↔ isScaleAut a b u) ∧ S.card = 2 := by
  refine ⟨{1, -1}, ?_, ?_⟩
  · intro u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (scaleAut_generic_iff ha hb u).symm
  · rw [Finset.card_pair (one_ne_neg_one_units h2)]

omit [DecidableEq F] in
/-- Case `j = 1728` (`b = 0, a ≠ 0`): `isScaleAut a 0 u ↔ u ^ 4 = 1`. -/
theorem scaleAut_j1728_iff {a : F} (ha : a ≠ 0) (u : Fˣ) :
    isScaleAut a 0 u ↔ (u : F) ^ 4 = 1 := by
  constructor
  · intro ⟨h4, _⟩
    have h : ((u : F) ^ 4 - 1) * a = 0 := by linear_combination h4
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ha)
  · intro h4
    exact ⟨by rw [h4, one_mul], by simp⟩

/-- Case `j = 1728` when `∃ i, i² = -1`: exact order-4 automorphism set `{1, -1, i, -i}`. -/
theorem scaleAut_j1728_card_four {a i : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hi : i ^ 2 = -1) :
    ∃ S : Finset Fˣ, (∀ u : Fˣ, u ∈ S ↔ isScaleAut a 0 u) ∧ S.card = 4 := by
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hi; exact one_ne_zero (by linear_combination hi)
  let ui : Fˣ := Units.mk0 i hi0
  have h1m1 : (1 : Fˣ) ≠ -1 := one_ne_neg_one_units h2
  have h1i : (1 : Fˣ) ≠ ui := by
    intro hc; have hv : (1 : F) = i := congrArg Units.val hc
    rw [← hv] at hi; exact h2 (by linear_combination hi)
  have h1mi : (1 : Fˣ) ≠ -ui := by
    intro hc; have hv : (1 : F) = -i := congrArg Units.val hc
    have h1 : i = -1 := by linear_combination hv
    rw [h1] at hi; exact h2 (by linear_combination hi)
  have hm1i : (-1 : Fˣ) ≠ ui := by
    intro hc; have hv : (-1 : F) = i := congrArg Units.val hc
    rw [← hv] at hi; exact h2 (by linear_combination hi)
  have hm1mi : (-1 : Fˣ) ≠ -ui := by
    intro hc; have hv : (-1 : F) = -i := congrArg Units.val hc
    have h1 : i = 1 := by linear_combination hv
    rw [h1] at hi; exact h2 (by linear_combination hi)
  have himi : ui ≠ -ui := by
    intro hc; have hv : i = -i := congrArg Units.val hc
    have h2i : 2 * i = 0 := by linear_combination hv
    exact hi0 ((mul_eq_zero.mp h2i).resolve_left h2)
  refine ⟨{1, -1, ui, -ui}, ?_, ?_⟩
  · intro u
    rw [scaleAut_j1728_iff ha]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · simp
      · norm_num
      · change i ^ 4 = 1; linear_combination (i ^ 2 - 1) * hi
      · change (-i) ^ 4 = 1; linear_combination (i ^ 2 - 1) * hi
    · intro h4
      have hfac : ((u : F) ^ 2 - 1) * ((u : F) ^ 2 + 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp hfac with h2p | h2m
      · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h2p) with h1 | hm1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Or.inl (Units.ext hm1))
      · have hsq : (u : F) ^ 2 = i ^ 2 := by linear_combination h2m - hi
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpi | hmi
        · exact Or.inr (Or.inr (Or.inl (Units.ext hpi)))
        · exact Or.inr (Or.inr (Or.inr (Units.ext hmi)))
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [himi]
    · simp [hm1i, hm1mi]
    · simp [h1m1, h1i, h1mi]

/-- Case `j = 1728` when `¬ ∃ i, i² = -1`: exact order-2 automorphism set `{1, -1}`. -/
theorem scaleAut_j1728_card_two {a : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hnoi : ¬ ∃ i : F, i ^ 2 = -1) :
    ∃ S : Finset Fˣ, (∀ u : Fˣ, u ∈ S ↔ isScaleAut a 0 u) ∧ S.card = 2 := by
  refine ⟨{1, -1}, ?_, Finset.card_pair (one_ne_neg_one_units h2)⟩
  intro u
  rw [scaleAut_j1728_iff ha]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · simp
    · norm_num
  · intro h4
    have hfac : ((u : F) ^ 2 - 1) * ((u : F) ^ 2 + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp hfac with h2p | h2m
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h2p) with h1 | hm1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext hm1)
    · exact absurd ⟨(u : F), by linear_combination h2m⟩ hnoi

omit [DecidableEq F] in
/-- Case `j = 0` (`a = 0, b ≠ 0`): `isScaleAut 0 b u ↔ u ^ 6 = 1`. -/
theorem scaleAut_j0_iff {b : F} (hb : b ≠ 0) (u : Fˣ) :
    isScaleAut 0 b u ↔ (u : F) ^ 6 = 1 := by
  constructor
  · intro ⟨_, h6⟩
    have h : ((u : F) ^ 6 - 1) * b = 0 := by linear_combination h6
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hb)
  · intro h6
    exact ⟨by simp, by rw [h6, one_mul]⟩

/-- Case `j = 0` when `∃ ω, ω² + ω + 1 = 0`: exact order-6 automorphism set
`{1, -1, ω, -ω, ω², -ω²}`. -/
theorem scaleAut_j0_card_six {b ω : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ S : Finset Fˣ, (∀ u : Fˣ, u ∈ S ↔ isScaleAut 0 b u) ∧ S.card = 6 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω3; exact one_ne_zero (by linear_combination -hω3)
  let uω : Fˣ := Units.mk0 ω hω0
  have hω_ne1 : ω ≠ 1 := by
    intro h1; rw [h1] at hω; exact h3 (by linear_combination hω)
  have hω_nem1 : ω ≠ -1 := by
    intro h1; rw [h1] at hω; exact one_ne_zero (by linear_combination hω)
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h1
    have h : ω = -2 := by linear_combination hω - h1
    have h3z : (3 : F) = 0 := by linear_combination h1 - (ω - 2) * h
    exact h3 h3z
  have hω2_nem1 : ω ^ 2 ≠ -1 := by
    intro h1
    have h : ω = 0 := by linear_combination hω - h1
    exact hω0 h
  have hω_neω2 : ω ≠ ω ^ 2 := by
    intro h1
    have h : ω * (1 - ω) = 0 := by linear_combination h1
    exact hω_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hω0)).symm
  have hω_nemω2 : ω ≠ -(ω ^ 2) := by
    intro h1
    have h : (1 : F) = 0 := by linear_combination hω - h1
    exact one_ne_zero h
  have h1m1 : (1 : Fˣ) ≠ -1 := one_ne_neg_one_units h2
  have hu_ne : ∀ (x y : Fˣ), (x : F) ≠ (y : F) → x ≠ y := fun _ _ h hc => h (congrArg Units.val hc)
  have h2ne : ∀ x : F, x ≠ 0 → x ≠ -x := by
    intro x hx hc; exact hx ((mul_eq_zero.mp (show 2 * x = 0 by linear_combination hc)).resolve_left h2)
  refine ⟨{1, -1, uω, -uω, uω ^ 2, -(uω ^ 2)}, ?_, ?_⟩
  · intro u
    rw [scaleAut_j0_iff hb]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp
      · norm_num
      · change ω ^ 6 = 1; linear_combination (ω ^ 3 + 1) * hω3
      · change (-ω) ^ 6 = 1; linear_combination (ω ^ 3 + 1) * hω3
      · change (ω ^ 2) ^ 6 = 1; linear_combination (ω ^ 9 + ω ^ 6 + ω ^ 3 + 1) * hω3
      · change (-(ω ^ 2)) ^ 6 = 1; linear_combination (ω ^ 9 + ω ^ 6 + ω ^ 3 + 1) * hω3
    · intro h6
      have hfac : ((u : F) - 1) * ((u : F) + 1) * ((u : F) ^ 2 + (u : F) + 1) *
          ((u : F) ^ 2 - (u : F) + 1) = 0 := by linear_combination h6
      rcases mul_eq_zero.mp hfac with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3'
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · exact Or.inl (Units.ext (sub_eq_zero.mp h1'))
          · exact Or.inr (Or.inl (Units.ext (eq_neg_of_add_eq_zero_left h2')))
        · have hf : ((u : F) - ω) * ((u : F) - ω ^ 2) = 0 := by
            linear_combination h3' - (u : F) * hω + hω3
          rcases mul_eq_zero.mp hf with ha' | hb'
          · exact Or.inr (Or.inr (Or.inl (Units.ext (sub_eq_zero.mp ha'))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Units.ext (sub_eq_zero.mp hb'))))))
      · have hf : ((u : F) + ω) * ((u : F) + ω ^ 2) = 0 := by
          linear_combination h4 + (u : F) * hω + hω3
        rcases mul_eq_zero.mp hf with ha' | hb'
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Units.ext (eq_neg_of_add_eq_zero_left ha')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hb'))))))
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hu_ne _ _ (h2ne (ω ^ 2) (pow_ne_zero 2 hω0))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hu_ne _ _ ?_, hu_ne _ _ ?_⟩
      · change -ω ≠ ω ^ 2; intro hc; exact hω_nemω2 (by linear_combination -hc)
      · change -ω ≠ -(ω ^ 2); intro hc; exact hω_neω2 (by linear_combination -hc)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hu_ne _ _ (h2ne ω hω0), hu_ne _ _ hω_neω2, hu_ne _ _ hω_nemω2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hu_ne _ _ hω_nem1.symm, hu_ne _ _ ?_, hu_ne _ _ hω2_nem1.symm, hu_ne _ _ ?_⟩
      · change (-1 : F) ≠ -ω; intro hc; exact hω_ne1 (by linear_combination hc)
      · change (-1 : F) ≠ -(ω ^ 2); intro hc; exact hω2_ne1 (by linear_combination hc)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨h1m1, hu_ne _ _ hω_ne1.symm, hu_ne _ _ ?_, hu_ne _ _ hω2_ne1.symm, hu_ne _ _ ?_⟩
      · change (1 : F) ≠ -ω; intro hc; exact hω_nem1 (by linear_combination hc)
      · change (1 : F) ≠ -(ω ^ 2); intro hc; exact hω2_nem1 (by linear_combination hc)

/-- Case `j = 0` when `¬ ∃ ω, ω² + ω + 1 = 0`: exact order-2 automorphism set `{1, -1}`. -/
theorem scaleAut_j0_card_two {b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0)
    (hnoω : ¬ ∃ ω : F, ω ^ 2 + ω + 1 = 0) :
    ∃ S : Finset Fˣ, (∀ u : Fˣ, u ∈ S ↔ isScaleAut 0 b u) ∧ S.card = 2 := by
  refine ⟨{1, -1}, ?_, Finset.card_pair (one_ne_neg_one_units h2)⟩
  intro u
  rw [scaleAut_j0_iff hb]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · simp
    · norm_num
  · intro h6
    have hfac : ((u : F) - 1) * ((u : F) + 1) * ((u : F) ^ 2 + (u : F) + 1) *
        ((u : F) ^ 2 - (u : F) + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact Or.inl (Units.ext (sub_eq_zero.mp h1'))
        · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2'))
      · exact absurd ⟨(u : F), h3'⟩ hnoω
    · exact absurd ⟨-(u : F), by linear_combination h4⟩ hnoω

end AutomorphismClassification

section TwistAndIsAlgClosedClassification

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
lemma j_eq_implies_a_zero_iff {a1 b1 a2 b2 : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hD1 : 4 * a1 ^ 3 + 27 * b1 ^ 2 ≠ 0) (hD2 : 4 * a2 ^ 3 + 27 * b2 ^ 2 ≠ 0)
    (hj : shortJ a1 b1 = shortJ a2 b2) :
    a1 = 0 ↔ a2 = 0 := by
  rw [← shortJ_eq_zero_iff h2 h3 hD1, ← shortJ_eq_zero_iff h2 h3 hD2, hj]

omit [DecidableEq F] in
lemma j_eq_implies_b_zero_iff {a1 b1 a2 b2 : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hD1 : 4 * a1 ^ 3 + 27 * b1 ^ 2 ≠ 0) (hD2 : 4 * a2 ^ 3 + 27 * b2 ^ 2 ≠ 0)
    (hj : shortJ a1 b1 = shortJ a2 b2) :
    b1 = 0 ↔ b2 = 0 := by
  rw [← shortJ_eq_1728_iff h2 h3 hD1, ← shortJ_eq_1728_iff h2 h3 hD2, hj]

omit [DecidableEq F] in
/-- Sextic twist classification (`j = 0`, `a1 = 0`). -/
theorem twist_sextic_classification {a1 b1 a2 b2 : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hD1 : 4 * a1 ^ 3 + 27 * b1 ^ 2 ≠ 0) (hD2 : 4 * a2 ^ 3 + 27 * b2 ^ 2 ≠ 0)
    (hj : shortJ a1 b1 = shortJ a2 b2) (ha1 : a1 = 0) :
    a2 = 0 ∧ b1 ≠ 0 ∧ b2 ≠ 0 ∧
      ((∃ u : Fˣ, (u : F) ^ 4 * a1 = a2 ∧ (u : F) ^ 6 * b1 = b2) ↔
        ∃ u : Fˣ, (u : F) ^ 6 = b2 / b1) := by
  have ha2 : a2 = 0 := (j_eq_implies_a_zero_iff h2 h3 hD1 hD2 hj).mp ha1
  have hb1 : b1 ≠ 0 := by
    intro h0; rw [ha1, h0] at hD1; exact hD1 (by ring)
  have hb2 : b2 ≠ 0 := by
    intro h0; rw [ha2, h0] at hD2; exact hD2 (by ring)
  refine ⟨ha2, hb1, hb2, ?_⟩
  constructor
  · rintro ⟨u, _, h6⟩
    exact ⟨u, by rw [eq_div_iff hb1]; exact h6⟩
  · rintro ⟨u, h6⟩
    refine ⟨u, by simp [ha1, ha2], ?_⟩
    rw [h6, div_mul_cancel₀ _ hb1]

omit [DecidableEq F] in
/-- Quartic twist classification (`j = 1728`, `b1 = 0`). -/
theorem twist_quartic_classification {a1 b1 a2 b2 : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hD1 : 4 * a1 ^ 3 + 27 * b1 ^ 2 ≠ 0) (hD2 : 4 * a2 ^ 3 + 27 * b2 ^ 2 ≠ 0)
    (hj : shortJ a1 b1 = shortJ a2 b2) (hb1 : b1 = 0) :
    b2 = 0 ∧ a1 ≠ 0 ∧ a2 ≠ 0 ∧
      ((∃ u : Fˣ, (u : F) ^ 4 * a1 = a2 ∧ (u : F) ^ 6 * b1 = b2) ↔
        ∃ u : Fˣ, (u : F) ^ 4 = a2 / a1) := by
  have hb2 : b2 = 0 := (j_eq_implies_b_zero_iff h2 h3 hD1 hD2 hj).mp hb1
  have ha1 : a1 ≠ 0 := by
    intro h0; rw [h0, hb1] at hD1; exact hD1 (by ring)
  have ha2 : a2 ≠ 0 := by
    intro h0; rw [h0, hb2] at hD2; exact hD2 (by ring)
  refine ⟨hb2, ha1, ha2, ?_⟩
  constructor
  · rintro ⟨u, h4, _⟩
    exact ⟨u, by rw [eq_div_iff ha1]; exact h4⟩
  · rintro ⟨u, h4⟩
    refine ⟨u, ?_, by simp [hb1, hb2]⟩
    rw [h4, div_mul_cancel₀ _ ha1]

omit [DecidableEq F] in
/-- Quadratic twist classification (`j ≠ 0, 1728`, i.e. `a1 ≠ 0 ∧ b1 ≠ 0`):
setting `c = (a1 * b2) / (a2 * b1)`, we have `c ≠ 0`, `a2 = c² * a1`, `b2 = c³ * b1`,
and `(∃ u : Fˣ, u⁴ a1 = a2 ∧ u⁶ b1 = b2) ↔ IsSquare c`. -/
theorem twist_quadratic_classification {a1 b1 a2 b2 : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hD1 : 4 * a1 ^ 3 + 27 * b1 ^ 2 ≠ 0) (hD2 : 4 * a2 ^ 3 + 27 * b2 ^ 2 ≠ 0)
    (hj : shortJ a1 b1 = shortJ a2 b2) (ha1 : a1 ≠ 0) (hb1 : b1 ≠ 0) :
    let c : F := (a1 * b2) / (a2 * b1)
    a2 ≠ 0 ∧ b2 ≠ 0 ∧ c ≠ 0 ∧ a2 = c ^ 2 * a1 ∧ b2 = c ^ 3 * b1 ∧
      ((∃ u : Fˣ, (u : F) ^ 4 * a1 = a2 ∧ (u : F) ^ 6 * b1 = b2) ↔ IsSquare c) := by
  intro c
  have ha2 : a2 ≠ 0 := fun h => ha1 ((j_eq_implies_a_zero_iff h2 h3 hD1 hD2 hj).mpr h)
  have hb2 : b2 ≠ 0 := fun h => hb1 ((j_eq_implies_b_zero_iff h2 h3 hD1 hD2 hj).mpr h)
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero ha1 hb2) (mul_ne_zero ha2 hb1)
  have hrel : a1 ^ 3 * b2 ^ 2 = a2 ^ 3 * b1 ^ 2 := by
    simp only [shortJ] at hj
    rw [div_eq_div_iff hD1 hD2] at hj
    have hfac : (1728 * 4 * 27 : F) * (a1 ^ 3 * b2 ^ 2 - a2 ^ 3 * b1 ^ 2) = 0 := by
      linear_combination hj
    have hcoeff : (1728 * 4 * 27 : F) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_zero_1728 h2 h3) (ne_zero_4 h2)) (ne_zero_27 h3)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoeff)
  have ha_tw : a2 = c ^ 2 * a1 := by
    simp only [c]
    field_simp [ha2, hb1]
    linear_combination -hrel
  have hb_tw : b2 = c ^ 3 * b1 := by
    simp only [c]
    field_simp [ha2, hb1]
    linear_combination -hrel
  refine ⟨ha2, hb2, hc0, ha_tw, hb_tw, ?_⟩
  constructor
  · rintro ⟨u, h4, h6⟩
    refine ⟨(u : F), ?_⟩
    simp only [c]
    rw [← h4, ← h6]
    field_simp [u.ne_zero, ha1, hb1]
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact hc0 hu
    refine ⟨Units.mk0 u hu0, ?_, ?_⟩
    · change u ^ 4 * a1 = a2
      rw [ha_tw, hu]; ring
    · change u ^ 6 * b1 = b2
      rw [hb_tw, hu]; ring

omit [DecidableEq F] in
/-- Over an algebraically closed field, every element has an `n`-th root for `n > 0`. -/
lemma exists_pow_eq_of_isAlgClosed [IsAlgClosed F] {n : ℕ} (hn : 0 < n) (c : F) :
    ∃ u : F, u ^ n = c := by
  let p : Polynomial F := Polynomial.X ^ n - Polynomial.C c
  have hdeg : p.degree ≠ 0 := by
    have h1 : (Polynomial.X ^ n : Polynomial F).degree = (n : WithBot ℕ) :=
      Polynomial.degree_X_pow n
    have hlt : (Polynomial.C c : Polynomial F).degree < (Polynomial.X ^ n : Polynomial F).degree := by
      rw [h1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hn)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, h1]
    exact ne_of_gt (WithBot.coe_pos.mpr hn)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨u, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hu
  exact hu

/-- Complete `IsAlgClosed` `j`-invariant classification theorem:
over any algebraically closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`,
two nonsingular short Weierstrass curves with the same `j`-invariant have explicitly
isomorphic Mathlib `WeierstrassCurve.Affine.Point` groups. -/
theorem isAlgClosed_iso_of_j_eq [IsAlgClosed F] {a1 b1 a2 b2 : F}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hD1 : 4 * a1 ^ 3 + 27 * b1 ^ 2 ≠ 0) (hD2 : 4 * a2 ^ 3 + 27 * b2 ^ 2 ≠ 0)
    (hj : shortJ a1 b1 = shortJ a2 b2) :
    Nonempty ((shortW a1 b1).Point ≃+ (shortW a2 b2).Point) := by
  by_cases ha1 : a1 = 0
  · obtain ⟨ha2, hb1, hb2, hiff⟩ := twist_sextic_classification h2 h3 hD1 hD2 hj ha1
    obtain ⟨u, hu6⟩ := exists_pow_eq_of_isAlgClosed (n := 6) (by norm_num) (b2 / b1)
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0] at hu6
      exact div_ne_zero hb2 hb1 (by linear_combination -hu6)
    obtain ⟨u', ha', hb'⟩ := hiff.mpr ⟨Units.mk0 u hu0, hu6⟩
    exact ⟨scaleEquivOfEq u' ha' hb'⟩
  · by_cases hb1 : b1 = 0
    · obtain ⟨hb2, _, ha2, hiff⟩ := twist_quartic_classification h2 h3 hD1 hD2 hj hb1
      obtain ⟨u, hu4⟩ := exists_pow_eq_of_isAlgClosed (n := 4) (by norm_num) (a2 / a1)
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0] at hu4
        exact div_ne_zero ha2 ha1 (by linear_combination -hu4)
      obtain ⟨u', ha', hb'⟩ := hiff.mpr ⟨Units.mk0 u hu0, hu4⟩
      exact ⟨scaleEquivOfEq u' ha' hb'⟩
    · obtain ⟨_, _, _, _, _, hiff⟩ := twist_quadratic_classification h2 h3 hD1 hD2 hj ha1 hb1
      obtain ⟨u, hu2⟩ := exists_pow_eq_of_isAlgClosed (n := 2) (by norm_num) ((a1 * b2) / (a2 * b1))
      have hsq : IsSquare ((a1 * b2) / (a2 * b1)) := ⟨u, by linear_combination -hu2⟩
      obtain ⟨u', ha', hb'⟩ := hiff.mpr hsq
      exact ⟨scaleEquivOfEq u' ha' hb'⟩

end TwistAndIsAlgClosedClassification

end JInvariantClassification
