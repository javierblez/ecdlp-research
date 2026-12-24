import Mathlib

/-!
# T-7846: Hessian Elliptic Curve `H_d : X³ + Y³ + Z³ = 3dXYZ` (`d³ ≠ 1`),
# Sylvester Chord-Tangent Group Law, Order-3 Subgroup at Infinity & Weierstrass `AddEquiv`

Over any field `F` with `char F ≠ 2, 3` (`(2 : F) ≠ 0`, `(3 : F) ≠ 0`) and `d³ ≠ 1`:
1. Defines the projective Hessian curve `HessianPoint d` (`X³ + Y³ + Z³ = 3*d*X*Y*Z`)
   as a projective quotient with neutral element `O = [1 : -1 : 0]` and negation
   `[X : Y : Z] ↦ [Y : X : Z]`.
2. Defines the Mathlib short Weierstrass curve
   `W_d : Y² = X³ - 27*d*(d³ + 8)*X + 54*(d⁶ - 20*d³ - 8)` and proves exact
   discriminant `Δ(W_d) = 80621568 * (d³ - 1)³` (`Δ ≠ 0 ↔ d³ ≠ 1`) and
   `j`-invariant `c₄³ / Δ = 27*d³*(d³ + 8)³ / (d³ - 1)³`.
3. Constructs explicit total inverse birational maps `toWeierstrass` and
   `ofWeierstrass`, equips `HessianCurvePt cfg` with an `AddCommGroup` instance
   and explicit `AddEquiv` `hessianAddEquiv : HessianCurvePt cfg ≃+ (hessianWeierstrass cfg.d).toAffine.Point`,
   and proves exact agreement with both the Sylvester / Joye–Quisquater addition
   formula and the Joye–Quisquater doubling formula on generic points.
4. Proves that the points at infinity (`Z = 0`) form an `AddSubgroup` of
   `HessianCurvePt cfg` killed by `3` (cyclic of exact order `3` whenever `F`
   contains a primitive cube root of unity `ω` with `ω² + ω + 1 = 0`), mapping
   to exact 3-torsion points `(-9*d², ±12*(d³ - 1)*(ω² - ω))` on `W_d`.
-/

namespace HessianCurve

open WeierstrassCurve WeierstrassCurve.Affine

section WeierstrassModel

variable {F : Type*} [Field F]

/-- The Mathlib short Weierstrass curve associated to the Hessian curve `H_d`:
`W_d : Y² = X³ - 27*d*(d³ + 8)*X + 54*(d⁶ - 20*d³ - 8)`. -/
def hessianWeierstrass (d : F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -27 * d * (d ^ 3 + 8)
  a₆ := 54 * (d ^ 6 - 20 * d ^ 3 - 8)

/-- Exact discriminant formula: `Δ(W_d) = 80621568 * (d³ - 1)³`. -/
theorem hessianWeierstrass_disc (d : F) :
    (hessianWeierstrass d).Δ = 80621568 * (d ^ 3 - 1) ^ 3 := by
  simp [hessianWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Exact `c₄` invariant: `c₄(W_d) = 1296 * d * (d³ + 8)`. -/
theorem hessianWeierstrass_c4 (d : F) :
    (hessianWeierstrass d).c₄ = 1296 * d * (d ^ 3 + 8) := by
  simp [hessianWeierstrass, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- Smoothness iff: for `char F ≠ 2, 3`, `Δ(W_d) ≠ 0 ↔ d³ ≠ 1`. -/
theorem hessianWeierstrass_disc_ne_zero_iff (d : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (hessianWeierstrass d).Δ ≠ 0 ↔ d ^ 3 ≠ 1 := by
  rw [hessianWeierstrass_disc]
  have hconst : (80621568 : F) ≠ 0 := by
    have hfac : (80621568 : F) = 2 ^ 12 * 3 ^ 9 := by norm_num
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 12 h2) (pow_ne_zero 9 h3)
  rw [mul_ne_zero_iff, pow_ne_zero_iff (by decide : 3 ≠ 0), sub_ne_zero]
  simp [hconst]

/-- Exact `j`-invariant formula: `c₄(W_d)³ / Δ(W_d) = 27 * d³ * (d³ + 8)³ / (d³ - 1)³`. -/
theorem hessianWeierstrass_j_invariant (d : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : d ^ 3 ≠ 1) :
    (hessianWeierstrass d).c₄ ^ 3 / (hessianWeierstrass d).Δ =
      27 * d ^ 3 * (d ^ 3 + 8) ^ 3 / (d ^ 3 - 1) ^ 3 := by
  rw [hessianWeierstrass_c4, hessianWeierstrass_disc]
  have hdsub : d ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hd
  have hconst : (80621568 : F) ≠ 0 := by
    have hfac : (80621568 : F) = 2 ^ 12 * 3 ^ 9 := by norm_num
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 12 h2) (pow_ne_zero 9 h3)
  field_simp [hdsub, hconst]
  ring

/-- Every affine solution `(u, v)` of `W_d` is nonsingular when `char F ≠ 2, 3` and `d³ ≠ 1`. -/
theorem hessianWeierstrass_nonsingular (d u v : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : d ^ 3 ≠ 1)
    (heq : v ^ 2 = u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) :
    (hessianWeierstrass d).toAffine.Nonsingular u v := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp [hessianWeierstrass]
    linear_combination heq
  · by_contra hsing
    push_neg at hsing
    rcases hsing with ⟨hx, hy⟩
    simp [hessianWeierstrass, h2] at hx hy
    have h2v : (2 : F) * v = 0 := by linear_combination hy
    have hv0 : v = 0 := (mul_eq_zero.mp h2v).resolve_left h2
    have hf0 : u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8) = 0 := by
      rw [hv0] at heq; linear_combination -heq
    have hfp0 : 3 * u ^ 2 - 27 * d * (d ^ 3 + 8) = 0 := by linear_combination -hx
    have hA_eq : -27 * d * (d ^ 3 + 8) = -(3 * u ^ 2) := by linear_combination hfp0
    have hres : (2 ^ 8 * 3 ^ 9 : F) * (d ^ 3 - 1) ^ 3 = 0 := by
      have hdisc_zero :
          4 * (-27 * d * (d ^ 3 + 8)) ^ 3 + 27 * (54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 2 = 0 := by
        have hB : 54 * (d ^ 6 - 20 * d ^ 3 - 8) = 2 * u ^ 3 := by
          linear_combination hf0 - u * hfp0
        calc
          4 * (-27 * d * (d ^ 3 + 8)) ^ 3 + 27 * (54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 2
              = 4 * (-(3 * u ^ 2)) ^ 3 + 27 * (2 * u ^ 3) ^ 2 := by rw [hA_eq, hB]
          _ = 0 := by ring
      linear_combination -hdisc_zero
    have hconst : (2 ^ 8 * 3 ^ 9 : F) ≠ 0 := mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 9 h3)
    have hd3 : (d ^ 3 - 1) ^ 3 = 0 := (mul_eq_zero.mp hres).resolve_left hconst
    exact hd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hd3))

end WeierstrassModel

section HessianProjective

variable {F : Type*} [Field F]

/-- Raw projective points `(X, Y, Z) ≠ (0, 0, 0)` on `H_d : X³ + Y³ + Z³ = 3*d*X*Y*Z`. -/
structure HessianRaw (d : F) where
  X : F
  Y : F
  Z : F
  ne_zero : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0
  on_curve : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z

/-- Projective scaling equivalence on `HessianRaw d`. -/
def hessianRel (d : F) (p q : HessianRaw d) : Prop :=
  ∃ c : F, c ≠ 0 ∧ q.X = c * p.X ∧ q.Y = c * p.Y ∧ q.Z = c * p.Z

lemma hessianRel_equiv (d : F) : Equivalence (hessianRel d) where
  refl p := ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  symm := by
    rintro p q ⟨c, hc, hX, hY, hZ⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_, ?_, ?_⟩
    · rw [hX, inv_mul_cancel_left₀ hc]
    · rw [hY, inv_mul_cancel_left₀ hc]
    · rw [hZ, inv_mul_cancel_left₀ hc]
  trans := by
    rintro p q r ⟨c₁, hc₁, hX₁, hY₁, hZ₁⟩ ⟨c₂, hc₂, hX₂, hY₂, hZ₂⟩
    refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, ?_, ?_, ?_⟩
    · rw [hX₂, hX₁, mul_assoc]
    · rw [hY₂, hY₁, mul_assoc]
    · rw [hZ₂, hZ₁, mul_assoc]

/-- Setoid for projective points on the Hessian curve `H_d`. -/
def hessianSetoid (d : F) : Setoid (HessianRaw d) :=
  ⟨hessianRel d, hessianRel_equiv d⟩

/-- Projective points `[X : Y : Z]` on the Hessian curve `H_d : X³ + Y³ + Z³ = 3*d*X*Y*Z`. -/
def HessianPoint (d : F) : Type _ :=
  Quotient (hessianSetoid d)

/-- Constructor `mk [X : Y : Z]` for a projective point on `H_d`. -/
def HessianPoint.mk {d : F} (p : HessianRaw d) : HessianPoint d :=
  Quotient.mk (hessianSetoid d) p

/-- Neutral element `O = [1 : -1 : 0]` on `H_d`. -/
def hessianZero (d : F) : HessianPoint d :=
  HessianPoint.mk ⟨1, -1, 0, Or.inl one_ne_zero, by ring⟩

/-- Negation on `H_d`: `[X : Y : Z] ↦ [Y : X : Z]`. -/
def hessianNeg (d : F) : HessianPoint d → HessianPoint d :=
  Quotient.lift
    (fun p => HessianPoint.mk ⟨p.Y, p.X, p.Z,
      by rcases p.ne_zero with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
      by linear_combination p.on_curve⟩)
    (by
      rintro p q ⟨c, hc, hX, hY, hZ⟩
      apply Quotient.sound
      exact ⟨c, hc, hY, hX, hZ⟩)

private lemma hessianNeg_mk (d : F) (p : HessianRaw d) :
    hessianNeg d (HessianPoint.mk p) =
      HessianPoint.mk ⟨p.Y, p.X, p.Z,
        by rcases p.ne_zero with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
        by linear_combination p.on_curve⟩ := rfl

/-- Exact characterization of the denominator `X + Y + d*Z = 0` on `H_d`:
for `char F ≠ 2` and `d³ ≠ 1`, `X + Y + d*Z = 0 ↔ [X : Y : Z] = [1 : -1 : 0]`. -/
theorem hessian_denom_zero_iff (d : F) (h2 : (2 : F) ≠ 0) (hd : d ^ 3 ≠ 1)
    (p : HessianRaw d) :
    p.X + p.Y + d * p.Z = 0 ↔ HessianPoint.mk p = hessianZero d := by
  constructor
  · intro hden
    have hid : 4 * (d ^ 3 - 1) * p.Z ^ 3 = 0 := by
      linear_combination
        (3 * (p.X - p.Y) ^ 2 + (p.X + p.Y - 2 * d * p.Z) ^ 2) * hden - 4 * p.on_curve
    have h4ne : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 h2
    have hZ0 : p.Z = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hid).resolve_left (mul_ne_zero h4ne (sub_ne_zero.mpr hd)))
    have hYeq : p.Y = -p.X := by rw [hZ0] at hden; linear_combination hden
    have hXne : p.X ≠ 0 := by
      intro hX0
      rcases p.ne_zero with h | h | h
      · exact h hX0
      · rw [hYeq, hX0, neg_zero] at h; exact h rfl
      · exact h hZ0
    apply Quotient.sound
    exact ⟨p.X⁻¹, inv_ne_zero hXne, by field_simp [hXne],
      by rw [hYeq]; field_simp [hXne], by rw [hZ0, mul_zero]⟩
  · intro heq
    have hrel : hessianRel d p ⟨1, -1, 0, Or.inl one_ne_zero, by ring⟩ :=
      Quotient.exact heq
    rcases hrel with ⟨c, hc, hX, hY, hZ⟩
    have hZ0 : p.Z = 0 := (mul_eq_zero.mp hZ.symm).resolve_left hc
    have hsum : c * (p.X + p.Y) = 0 := by
      calc c * (p.X + p.Y) = c * p.X + c * p.Y := by ring
        _ = 1 + (-1) := by rw [← hX, ← hY]
        _ = 0 := by ring
    have hXY0 : p.X + p.Y = 0 := (mul_eq_zero.mp hsum).resolve_left hc
    rw [hZ0, mul_zero, add_zero]
    exact hXY0

/-- Algebraic curve-equation identity for the birational map `Φ : H_d → W_d`. -/
lemma phi_on_weierstrass (d X Y Z : F)
    (hcurve : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z)
    (hden : X + Y + d * Z ≠ 0) :
    let u := 12 * (d ^ 3 - 1) * Z / (X + Y + d * Z) - 9 * d ^ 2
    let v := 36 * (d ^ 3 - 1) * (X - Y) / (X + Y + d * Z)
    v ^ 2 = u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8) := by
  dsimp only
  generalize hD : X + Y + d * Z = D at hden ⊢
  field_simp [hden]
  rw [← hD]
  linear_combination 1728 * (d ^ 3 - 1) ^ 2 * hcurve

/-- Forward birational map `Φ : HessianPoint d → (hessianWeierstrass d).toAffine.Point`. -/
def toWeierstrass [DecidableEq F] (d : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : d ^ 3 ≠ 1) : HessianPoint d → (hessianWeierstrass d).toAffine.Point :=
  Quotient.lift
    (fun p =>
      if hden : p.X + p.Y + d * p.Z = 0 then
        0
      else
        Point.some
          (12 * (d ^ 3 - 1) * p.Z / (p.X + p.Y + d * p.Z) - 9 * d ^ 2)
          (36 * (d ^ 3 - 1) * (p.X - p.Y) / (p.X + p.Y + d * p.Z))
          (hessianWeierstrass_nonsingular d _ _ h2 h3 hd
            (phi_on_weierstrass d p.X p.Y p.Z p.on_curve hden)))
    (by
      rintro p q ⟨c, hc, hX, hY, hZ⟩
      have hden_eq : q.X + q.Y + d * q.Z = c * (p.X + p.Y + d * p.Z) := by
        rw [hX, hY, hZ]; ring
      by_cases hp : p.X + p.Y + d * p.Z = 0
      · have hq : q.X + q.Y + d * q.Z = 0 := by rw [hden_eq, hp, mul_zero]
        simp [hp, hq]
      · have hq : q.X + q.Y + d * q.Z ≠ 0 := by rw [hden_eq]; exact mul_ne_zero hc hp
        simp only [dif_neg hp, dif_neg hq, Point.some.injEq]
        rw [hX, hY, hZ, show c * p.X + c * p.Y + d * (c * p.Z) = c * (p.X + p.Y + d * p.Z) by ring]
        constructor <;> field_simp [hc, hp])

private lemma toWeierstrass_mk [DecidableEq F] (d : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : d ^ 3 ≠ 1) (p : HessianRaw d) :
    toWeierstrass d h2 h3 hd (HessianPoint.mk p) =
      if hden : p.X + p.Y + d * p.Z = 0 then
        0
      else
        Point.some
          (12 * (d ^ 3 - 1) * p.Z / (p.X + p.Y + d * p.Z) - 9 * d ^ 2)
          (36 * (d ^ 3 - 1) * (p.X - p.Y) / (p.X + p.Y + d * p.Z))
          (hessianWeierstrass_nonsingular d _ _ h2 h3 hd
            (phi_on_weierstrass d p.X p.Y p.Z p.on_curve hden)) := rfl

/-- Algebraic curve-equation identity for the inverse birational map `Ψ : W_d → H_d`. -/
lemma psi_on_hessian (d u v : F)
    (heq : v ^ 2 = u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) :
    let X := 36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) + v
    let Y := 36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) - v
    let Z := 6 * (u + 9 * d ^ 2)
    X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z := by
  dsimp only
  linear_combination 216 * (d ^ 3 - 1) * heq

/-- Nonzero witness for `Ψ(u, v)`: `X + Y + d*Z = 72*(d³ - 1) ≠ 0`. -/
lemma psi_ne_zero (d u v : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : d ^ 3 ≠ 1) :
    let X := 36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) + v
    let Y := 36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) - v
    let Z := 6 * (u + 9 * d ^ 2)
    X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by
  dsimp only
  by_contra hall
  push_neg at hall
  rcases hall with ⟨hX, hY, hZ⟩
  have hsum : (36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) + v) +
      (36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) - v) + d * (6 * (u + 9 * d ^ 2)) =
      72 * (d ^ 3 - 1) := by ring
  rw [hX, hY, hZ, mul_zero, add_zero, add_zero] at hsum
  have h72 : (72 : F) ≠ 0 := by
    have : (72 : F) = 2 ^ 3 * 3 ^ 2 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 h3)
  exact mul_ne_zero h72 (sub_ne_zero.mpr hd) hsum.symm

/-- Inverse birational map `Ψ : (hessianWeierstrass d).toAffine.Point → HessianPoint d`. -/
def ofWeierstrass (d : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : d ^ 3 ≠ 1) :
    (hessianWeierstrass d).toAffine.Point → HessianPoint d
  | Point.zero => hessianZero d
  | Point.some u v hns =>
      HessianPoint.mk
        ⟨36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) + v,
         36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) - v,
         6 * (u + 9 * d ^ 2),
         psi_ne_zero d u v h2 h3 hd,
         psi_on_hessian d u v (by
           have heq := hns.1
           rw [WeierstrassCurve.Affine.equation_iff] at heq
           simp [hessianWeierstrass] at heq
           linear_combination heq)⟩

/-- `Ψ ∘ Φ = id` on `HessianPoint d`. -/
theorem ofWeierstrass_toWeierstrass [DecidableEq F] (d : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : d ^ 3 ≠ 1) (P : HessianPoint d) :
    ofWeierstrass d h2 h3 hd (toWeierstrass d h2 h3 hd P) = P := by
  refine Quotient.inductionOn P (fun p => ?_)
  change ofWeierstrass d h2 h3 hd (toWeierstrass d h2 h3 hd (HessianPoint.mk p)) = HessianPoint.mk p
  rw [toWeierstrass_mk]
  by_cases hden : p.X + p.Y + d * p.Z = 0
  · rw [dif_pos hden]
    change hessianZero d = HessianPoint.mk p
    exact ((hessian_denom_zero_iff d h2 hd p).mp hden).symm
  · rw [dif_neg hden]
    dsimp only [ofWeierstrass, HessianPoint.mk]
    apply Quotient.sound
    have h72 : (72 : F) ≠ 0 := by
      have : (72 : F) = 2 ^ 3 * 3 ^ 2 := by norm_num
      rw [this]; exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 h3)
    have hdsub : d ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hd
    have h72d : 72 * (d ^ 3 - 1) ≠ 0 := mul_ne_zero h72 hdsub
    have hc : (p.X + p.Y + d * p.Z) / (72 * (d ^ 3 - 1)) ≠ 0 :=
      div_ne_zero hden h72d
    refine ⟨(p.X + p.Y + d * p.Z) / (72 * (d ^ 3 - 1)), hc, ?_, ?_, ?_⟩
    · dsimp only
      field_simp [hden, h72, hdsub, h72d]
      ring
    · dsimp only
      field_simp [hden, h72, hdsub, h72d]
      ring
    · dsimp only
      generalize p.X + p.Y + d * p.Z = D at hden ⊢
      field_simp [hden, h72, hdsub, h72d]
      ring

/-- `Φ ∘ Ψ = id` on `(hessianWeierstrass d).toAffine.Point`. -/
theorem toWeierstrass_ofWeierstrass [DecidableEq F] (d : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : d ^ 3 ≠ 1)
    (Q : (hessianWeierstrass d).toAffine.Point) :
    toWeierstrass d h2 h3 hd (ofWeierstrass d h2 h3 hd Q) = Q := by
  cases Q with
  | zero =>
      change toWeierstrass d h2 h3 hd (hessianZero d) = 0
      unfold hessianZero
      rw [toWeierstrass_mk]
      have h0 : (1 : F) + (-1) + d * 0 = 0 := by ring
      rw [dif_pos h0]
  | some u v hns =>
      dsimp only [ofWeierstrass]
      rw [toWeierstrass_mk]
      have h72 : (72 : F) ≠ 0 := by
        have : (72 : F) = 2 ^ 3 * 3 ^ 2 := by norm_num
        rw [this]; exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 h3)
      have hden_eq : (36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) + v) +
          (36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) - v) + d * (6 * (u + 9 * d ^ 2)) =
          72 * (d ^ 3 - 1) := by ring
      have hden : (36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) + v) +
          (36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) - v) + d * (6 * (u + 9 * d ^ 2)) ≠ 0 := by
        rw [hden_eq]; exact mul_ne_zero h72 (sub_ne_zero.mpr hd)
      rw [dif_neg hden, Point.some.injEq]
      rw [hden_eq]
      constructor <;> (field_simp [h72, sub_ne_zero.mpr hd]; ring)

/-- Explicit bijection `HessianPoint d ≃ (hessianWeierstrass d).toAffine.Point`. -/
def hessianEquiv [DecidableEq F] (d : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : d ^ 3 ≠ 1) :
    HessianPoint d ≃ (hessianWeierstrass d).toAffine.Point where
  toFun := toWeierstrass d h2 h3 hd
  invFun := ofWeierstrass d h2 h3 hd
  left_inv := ofWeierstrass_toWeierstrass d h2 h3 hd
  right_inv := toWeierstrass_ofWeierstrass d h2 h3 hd

/-- `Φ(O) = 0`. -/
theorem toWeierstrass_zero [DecidableEq F] (d : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : d ^ 3 ≠ 1) :
    toWeierstrass d h2 h3 hd (hessianZero d) = 0 := by
  unfold hessianZero
  rw [toWeierstrass_mk]
  have h0 : (1 : F) + (-1) + d * 0 = 0 := by ring
  rw [dif_pos h0]

/-- `Φ([Y : X : Z]) = -Φ([X : Y : Z])`. -/
theorem toWeierstrass_neg [DecidableEq F] (d : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : d ^ 3 ≠ 1) (P : HessianPoint d) :
    toWeierstrass d h2 h3 hd (hessianNeg d P) = -(toWeierstrass d h2 h3 hd P) := by
  refine Quotient.inductionOn P (fun p => ?_)
  change toWeierstrass d h2 h3 hd (hessianNeg d (HessianPoint.mk p)) =
    -(toWeierstrass d h2 h3 hd (HessianPoint.mk p))
  rw [hessianNeg_mk, toWeierstrass_mk, toWeierstrass_mk]
  have hden_comm : p.Y + p.X + d * p.Z = p.X + p.Y + d * p.Z := by ring
  by_cases hp : p.X + p.Y + d * p.Z = 0
  · have hq : p.Y + p.X + d * p.Z = 0 := by rw [hden_comm]; exact hp
    rw [dif_pos hq, dif_pos hp, neg_zero]
  · have hq : p.Y + p.X + d * p.Z ≠ 0 := by rw [hden_comm]; exact hp
    rw [dif_neg hq, dif_neg hp, Point.neg_some, Point.some.injEq]
    rw [hden_comm]
    constructor
    · rfl
    · simp [hessianWeierstrass, WeierstrassCurve.Affine.negY]
      ring

end HessianProjective

section GroupStructureAndSylvester

variable {F : Type*} [Field F]

/-- Bundled Hessian parameters `(d, char ≠ 2, 3, d³ ≠ 1)` enabling canonical `AddCommGroup`. -/
structure HessianParams (F : Type*) [Field F] where
  d : F
  h2 : (2 : F) ≠ 0
  h3 : (3 : F) ≠ 0
  hd : d ^ 3 ≠ 1

/-- Projective points on `H_{cfg.d}` equipped with canonical `AddCommGroup` structure. -/
def HessianCurvePt (cfg : HessianParams F) : Type _ := HessianPoint cfg.d

/-- Point constructor into `HessianCurvePt cfg`. -/
def HessianCurvePt.mk {cfg : HessianParams F} (p : HessianRaw cfg.d) : HessianCurvePt cfg :=
  HessianPoint.mk p

/-- Underlying bijection from `HessianCurvePt cfg` to `W_d.toAffine.Point`. -/
def toWeierstrassEquiv [DecidableEq F] (cfg : HessianParams F) :
    HessianCurvePt cfg ≃ (hessianWeierstrass cfg.d).toAffine.Point :=
  hessianEquiv cfg.d cfg.h2 cfg.h3 cfg.hd

instance (cfg : HessianParams F) : Zero (HessianCurvePt cfg) := ⟨hessianZero cfg.d⟩
instance (cfg : HessianParams F) : Neg (HessianCurvePt cfg) := ⟨hessianNeg cfg.d⟩
instance [DecidableEq F] (cfg : HessianParams F) : Add (HessianCurvePt cfg) :=
  ⟨fun P Q => (toWeierstrassEquiv cfg).symm
    ((toWeierstrassEquiv cfg) P + (toWeierstrassEquiv cfg) Q)⟩

instance [DecidableEq F] (cfg : HessianParams F) : AddCommGroup (HessianCurvePt cfg) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := fun a b c => by
    change (toWeierstrassEquiv cfg).symm
      ((toWeierstrassEquiv cfg) ((toWeierstrassEquiv cfg).symm
        ((toWeierstrassEquiv cfg) a + (toWeierstrassEquiv cfg) b)) + (toWeierstrassEquiv cfg) c) =
      (toWeierstrassEquiv cfg).symm
        ((toWeierstrassEquiv cfg) a + (toWeierstrassEquiv cfg) ((toWeierstrassEquiv cfg).symm
          ((toWeierstrassEquiv cfg) b + (toWeierstrassEquiv cfg) c)))
    simp [add_assoc]
  zero_add := fun a => by
    change (toWeierstrassEquiv cfg).symm
      (toWeierstrass cfg.d cfg.h2 cfg.h3 cfg.hd (hessianZero cfg.d) +
        (toWeierstrassEquiv cfg) a) = a
    rw [toWeierstrass_zero, zero_add, Equiv.symm_apply_apply]
  add_zero := fun a => by
    change (toWeierstrassEquiv cfg).symm
      ((toWeierstrassEquiv cfg) a +
        toWeierstrass cfg.d cfg.h2 cfg.h3 cfg.hd (hessianZero cfg.d)) = a
    rw [toWeierstrass_zero, add_zero, Equiv.symm_apply_apply]
  neg_add_cancel := fun a => by
    change (toWeierstrassEquiv cfg).symm
      (toWeierstrass cfg.d cfg.h2 cfg.h3 cfg.hd (hessianNeg cfg.d a) +
        toWeierstrass cfg.d cfg.h2 cfg.h3 cfg.hd a) = hessianZero cfg.d
    rw [toWeierstrass_neg cfg.d cfg.h2 cfg.h3 cfg.hd a, neg_add_cancel]
    change ofWeierstrass cfg.d cfg.h2 cfg.h3 cfg.hd Point.zero = hessianZero cfg.d
    rfl
  add_comm := fun a b => by
    change (toWeierstrassEquiv cfg).symm ((toWeierstrassEquiv cfg) a + (toWeierstrassEquiv cfg) b) =
      (toWeierstrassEquiv cfg).symm ((toWeierstrassEquiv cfg) b + (toWeierstrassEquiv cfg) a)
    rw [add_comm]

/-- Explicit `AddEquiv` `H_d ≃+ W_d.toAffine.Point` realized by the birational maps `Φ` and `Ψ`. -/
def hessianAddEquiv [DecidableEq F] (cfg : HessianParams F) :
    HessianCurvePt cfg ≃+ (hessianWeierstrass cfg.d).toAffine.Point where
  toEquiv := toWeierstrassEquiv cfg
  map_add' := fun P Q => by
    change (toWeierstrassEquiv cfg)
      ((toWeierstrassEquiv cfg).symm ((toWeierstrassEquiv cfg) P + (toWeierstrassEquiv cfg) Q)) = _
    simp

/-- Sylvester / Joye–Quisquater Hessian addition preserves the curve equation
`X₃³ + Y₃³ + Z₃³ = 3*d*X₃*Y₃*Z₃` for all points `(X₁, Y₁, Z₁)` and `(X₂, Y₂, Z₂)` on `H_d`. -/
theorem sylvester_add_on_curve (d X₁ Y₁ Z₁ X₂ Y₂ Z₂ : F)
    (h1 : X₁ ^ 3 + Y₁ ^ 3 + Z₁ ^ 3 = 3 * d * X₁ * Y₁ * Z₁)
    (h2 : X₂ ^ 3 + Y₂ ^ 3 + Z₂ ^ 3 = 3 * d * X₂ * Y₂ * Z₂) :
    let X₃ := Y₁ ^ 2 * X₂ * Z₂ - Y₂ ^ 2 * X₁ * Z₁
    let Y₃ := X₁ ^ 2 * Y₂ * Z₂ - X₂ ^ 2 * Y₁ * Z₁
    let Z₃ := Z₁ ^ 2 * X₂ * Y₂ - Z₂ ^ 2 * X₁ * Y₁
    X₃ ^ 3 + Y₃ ^ 3 + Z₃ ^ 3 = 3 * d * X₃ * Y₃ * Z₃ := by
  dsimp only
  linear_combination
    (X₂ ^ 3 * Y₂ ^ 3 * Z₁ ^ 3 + X₂ ^ 3 * Z₂ ^ 3 * Y₁ ^ 3 + Y₂ ^ 3 * Z₂ ^ 3 * X₁ ^ 3 -
      3 * X₁ * Y₁ * Z₁ * X₂ ^ 2 * Y₂ ^ 2 * Z₂ ^ 2) * h1 -
    (X₁ ^ 3 * Y₁ ^ 3 * Z₂ ^ 3 + X₁ ^ 3 * Z₁ ^ 3 * Y₂ ^ 3 + Y₁ ^ 3 * Z₁ ^ 3 * X₂ ^ 3 -
      3 * X₂ * Y₂ * Z₂ * X₁ ^ 2 * Y₁ ^ 2 * Z₁ ^ 2) * h2

/-- Joye–Quisquater Hessian doubling preserves the curve equation
`X₂³ + Y₂³ + Z₂³ = 3*d*X₂*Y₂*Z₂`. -/
theorem jq_dbl_on_curve (d X Y Z : F)
    (hcurve : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z) :
    let X₂ := Y * (Z ^ 3 - X ^ 3)
    let Y₂ := X * (Y ^ 3 - Z ^ 3)
    let Z₂ := Z * (X ^ 3 - Y ^ 3)
    X₂ ^ 3 + Y₂ ^ 3 + Z₂ ^ 3 = 3 * d * X₂ * Y₂ * Z₂ := by
  dsimp only
  linear_combination (Z ^ 3 - X ^ 3) * (Y ^ 3 - Z ^ 3) * (X ^ 3 - Y ^ 3) * hcurve

/-- **Exact agreement of Joye–Quisquater doubling with the Weierstrass chord-tangent group law**:
for any affine Weierstrass point `Q = (u, v)` with `v ≠ 0`, `2 • Ψ(Q)` in `HessianCurvePt cfg`
equals the Joye–Quisquater doubling of `Ψ(Q)`. -/
theorem hessian_dbl_eq_jq [DecidableEq F] (cfg : HessianParams F)
    (u v : F) (hns : (hessianWeierstrass cfg.d).toAffine.Nonsingular u v)
    (hv : v ≠ 0) :
    let d := cfg.d
    let X := 36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) + v
    let Y := 36 * (d ^ 3 - 1) - 3 * d * (u + 9 * d ^ 2) - v
    let Z := 6 * (u + 9 * d ^ 2)
    let X₂ := Y * (Z ^ 3 - X ^ 3)
    let Y₂ := X * (Y ^ 3 - Z ^ 3)
    let Z₂ := Z * (X ^ 3 - Y ^ 3)
    (hden₂ : X₂ + Y₂ + d * Z₂ ≠ 0) →
    (2 : ℕ) • (hessianAddEquiv cfg).symm (Point.some u v hns) =
      HessianCurvePt.mk ⟨X₂, Y₂, Z₂,
        by
          by_contra hall; push_neg at hall
          rcases hall with ⟨hX, hY, hZ⟩
          apply hden₂; rw [hX, hY, hZ]; ring,
        jq_dbl_on_curve d X Y Z (psi_on_hessian d u v (by
          have heq := hns.1
          rw [WeierstrassCurve.Affine.equation_iff] at heq
          simp [hessianWeierstrass] at heq
          linear_combination heq))⟩ := by
  intro d X Y Z X₂ Y₂ Z₂ hden₂
  apply (hessianAddEquiv cfg).injective
  rw [map_nsmul, AddEquiv.apply_symm_apply, two_nsmul]
  have hny : v ≠ (hessianWeierstrass d).toAffine.negY u v := by
    simp [hessianWeierstrass, WeierstrassCurve.Affine.negY]
    intro hneg
    exact mul_ne_zero cfg.h2 hv (by linear_combination hneg)
  rw [Point.add_of_Y_ne hny]
  change Point.some _ _ _ = toWeierstrass d cfg.h2 cfg.h3 cfg.hd (HessianPoint.mk _)
  rw [toWeierstrass_mk, dif_neg hden₂, Point.some.injEq]
  have heq : v ^ 2 = u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8) := by
    have h := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at h
    simp [hessianWeierstrass] at h
    linear_combination h
  have hv3 : v ^ 3 = v * (u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) := by
    calc v ^ 3 = v * v ^ 2 := by ring
      _ = _ := by rw [heq]
  have hv4 : v ^ 4 = (u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 2 := by
    calc v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = _ := by rw [heq]
  have hv5 : v ^ 5 = v * (u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 2 := by
    calc v ^ 5 = v * v ^ 4 := by ring
      _ = _ := by rw [hv4]
  have hv6 : v ^ 6 = (u ^ 3 - 27 * d * (d ^ 3 + 8) * u + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 3 := by
    calc v ^ 6 = (v ^ 2) ^ 3 := by ring
      _ = _ := by rw [heq]
  have hslope : (hessianWeierstrass d).toAffine.slope u u v v =
      (3 * u ^ 2 - 27 * d * (d ^ 3 + 8)) / (2 * v) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
    simp [hessianWeierstrass]
    ring
  have hx_eq : (hessianWeierstrass d).toAffine.addX u u
      ((hessianWeierstrass d).toAffine.slope u u v v) =
      12 * (d ^ 3 - 1) * Z₂ / (X₂ + Y₂ + d * Z₂) - 9 * d ^ 2 := by
    rw [hslope]
    simp [hessianWeierstrass, WeierstrassCurve.Affine.addX]
    field_simp [cfg.h2, hv, hden₂]
    dsimp only [X₂, Y₂, Z₂, X, Y, Z]
    ring_nf
    simp only [hv5, hv3]
    ring
  refine ⟨hx_eq, ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, hx_eq, hslope]
  simp only [hessianWeierstrass, zero_mul, sub_zero]
  field_simp [cfg.h2, hv, hden₂]
  dsimp only [X₂, Y₂, Z₂, X, Y, Z]
  ring_nf
  simp only [hv5, hv3]
  ring

/-- **Exact agreement of Sylvester / Joye–Quisquater addition with the Weierstrass chord-tangent group law**:
for any two generic affine Weierstrass points `Q₁ = (u₁, v₁)` and `Q₂ = (u₂, v₂)` with `u₁ ≠ u₂`,
`Ψ(Q₁) + Ψ(Q₂)` in `HessianCurvePt cfg` equals the Sylvester addition of `Ψ(Q₁)` and `Ψ(Q₂)`. -/
theorem hessian_add_eq_sylvester [DecidableEq F] (cfg : HessianParams F)
    (u₁ v₁ u₂ v₂ : F)
    (hns₁ : (hessianWeierstrass cfg.d).toAffine.Nonsingular u₁ v₁)
    (hns₂ : (hessianWeierstrass cfg.d).toAffine.Nonsingular u₂ v₂)
    (hu : u₁ ≠ u₂) :
    let d := cfg.d
    let X₁ := 36 * (d ^ 3 - 1) - 3 * d * (u₁ + 9 * d ^ 2) + v₁
    let Y₁ := 36 * (d ^ 3 - 1) - 3 * d * (u₁ + 9 * d ^ 2) - v₁
    let Z₁ := 6 * (u₁ + 9 * d ^ 2)
    let X₂ := 36 * (d ^ 3 - 1) - 3 * d * (u₂ + 9 * d ^ 2) + v₂
    let Y₂ := 36 * (d ^ 3 - 1) - 3 * d * (u₂ + 9 * d ^ 2) - v₂
    let Z₂ := 6 * (u₂ + 9 * d ^ 2)
    let X₃ := Y₁ ^ 2 * X₂ * Z₂ - Y₂ ^ 2 * X₁ * Z₁
    let Y₃ := X₁ ^ 2 * Y₂ * Z₂ - X₂ ^ 2 * Y₁ * Z₁
    let Z₃ := Z₁ ^ 2 * X₂ * Y₂ - Z₂ ^ 2 * X₁ * Y₁
    (hden₃ : X₃ + Y₃ + d * Z₃ ≠ 0) →
    (hessianAddEquiv cfg).symm (Point.some u₁ v₁ hns₁) +
      (hessianAddEquiv cfg).symm (Point.some u₂ v₂ hns₂) =
      HessianCurvePt.mk ⟨X₃, Y₃, Z₃,
        by
          by_contra hall; push_neg at hall
          rcases hall with ⟨hX, hY, hZ⟩
          apply hden₃; rw [hX, hY, hZ]; ring,
        sylvester_add_on_curve d X₁ Y₁ Z₁ X₂ Y₂ Z₂
          (psi_on_hessian d u₁ v₁ (by
            have h := hns₁.1; rw [WeierstrassCurve.Affine.equation_iff] at h
            simp [hessianWeierstrass] at h; linear_combination h))
          (psi_on_hessian d u₂ v₂ (by
            have h := hns₂.1; rw [WeierstrassCurve.Affine.equation_iff] at h
            simp [hessianWeierstrass] at h; linear_combination h))⟩ := by
  intro d X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ hden₃
  apply (hessianAddEquiv cfg).injective
  rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, Point.add_of_X_ne hu]
  change Point.some _ _ _ = toWeierstrass d cfg.h2 cfg.h3 cfg.hd (HessianPoint.mk _)
  rw [toWeierstrass_mk, dif_neg hden₃, Point.some.injEq]
  have heq₁ : v₁ ^ 2 = u₁ ^ 3 - 27 * d * (d ^ 3 + 8) * u₁ + 54 * (d ^ 6 - 20 * d ^ 3 - 8) := by
    have h := hns₁.1; rw [WeierstrassCurve.Affine.equation_iff] at h
    simp [hessianWeierstrass] at h; linear_combination h
  have heq₂ : v₂ ^ 2 = u₂ ^ 3 - 27 * d * (d ^ 3 + 8) * u₂ + 54 * (d ^ 6 - 20 * d ^ 3 - 8) := by
    have h := hns₂.1; rw [WeierstrassCurve.Affine.equation_iff] at h
    simp [hessianWeierstrass] at h; linear_combination h
  have hv₁3 : v₁ ^ 3 = v₁ * (u₁ ^ 3 - 27 * d * (d ^ 3 + 8) * u₁ + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) := by
    calc v₁ ^ 3 = v₁ * v₁ ^ 2 := by ring
      _ = _ := by rw [heq₁]
  have hv₁4 : v₁ ^ 4 = (u₁ ^ 3 - 27 * d * (d ^ 3 + 8) * u₁ + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 2 := by
    calc v₁ ^ 4 = (v₁ ^ 2) ^ 2 := by ring
      _ = _ := by rw [heq₁]
  have hv₁5 : v₁ ^ 5 = v₁ * (u₁ ^ 3 - 27 * d * (d ^ 3 + 8) * u₁ + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 2 := by
    calc v₁ ^ 5 = v₁ * v₁ ^ 4 := by ring
      _ = _ := by rw [hv₁4]
  have hv₂3 : v₂ ^ 3 = v₂ * (u₂ ^ 3 - 27 * d * (d ^ 3 + 8) * u₂ + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) := by
    calc v₂ ^ 3 = v₂ * v₂ ^ 2 := by ring
      _ = _ := by rw [heq₂]
  have hv₂4 : v₂ ^ 4 = (u₂ ^ 3 - 27 * d * (d ^ 3 + 8) * u₂ + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 2 := by
    calc v₂ ^ 4 = (v₂ ^ 2) ^ 2 := by ring
      _ = _ := by rw [heq₂]
  have hv₂5 : v₂ ^ 5 = v₂ * (u₂ ^ 3 - 27 * d * (d ^ 3 + 8) * u₂ + 54 * (d ^ 6 - 20 * d ^ 3 - 8)) ^ 2 := by
    calc v₂ ^ 5 = v₂ * v₂ ^ 4 := by ring
      _ = _ := by rw [hv₂4]
  have hslope : (hessianWeierstrass d).toAffine.slope u₁ u₂ v₁ v₂ = (v₁ - v₂) / (u₁ - u₂) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hu]
  have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu
  have hx_eq : (hessianWeierstrass d).toAffine.addX u₁ u₂
      ((hessianWeierstrass d).toAffine.slope u₁ u₂ v₁ v₂) =
      12 * (d ^ 3 - 1) * Z₃ / (X₃ + Y₃ + d * Z₃) - 9 * d ^ 2 := by
    rw [hslope]
    simp [hessianWeierstrass, WeierstrassCurve.Affine.addX]
    field_simp [hsub, hden₃]
    dsimp only [X₃, Y₃, Z₃, X₁, Y₁, Z₁, X₂, Y₂, Z₂]
    ring_nf
    simp only [hv₁4, hv₁3, heq₁, hv₂4, hv₂3, heq₂]
    ring
  refine ⟨hx_eq, ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, hx_eq, hslope]
  simp only [hessianWeierstrass, zero_mul, sub_zero]
  field_simp [hsub, hden₃]
  dsimp only [X₃, Y₃, Z₃, X₁, Y₁, Z₁, X₂, Y₂, Z₂]
  ring

end GroupStructureAndSylvester

section InfinityThreeTorsion

variable {F : Type*} [Field F]

/-- Point at infinity `T(ω) = [-ω : 1 : 0]` on `H_d` for any cube root of unity `ω` (`ω³ = 1`). -/
def hessianInfPt (cfg : HessianParams F) (ω : F) (hω3 : ω ^ 3 = 1) : HessianCurvePt cfg :=
  HessianCurvePt.mk ⟨-ω, 1, 0, Or.inr (Or.inl one_ne_zero), by
    have : (-ω) ^ 3 + 1 ^ 3 + 0 ^ 3 = -(ω ^ 3) + 1 := by ring
    rw [this, hω3]; ring⟩

/-- Image of `T(ω) = [-ω : 1 : 0]` (with `ω² + ω + 1 = 0`) under `Φ : H_d → W_d`
has exact Weierstrass coordinates `(-9*d², 12*(d³ - 1)*(ω² - ω))`. -/
theorem hessianInfPt_toWeierstrass [DecidableEq F] (cfg : HessianParams F)
    (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    let hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    ∃ hns : (hessianWeierstrass cfg.d).toAffine.Nonsingular (-9 * cfg.d ^ 2)
        (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω)),
      hessianAddEquiv cfg (hessianInfPt cfg ω hω3) =
        Point.some (-9 * cfg.d ^ 2) (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω)) hns := by
  intro hω3
  have hden : -ω + 1 + cfg.d * 0 ≠ 0 := by
    intro h0
    have hω1 : ω = 1 := by linear_combination -h0
    rw [hω1] at hω
    exact cfg.h3 (by linear_combination hω)
  have hvy : 36 * (cfg.d ^ 3 - 1) * (-ω - 1) / (-ω + 1 + cfg.d * 0) =
      12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω) := by
    field_simp [hden]
    linear_combination 12 * (cfg.d ^ 3 - 1) * (ω - 3) * hω
  have hns : (hessianWeierstrass cfg.d).toAffine.Nonsingular (-9 * cfg.d ^ 2)
      (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω)) := by
    apply hessianWeierstrass_nonsingular cfg.d _ _ cfg.h2 cfg.h3 cfg.hd
    have hsq : (ω ^ 2 - ω) ^ 2 = -3 := by linear_combination (ω ^ 2 - 3 * ω + 3) * hω
    calc
      (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω)) ^ 2
          = 144 * (cfg.d ^ 3 - 1) ^ 2 * (ω ^ 2 - ω) ^ 2 := by ring
      _ = 144 * (cfg.d ^ 3 - 1) ^ 2 * (-3) := by rw [hsq]
      _ = (-9 * cfg.d ^ 2) ^ 3 - 27 * cfg.d * (cfg.d ^ 3 + 8) * (-9 * cfg.d ^ 2) +
            54 * (cfg.d ^ 6 - 20 * cfg.d ^ 3 - 8) := by ring
  refine ⟨hns, ?_⟩
  change toWeierstrass cfg.d cfg.h2 cfg.h3 cfg.hd (HessianPoint.mk _) = _
  rw [toWeierstrass_mk, dif_neg hden, Point.some.injEq]
  refine ⟨by simp, hvy⟩

/-- Exact 3-torsion of the non-trivial points at infinity: when `ω² + ω + 1 = 0`,
`T(ω) = [-ω : 1 : 0]` is nonzero and satisfies `2 • T(ω) = -T(ω) = T(ω²)` and `3 • T(ω) = 0`. -/
theorem hessianInfPt_order_three [DecidableEq F] (cfg : HessianParams F)
    (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    let hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    let hω23 : (ω ^ 2) ^ 3 = 1 := by
      calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hω3]; ring
    hessianInfPt cfg ω hω3 ≠ 0 ∧
    (2 : ℕ) • hessianInfPt cfg ω hω3 = -(hessianInfPt cfg ω hω3) ∧
    -(hessianInfPt cfg ω hω3) = hessianInfPt cfg (ω ^ 2) hω23 ∧
    (3 : ℕ) • hessianInfPt cfg ω hω3 = 0 := by
  intro hω3 hω23
  rcases hessianInfPt_toWeierstrass cfg ω hω with ⟨hns, hphi⟩
  have hne0 : hessianInfPt cfg ω hω3 ≠ 0 := by
    intro h0
    have hmap := congrArg (hessianAddEquiv cfg) h0
    rw [map_zero, hphi] at hmap
    exact Point.some_ne_zero hns hmap
  have hneg : -(hessianInfPt cfg ω hω3) = hessianInfPt cfg (ω ^ 2) hω23 := by
    change hessianNeg cfg.d (HessianPoint.mk _) = HessianPoint.mk _
    rw [hessianNeg_mk]
    apply Quotient.sound
    refine ⟨-ω ^ 2, neg_ne_zero.mpr (pow_ne_zero 2 (by
      intro h0; rw [h0] at hω; norm_num at hω)), ?_, ?_, ?_⟩
    · ring
    · linear_combination -hω3
    · ring
  have h2eq : (2 : ℕ) • hessianInfPt cfg ω hω3 = -(hessianInfPt cfg ω hω3) := by
    apply (hessianAddEquiv cfg).injective
    rw [map_nsmul, map_neg, hphi, two_nsmul]
    have h12 : (12 : F) ≠ 0 := by
      have : (12 : F) = 2 ^ 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 cfg.h2) cfg.h3
    have hsq : (ω ^ 2 - ω) ^ 2 = -3 := by linear_combination (ω ^ 2 - 3 * ω + 3) * hω
    have hdiff : ω ^ 2 - ω ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
      exact cfg.h3 (by linear_combination hsq)
    have hdsub : cfg.d ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr cfg.hd
    have hvne : 12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h12 hdsub) hdiff
    have hny : 12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω) ≠
        (hessianWeierstrass cfg.d).toAffine.negY (-9 * cfg.d ^ 2) (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω)) := by
      simp [hessianWeierstrass, WeierstrassCurve.Affine.negY]
      intro h0
      exact mul_ne_zero cfg.h2 hvne (by linear_combination h0)
    rw [Point.add_of_Y_ne hny, Point.neg_some, Point.some.injEq]
    have hslope : (hessianWeierstrass cfg.d).toAffine.slope (-9 * cfg.d ^ 2) (-9 * cfg.d ^ 2)
        (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω)) (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω)) =
        (3 * (-9 * cfg.d ^ 2) ^ 2 - 27 * cfg.d * (cfg.d ^ 3 + 8)) /
          (2 * (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω))) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
      simp [hessianWeierstrass]
      ring
    have hx_eq : (hessianWeierstrass cfg.d).toAffine.addX (-9 * cfg.d ^ 2) (-9 * cfg.d ^ 2)
        ((hessianWeierstrass cfg.d).toAffine.slope (-9 * cfg.d ^ 2) (-9 * cfg.d ^ 2)
          (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω)) (12 * (cfg.d ^ 3 - 1) * (ω ^ 2 - ω))) =
        -9 * cfg.d ^ 2 := by
      rw [hslope]
      simp [hessianWeierstrass, WeierstrassCurve.Affine.addX]
      generalize ω ^ 2 - ω = W at hsq hdiff ⊢
      field_simp [cfg.h2, h12, hdsub, hdiff]
      ring_nf
      rw [hsq]
      ring
    refine ⟨hx_eq, ?_⟩
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, hx_eq]
    simp [hessianWeierstrass, WeierstrassCurve.Affine.negY]
  have h3eq : (3 : ℕ) • hessianInfPt cfg ω hω3 = 0 := by
    have hsplit : (3 : ℕ) • hessianInfPt cfg ω hω3 =
        (2 : ℕ) • hessianInfPt cfg ω hω3 + hessianInfPt cfg ω hω3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
    rw [hsplit, h2eq, neg_add_cancel]
  exact ⟨hne0, h2eq, hneg, h3eq⟩

/-- Every point at infinity (`Z = 0`) on `H_d` is a 3-torsion point (`3 • P = 0`). -/
theorem hessian_z_zero_three_torsion [DecidableEq F] (cfg : HessianParams F)
    (p : HessianRaw cfg.d) (hZ : p.Z = 0) :
    (3 : ℕ) • (HessianCurvePt.mk p : HessianCurvePt cfg) = 0 := by
  by_cases hden : p.X + p.Y + cfg.d * p.Z = 0
  · have h0 : (HessianCurvePt.mk p : HessianCurvePt cfg) = 0 :=
      (hessian_denom_zero_iff cfg.d cfg.h2 cfg.hd p).mp hden
    rw [h0, smul_zero]
  · have hYne : p.Y ≠ 0 := by
      intro hY0
      have hX3 : p.X ^ 3 = 0 := by
        have h := p.on_curve; rw [hY0, hZ] at h; simpa using h
      have hX0 : p.X = 0 := eq_zero_of_pow_eq_zero hX3
      rcases p.ne_zero with h | h | h
      · exact h hX0
      · exact h hY0
      · exact h hZ
    set ω := -p.X / p.Y
    have hXY : p.X + p.Y ≠ 0 := by rw [hZ, mul_zero, add_zero] at hden; exact hden
    have hω3 : ω ^ 3 = 1 := by
      have hc : p.X ^ 3 + p.Y ^ 3 = 0 := by
        have h := p.on_curve; rw [hZ] at h; simpa using h
      dsimp only [ω]
      field_simp [hYne]
      linear_combination -hc
    have hω : ω ^ 2 + ω + 1 = 0 := by
      have hne1 : ω ≠ 1 := by
        intro h1
        dsimp only [ω] at h1
        have := (div_eq_one_iff_eq hYne).mp h1
        exact hXY (by linear_combination -this)
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
        calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hω3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    have hp_eq : (HessianCurvePt.mk p : HessianCurvePt cfg) = hessianInfPt cfg ω hω3 := by
      apply Quotient.sound
      refine ⟨p.Y⁻¹, inv_ne_zero hYne, ?_, ?_, ?_⟩
      · dsimp only [ω]; field_simp [hYne]
      · field_simp [hYne]
      · rw [hZ, mul_zero]
    rw [hp_eq]
    exact (hessianInfPt_order_three cfg ω hω).2.2.2

/-- The points at infinity (`Z = 0`) form an `AddSubgroup` of `HessianCurvePt cfg`. -/
def hessianInfSubgroup [DecidableEq F] (cfg : HessianParams F) : AddSubgroup (HessianCurvePt cfg) where
  carrier := { P | ∃ p : HessianRaw cfg.d, p.Z = 0 ∧ P = HessianCurvePt.mk p }
  zero_mem' := ⟨⟨1, -1, 0, Or.inl one_ne_zero, by ring⟩, rfl, rfl⟩
  neg_mem' := by
    rintro P ⟨p, hZ, rfl⟩
    refine ⟨⟨p.Y, p.X, p.Z,
      by rcases p.ne_zero with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
      by linear_combination p.on_curve⟩, hZ, rfl⟩
  add_mem' := by
    rintro P Q ⟨p, hZp, rfl⟩ ⟨q, hZq, rfl⟩
    by_cases hp0 : (HessianCurvePt.mk p : HessianCurvePt cfg) = 0
    · rw [hp0, zero_add]; exact ⟨q, hZq, rfl⟩
    by_cases hq0 : (HessianCurvePt.mk q : HessianCurvePt cfg) = 0
    · rw [hq0, add_zero]; exact ⟨p, hZp, rfl⟩
    have classify : ∀ r : HessianRaw cfg.d, r.Z = 0 → (HessianCurvePt.mk r : HessianCurvePt cfg) ≠ 0 →
        ∃ ω : F, ∃ hω : ω ^ 2 + ω + 1 = 0,
          (HessianCurvePt.mk r : HessianCurvePt cfg) =
            hessianInfPt cfg ω (by linear_combination (ω - 1) * hω) := by
      intro r hZr hr0
      have hden : r.X + r.Y + cfg.d * r.Z ≠ 0 :=
        fun h => hr0 ((hessian_denom_zero_iff cfg.d cfg.h2 cfg.hd r).mp h)
      have hYne : r.Y ≠ 0 := by
        intro hY0
        have hX3 : r.X ^ 3 = 0 := by have h := r.on_curve; rw [hY0, hZr] at h; simpa using h
        have hX0 : r.X = 0 := eq_zero_of_pow_eq_zero hX3
        rcases r.ne_zero with h | h | h; exact h hX0; exact h hY0; exact h hZr
      set ω := -r.X / r.Y
      have hω3 : ω ^ 3 = 1 := by
        have hc : r.X ^ 3 + r.Y ^ 3 = 0 := by have h := r.on_curve; rw [hZr] at h; simpa using h
        dsimp only [ω]; field_simp [hYne]; linear_combination -hc
      have hXY : r.X + r.Y ≠ 0 := by rw [hZr, mul_zero, add_zero] at hden; exact hden
      have hω : ω ^ 2 + ω + 1 = 0 := by
        have hne1 : ω ≠ 1 := fun h1 => hXY (by
          dsimp only [ω] at h1; have := (div_eq_one_iff_eq hYne).mp h1; linear_combination -this)
        exact (mul_eq_zero.mp (by linear_combination hω3 : (ω - 1) * (ω ^ 2 + ω + 1) = 0)).resolve_left
          (sub_ne_zero.mpr hne1)
      refine ⟨ω, hω, ?_⟩
      apply Quotient.sound
      exact ⟨r.Y⁻¹, inv_ne_zero hYne, by dsimp only [ω]; field_simp [hYne],
        by dsimp only; field_simp [hYne], by dsimp only; rw [hZr, mul_zero]⟩
    rcases classify p hZp hp0 with ⟨ω₁, hω₁, hP⟩
    rcases classify q hZq hq0 with ⟨ω₂, hω₂, hQ⟩
    have hroots : ω₂ = ω₁ ∨ ω₂ = ω₁ ^ 2 := by
      have hfac : (ω₂ - ω₁) * (ω₂ - ω₁ ^ 2) = 0 := by
        linear_combination hω₂ - (ω₂ + 1) * hω₁ + ω₁ * hω₁
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    rw [hP, hQ]
    rcases hroots with h12 | h12
    · subst h12
      have h2eq := (hessianInfPt_order_three cfg ω₂ hω₂).2.1
      have hneg := (hessianInfPt_order_three cfg ω₂ hω₂).2.2.1
      rw [← two_nsmul, h2eq, hneg]
      exact ⟨⟨-(ω₂ ^ 2), 1, 0, Or.inr (Or.inl one_ne_zero), by
        have hω3 : ω₂ ^ 3 = 1 := by linear_combination (ω₂ - 1) * hω₂
        calc (-(ω₂ ^ 2)) ^ 3 + 1 ^ 3 + 0 ^ 3 = -(ω₂ ^ 3) ^ 2 + 1 := by ring
          _ = 0 := by rw [hω3]; ring
          _ = 3 * cfg.d * -(ω₂ ^ 2) * 1 * 0 := by ring⟩, rfl, rfl⟩
    · subst h12
      have hneg := (hessianInfPt_order_three cfg ω₁ hω₁).2.2.1
      rw [← hneg, add_neg_cancel]
      exact ⟨⟨1, -1, 0, Or.inl one_ne_zero, by ring⟩, rfl, rfl⟩

end InfinityThreeTorsion

end HessianCurve
