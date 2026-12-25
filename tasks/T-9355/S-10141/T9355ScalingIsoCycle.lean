import Mathlib.Tactic

namespace ECDLP.R968J0

/-- Helper: (3 : F) ≠ 0 implies (9 : F) ≠ 0 and (27 : F) ≠ 0 in any field F. -/
theorem nine_and_twentyseven_ne_zero {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    (9 : F) ≠ 0 ∧ (27 : F) ≠ 0 := by
  have h9 : (9 : F) = 3 ^ 2 := by norm_num
  have h27 : (27 : F) = 3 ^ 3 := by norm_num
  exact ⟨by rw [h9]; exact pow_ne_zero 2 h3, by rw [h27]; exact pow_ne_zero 3 h3⟩

/-- General Weierstrass u-scaling isomorphism E_{u^6 * b} -> E_b over any field F. -/
theorem u_iso_soundness {F : Type*} [Field F] {u b X Y : F}
    (hu : u ≠ 0) (hcurve : Y ^ 2 = X ^ 3 + u ^ 6 * b) :
    (Y / u ^ 3) ^ 2 = (X / u ^ 2) ^ 3 + b := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  field_simp [hu2, hu3]
  linear_combination hcurve

/-- Inverse general Weierstrass scaling E_b -> E_{u^6 * b} over any commutative ring R. -/
theorem u_iso_inv_soundness {R : Type*} [CommRing R] {u b x y : R}
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by
  linear_combination u ^ 6 * hcurve

/-- Reduction contract ECDLP.R968J0.H3: for any field F with (3 : F) ≠ 0 and
(X, Y) on E_{729b} : Y^2 = X^3 + 729 b, the scaling isomorphism (X/9, Y/27) lands on
E_b : y^2 = x^3 + b, closing the dual Vélu 3-isogeny cycle E_b -> E_{-27b} -> E_{729b} -> E_b. -/
theorem H3 {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (b X Y : F)
    (hcurve : Y ^ 2 = X ^ 3 + 729 * b) :
    (Y / 27) ^ 2 = (X / 9) ^ 3 + b := by
  have h9eq : (9 : F) = 3 ^ 2 := by norm_num
  have h27eq : (27 : F) = 3 ^ 3 := by norm_num
  have h729eq : (729 : F) = 3 ^ 6 := by norm_num
  rw [h9eq, h27eq]
  rw [h729eq] at hcurve
  exact u_iso_soundness h3 hcurve

/-- Inverse scaling soundness E_b -> E_{729b} over any commutative ring R. -/
theorem scale_iso_inv_soundness {R : Type*} [CommRing R] {b x y : R}
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (27 * y) ^ 2 = (9 * x) ^ 3 + 729 * b := by
  linear_combination 729 * hcurve

/-- Two-sided inverse bijection between (X/9, Y/27) and (9*x, 27*y) when (3 : F) ≠ 0. -/
theorem scale_iso_bijection {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (X Y x y : F) :
    (9 * (X / 9) = X ∧ 27 * (Y / 27) = Y) ∧ ((9 * x) / 9 = x ∧ (27 * y) / 27 = y) := by
  obtain ⟨h9, h27⟩ := nine_and_twentyseven_ne_zero h3
  exact ⟨⟨mul_div_cancel₀ X h9, mul_div_cancel₀ Y h27⟩,
    ⟨mul_div_cancel_left₀ x h9, mul_div_cancel_left₀ y h27⟩⟩

/-- Negation equivariance of the scaling isomorphism. -/
theorem scale_iso_neg_equivariant {F : Type*} [Field F] (Y : F) :
    (-Y) / 27 = -(Y / 27) := by
  ring

/-- CM endomorphism φ-equivariance of the scaling isomorphism (intertwines (ω x, y)). -/
theorem scale_iso_beta_equivariant {F : Type*} [Field F] (ω X : F) :
    (ω * X) / 9 = ω * (X / 9) := by
  ring

/-- Group homomorphism preservation: (X, Y) ↦ (X/9, Y/27) preserves chord-and-tangent
addition formulas with rescaled slope lam' = lam / 3. -/
theorem scale_iso_preserves_addition {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    {X₁ Y₁ X₂ Y₂ lam X₃ Y₃ : F}
    (hchord : lam * (X₂ - X₁) = Y₂ - Y₁)
    (hx3 : X₃ = lam ^ 2 - X₁ - X₂)
    (hy3 : Y₃ = lam * (X₁ - X₃) - Y₁) :
    (lam / 3) * (X₂ / 9 - X₁ / 9) = Y₂ / 27 - Y₁ / 27 ∧
    X₃ / 9 = (lam / 3) ^ 2 - X₁ / 9 - X₂ / 9 ∧
    Y₃ / 27 = (lam / 3) * (X₁ / 9 - X₃ / 9) - Y₁ / 27 := by
  obtain ⟨h9, h27⟩ := nine_and_twentyseven_ne_zero h3
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h3, h9, h27]
    linear_combination 27 * hchord
  · field_simp [h3, h9]
    linear_combination 9 * hx3
  · field_simp [h3, h9, h27]
    linear_combination 27 * hy3

/-- Vélu 3-isogeny x-coordinate E_b -> E_{-27b}. -/
def velu3X {F : Type*} [Field F] (b x : F) : F :=
  (x ^ 3 + 4 * b) / x ^ 2

/-- Vélu 3-isogeny y-coordinate E_b -> E_{-27b}. -/
def velu3Y {F : Type*} [Field F] (b x y : F) : F :=
  y * (x ^ 3 - 8 * b) / x ^ 3

/-- Helper: single Vélu 3-isogeny step E_b -> E_{-27b}. -/
theorem velu3_step_soundness {F : Type*} [Field F] {b x y : F}
    (hx : x ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    velu3Y b x y ^ 2 = velu3X b x ^ 3 - 27 * b := by
  unfold velu3X velu3Y
  have hpoly : (y * (x ^ 3 - 8 * b)) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
    linear_combination (x ^ 3 - 8 * b) ^ 2 * hcurve
  field_simp [hx]
  linear_combination hpoly

/-- End-to-end closure of the dual Vélu 3-isogeny cycle E_b -> E_{-27b} -> E_{729b} ->~ E_b:
for any (x, y) on E_b with x ≠ 0, x^3 + 4b ≠ 0, and (3 : F) ≠ 0, applying velu3(b),
then velu3(-27*b), then scaling (X/9, Y/27) lands back on E_b. -/
theorem full_3_isogeny_cycle_closed {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    (b x y : F) (hx : x ≠ 0) (hden : x ^ 3 + 4 * b ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (velu3Y (-27 * b) (velu3X b x) (velu3Y b x y) / 27) ^ 2 =
      (velu3X (-27 * b) (velu3X b x) / 9) ^ 3 + b := by
  have hstep1 : velu3Y b x y ^ 2 = velu3X b x ^ 3 + (-27 * b) := by
    have h := velu3_step_soundness hx hcurve
    linear_combination h
  have hX1ne : velu3X b x ≠ 0 := by
    unfold velu3X
    exact div_ne_zero hden (pow_ne_zero 2 hx)
  have hstep2 :
      velu3Y (-27 * b) (velu3X b x) (velu3Y b x y) ^ 2 =
        velu3X (-27 * b) (velu3X b x) ^ 3 + 729 * b := by
    have h := velu3_step_soundness hX1ne hstep1
    linear_combination h
  exact H3 h3 b (velu3X (-27 * b) (velu3X b x))
    (velu3Y (-27 * b) (velu3X b x) (velu3Y b x y)) hstep2

end ECDLP.R968J0
