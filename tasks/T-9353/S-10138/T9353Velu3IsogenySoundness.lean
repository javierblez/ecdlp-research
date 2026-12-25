import Mathlib.Tactic

namespace ECDLP.R968J0

/-- Vélu 3-isogeny x-coordinate map E_b -> E_{-27b} with kernel {O, (0, ±√b)}. -/
def velu3X {F : Type*} [Field F] (b x : F) : F :=
  (x ^ 3 + 4 * b) / x ^ 2

/-- Vélu 3-isogeny y-coordinate map E_b -> E_{-27b} with kernel {O, (0, ±√b)}. -/
def velu3Y {F : Type*} [Field F] (b x y : F) : F :=
  y * (x ^ 3 - 8 * b) / x ^ 3

/-- Dual Vélu 3-isogeny x-coordinate map E_{-27b} -> E_b (normalized so dual3 ∘ velu3 = [3]). -/
def dual3X {F : Type*} [Field F] (b X : F) : F :=
  (X ^ 3 - 108 * b) / (9 * X ^ 2)

/-- Dual Vélu 3-isogeny y-coordinate map E_{-27b} -> E_b (normalized so dual3 ∘ velu3 = [3]). -/
def dual3Y {F : Type*} [Field F] (b X Y : F) : F :=
  Y * (X ^ 3 + 216 * b) / (27 * X ^ 3)

/-- Cleared-denominator polynomial curve-preservation identity over any commutative ring R
(requires neither Field nor x ≠ 0). -/
theorem velu3_poly_identity {R : Type*} [CommRing R] {b x y : R}
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b)) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
  linear_combination (x ^ 3 - 8 * b) ^ 2 * hcurve

/-- Reduction contract ECDLP.R968J0.H1: for any field F and (x, y) on E_b : y^2 = x^3 + b
with x ≠ 0, the Vélu 3-isogeny image (velu3X b x, velu3Y b x y) lies on E_{-27b}. -/
theorem H1 {F : Type*} [Field F] (b x y : F) (hx : x ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    velu3Y b x y ^ 2 = velu3X b x ^ 3 - 27 * b := by
  unfold velu3X velu3Y
  have hpoly := velu3_poly_identity hcurve
  field_simp [hx]
  linear_combination hpoly

/-- Negation equivariance: velu3Y(b, x, -y) = -velu3Y(b, x, y). -/
theorem velu3_neg_equivariant {F : Type*} [Field F] (b x y : F) :
    velu3Y b x (-y) = -velu3Y b x y := by
  unfold velu3Y
  ring

/-- Helper: ω^2 + ω + 1 = 0 implies ω^3 = 1 and ω ≠ 0 in any field F. -/
theorem omega_cube_and_ne_zero {F : Type*} [Field F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 ∧ ω ≠ 0 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  refine ⟨h3, ?_⟩
  intro h0
  rw [h0] at h3
  norm_num at h3

/-- Exact CM endomorphism φ-equivariance of velu3X: velu3X(b, ω x) = ω * velu3X(b, x). -/
theorem velu3X_beta_equivariant {F : Type*} [Field F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (b x : F) (hx : x ≠ 0) :
    velu3X b (ω * x) = ω * velu3X b x := by
  obtain ⟨h3, hω0⟩ := omega_cube_and_ne_zero hω
  unfold velu3X
  field_simp [hx, hω0]
  linear_combination -4 * b * h3

/-- Exact CM endomorphism φ-equivariance of velu3Y: velu3Y(b, ω x, y) = velu3Y(b, x, y). -/
theorem velu3Y_beta_equivariant {F : Type*} [Field F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (b x y : F) :
    velu3Y b (ω * x) y = velu3Y b x y := by
  obtain ⟨h3, _⟩ := omega_cube_and_ne_zero hω
  unfold velu3Y
  have hmul : (ω * x) ^ 3 = x ^ 3 := by
    calc
      (ω * x) ^ 3 = ω ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [h3]
      _ = x ^ 3 := by ring
  rw [hmul]

/-- Degree-3 fiber equation: for x ≠ 0, velu3X(b, x) = X iff x^3 - X * x^2 + 4 * b = 0. -/
theorem velu3X_eq_iff_cubic {F : Type*} [Field F] {b x X : F} (hx : x ≠ 0) :
    velu3X b x = X ↔ x ^ 3 - X * x ^ 2 + 4 * b = 0 := by
  unfold velu3X
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [div_eq_iff hx2]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- Zero locus of velu3X: velu3X(b, x) = 0 iff x^3 = -4 * b (the complementary 3-torsion). -/
theorem velu3X_eq_zero_iff {F : Type*} [Field F] {b x : F} (hx : x ≠ 0) :
    velu3X b x = 0 ↔ x ^ 3 = -4 * b := by
  rw [velu3X_eq_iff_cubic hx]
  constructor <;> intro h <;> linear_combination h

/-- Dual Vélu 3-isogeny soundness: dual3 maps E_{-27b} back to E_b whenever X ≠ 0 and 3 ≠ 0. -/
theorem dual3_soundness {F : Type*} [Field F] (b X Y : F)
    (hX : X ≠ 0) (h3 : (3 : F) ≠ 0) (hcurve : Y ^ 2 = X ^ 3 - 27 * b) :
    dual3Y b X Y ^ 2 = dual3X b X ^ 3 + b := by
  unfold dual3X dual3Y
  have h9 : (9 : F) ≠ 0 := by
    have h : (9 : F) = 3 ^ 2 := by norm_num
    rw [h]
    exact pow_ne_zero 2 h3
  have h27 : (27 : F) ≠ 0 := by
    have h : (27 : F) = 3 ^ 3 := by norm_num
    rw [h]
    exact pow_ne_zero 3 h3
  have hpoly : (Y * (X ^ 3 + 216 * b)) ^ 2 = (X ^ 3 - 108 * b) ^ 3 + 729 * b * X ^ 6 := by
    linear_combination (X ^ 3 + 216 * b) ^ 2 * hcurve
  field_simp [hX, h9, h27]
  linear_combination 729 * hpoly

/-- Explicit rational composition formula for dual3X(b, velu3X(b, x)), matching the
x-coordinate of multiplication by [3] on E_b : y^2 = x^3 + b. -/
theorem dual3X_comp_velu3X {F : Type*} [Field F] (b x : F)
    (hx : x ≠ 0) (h3 : (3 : F) ≠ 0) (hden : x ^ 3 + 4 * b ≠ 0) :
    dual3X b (velu3X b x) =
      (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) /
        (9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2) := by
  unfold dual3X velu3X
  have h9 : (9 : F) ≠ 0 := by
    have h : (9 : F) = 3 ^ 2 := by norm_num
    rw [h]
    exact pow_ne_zero 2 h3
  have hX : (x ^ 3 + 4 * b) / x ^ 2 ≠ 0 := div_ne_zero hden (pow_ne_zero 2 hx)
  field_simp [hx, h9, hden, hX]
  ring

end ECDLP.R968J0
