import Mathlib.Tactic

namespace ECDLP.R969J0

/-- Closed-form x^3-rational doubling x-coordinate on E_b : y^2 = x^3 + b (j = 0). -/
def dblX {F : Type*} [Field F] (b x : F) : F :=
  x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))

/-- Closed-form x^3-rational doubling y-coordinate on E_b : y^2 = x^3 + b (j = 0). -/
def dblY {F : Type*} [Field F] (b x y : F) : F :=
  (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y * (x ^ 3 + b))

/-- Universal cleared-denominator curve-preservation identity in u = x^3 over any CommRing R. -/
theorem dbl_poly_curve_identity_u {R : Type*} [CommRing R] (b u : R) :
    (u ^ 2 + 20 * b * u - 8 * b ^ 2) ^ 2 =
      u * (u - 8 * b) ^ 3 + 64 * b * (u + b) ^ 3 := by
  ring

/-- Cleared-denominator polynomial curve-preservation identity for (dblX, dblY) over any CommRing R. -/
theorem dbl_poly_curve_identity {R : Type*} [CommRing R] (b x : R) :
    (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) ^ 2 =
      x ^ 3 * (x ^ 3 - 8 * b) ^ 3 + 64 * b * (x ^ 3 + b) ^ 3 := by
  ring

/-- On E_b : y^2 = x^3 + b over any field F, y ≠ 0 is equivalent to x^3 + b ≠ 0. -/
theorem denom_ne_zero_iff {F : Type*} [Field F] {b x y : F}
    (hcurve : y ^ 2 = x ^ 3 + b) :
    y ≠ 0 ↔ x ^ 3 + b ≠ 0 := by
  rw [← hcurve]
  exact ⟨fun hy => pow_ne_zero 2 hy, fun h2 h0 => h2 (by rw [h0]; norm_num)⟩

/-- Reduction contract ECDLP.R969J0.H2: for any field F with (2 : F) ≠ 0 and
b, x, y ∈ F with y ≠ 0 and y^2 = x^3 + b, the collapsed doubling point
(dblX b x, dblY b x y) lies on E_b : Y^2 = X^3 + b. -/
theorem H2 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b x y : F) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    dblY b x y ^ 2 = dblX b x ^ 3 + b := by
  unfold dblX dblY
  have hxb : x ^ 3 + b ≠ 0 := (denom_ne_zero_iff hcurve).mp hy
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = (2 : F) ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have h64 : (64 : F) ≠ 0 := by
    have : (64 : F) = (2 : F) ^ 6 := by norm_num
    rw [this]
    exact pow_ne_zero 6 h2
  have hy2 : (8 * y * (x ^ 3 + b)) ^ 2 = 64 * (x ^ 3 + b) ^ 3 := by
    linear_combination 64 * (x ^ 3 + b) ^ 2 * hcurve
  rw [div_pow, hy2]
  field_simp [h4, h64, hxb]
  ring

/-- Explicit rational-expression form of ECDLP.R969J0.H2 (unfolded dblX, dblY). -/
theorem H2_explicit {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b x y : F) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    ((x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y * (x ^ 3 + b))) ^ 2 =
      (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))) ^ 3 + b :=
  H2 h2 b x y hy hcurve

/-- Exact 4-torsion characterization on E_b: dblY b x y = 0 iff x^6 + 20*b*x^3 - 8*b^2 = 0. -/
theorem dblY_eq_zero_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {b x y : F} (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    dblY b x y = 0 ↔ x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 = 0 := by
  unfold dblY
  have hxb : x ^ 3 + b ≠ 0 := (denom_ne_zero_iff hcurve).mp hy
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = (2 : F) ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h2
  have hden : 8 * y * (x ^ 3 + b) ≠ 0 := mul_ne_zero (mul_ne_zero h8 hy) hxb
  exact div_eq_zero_iff.trans (or_iff_left hden)

/-- Completing-the-square identity for the 4-torsion factor:
u^2 + 20*b*u - 8*b^2 = (u + 10*b)^2 - 3*(6*b)^2. -/
theorem four_torsion_factor_square {R : Type*} [CommRing R] (b u : R) :
    u ^ 2 + 20 * b * u - 8 * b ^ 2 = (u + 10 * b) ^ 2 - 3 * (6 * b) ^ 2 := by
  ring

/-- Absence of F-rational 4-torsion when 3 is a non-square in F (and b ≠ 0, char F ≠ 2, 3):
every non-2-torsion point P ∈ E_b(F) doubles to a non-2-torsion point (dblY b x y ≠ 0). -/
theorem dblY_ne_zero_of_not_sq_three {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hnsq3 : ∀ s : F, s ^ 2 ≠ 3)
    {b x y : F} (hb : b ≠ 0) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    dblY b x y ≠ 0 := by
  intro hzero
  have hpoly : x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 = 0 :=
    (dblY_eq_zero_iff h2 hy hcurve).mp hzero
  have hsq : (x ^ 3 + 10 * b) ^ 2 = 3 * (6 * b) ^ 2 := by
    have h := four_torsion_factor_square b (x ^ 3)
    linear_combination hpoly - h
  have h6b : 6 * b ≠ 0 := by
    have h6 : (6 : F) ≠ 0 := by
      have : (6 : F) = 2 * 3 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h3
    exact mul_ne_zero h6 hb
  have hroot : ((x ^ 3 + 10 * b) / (6 * b)) ^ 2 = 3 := by
    rw [div_pow, hsq]
    exact mul_div_cancel_right₀ 3 (pow_ne_zero 2 h6b)
  exact hnsq3 ((x ^ 3 + 10 * b) / (6 * b)) hroot

/-- Exact 3-torsion fixed-abscissa characterization: for (3 : F) ≠ 0,
dblX b x = x iff x = 0 or x^3 + 4*b = 0. -/
theorem dblX_eq_x_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {b x y : F} (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    dblX b x = x ↔ x = 0 ∨ x ^ 3 + 4 * b = 0 := by
  unfold dblX
  have hxb : x ^ 3 + b ≠ 0 := (denom_ne_zero_iff hcurve).mp hy
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = (2 : F) ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have hden : 4 * (x ^ 3 + b) ≠ 0 := mul_ne_zero h4 hxb
  constructor
  · intro heq
    have hcross : x * (x ^ 3 - 8 * b) = x * (4 * (x ^ 3 + b)) := by
      exact (div_eq_iff hden).mp heq
    have hfac : (-3 : F) * (x * (x ^ 3 + 4 * b)) = 0 := by
      linear_combination hcross
    have hneg3 : (-3 : F) ≠ 0 := neg_ne_zero.mpr h3
    have hmul : x * (x ^ 3 + 4 * b) = 0 := (mul_eq_zero.mp hfac).resolve_left hneg3
    exact mul_eq_zero.mp hmul
  · intro hor
    rw [div_eq_iff hden]
    rcases hor with rfl | h4b
    · ring
    · linear_combination -3 * x * h4b

/-- Negation-invariant curve soundness: (dblX b x, -dblY b x y) also lies on E_b. -/
theorem dbl_neg_on_curve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b x y : F) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    (-dblY b x y) ^ 2 = dblX b x ^ 3 + b := by
  rw [neg_sq]
  exact H2 h2 b x y hy hcurve

/-- Full G_6 = ⟨φ, [-1]⟩ orbit curve soundness: for ω^2 + ω + 1 = 0,
every CM-twisted image (dblX b (ω^k * x), ±dblY b (ω^k * x) y) lies on E_b. -/
theorem dbl_G6_on_curve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b ω x y : F) (k : ℕ) (hω : ω ^ 2 + ω + 1 = 0)
    (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    dblY b (ω ^ k * x) y ^ 2 = dblX b (ω ^ k * x) ^ 3 + b ∧
    (-dblY b (ω ^ k * x) y) ^ 2 = dblX b (ω ^ k * x) ^ 3 + b := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hcurve_k : y ^ 2 = (ω ^ k * x) ^ 3 + b := by
    have hwk : (ω ^ k) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
    calc
      y ^ 2 = x ^ 3 + b := hcurve
      _ = 1 * x ^ 3 + b := by ring
      _ = (ω ^ k) ^ 3 * x ^ 3 + b := by rw [hwk]
      _ = (ω ^ k * x) ^ 3 + b := by ring
  exact ⟨H2 h2 b (ω ^ k * x) y hy hcurve_k, dbl_neg_on_curve h2 b (ω ^ k * x) y hy hcurve_k⟩

/-- Projective Jacobian (a = 0) curve soundness: if Y^2 = X^3 + b*Z^6,
then (X3, Y3, Z3) satisfies Y3^2 = X3^3 + b*Z3^6 unconditionally over any CommRing R. -/
theorem jacobian_dbl_poly_on_curve {R : Type*} [CommRing R] (b x y z : R)
    (hcurve : y ^ 2 = x ^ 3 + b * z ^ 6) :
    let M := 3 * x ^ 2
    let S := 4 * x * y ^ 2
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * y ^ 4
    let Z3 := 2 * y * z
    Y3 ^ 2 = X3 ^ 3 + b * Z3 ^ 6 := by
  dsimp only
  linear_combination 64 * y ^ 6 * hcurve

/-- Inductive m-fold iterated doubling map on E_b. -/
def iterDbl {F : Type*} [Field F] (b : F) : ℕ → F × F → F × F
  | 0, P => P
  | m + 1, P =>
    let Q := iterDbl b m P
    (dblX b Q.1, dblY b Q.1 Q.2)

/-- Unbounded m-fold iterated doubling soundness when 3 is non-square in F (char F ≠ 2, 3, b ≠ 0):
for every m : ℕ, [2^m]P stays on E_b with non-zero y-coordinate. -/
theorem iterDbl_on_curve {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hnsq3 : ∀ s : F, s ^ 2 ≠ 3)
    {b x y : F} (hb : b ≠ 0) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    ∀ m : ℕ,
      (iterDbl b m (x, y)).2 ≠ 0 ∧
      (iterDbl b m (x, y)).2 ^ 2 = (iterDbl b m (x, y)).1 ^ 3 + b := by
  intro m
  induction m with
  | zero => exact ⟨hy, hcurve⟩
  | succ k ih =>
    rcases ih with ⟨hyk, hck⟩
    simp only [iterDbl]
    exact ⟨dblY_ne_zero_of_not_sq_three h2 h3 hnsq3 hb hyk hck,
           H2 h2 b _ _ hyk hck⟩

end ECDLP.R969J0
