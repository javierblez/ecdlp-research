import Mathlib.Tactic

namespace ECDLP.R969J0

/-- Closed-form x^3-rational doubling x-coordinate on E_b : y^2 = x^3 + b (j = 0). -/
def dblX {F : Type*} [Field F] (b x : F) : F :=
  x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))

/-- Closed-form x^3-rational doubling y-coordinate on E_b : y^2 = x^3 + b (j = 0). -/
def dblY {F : Type*} [Field F] (b x y : F) : F :=
  (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y * (x ^ 3 + b))

/-- Unconditional cleared-denominator tangent-line x-coordinate collapse over any CommRing R. -/
theorem dblX_poly_collapse {R : Type*} [CommRing R] {b x y lam : R}
    (hcurve : y ^ 2 = x ^ 3 + b) (hlam : lam * (2 * y) = 3 * x ^ 2) :
    4 * (x ^ 3 + b) * (lam ^ 2 - 2 * x) = x * (x ^ 3 - 8 * b) := by
  linear_combination
    (lam * (2 * y) + 3 * x ^ 2) * hlam - 4 * lam ^ 2 * hcurve

/-- Unconditional cleared-denominator tangent-line y-coordinate collapse over any CommRing R. -/
theorem dblY_poly_collapse {R : Type*} [CommRing R] {b x y lam : R}
    (hcurve : y ^ 2 = x ^ 3 + b) (hlam : lam * (2 * y) = 3 * x ^ 2) :
    8 * y * (x ^ 3 + b) * (lam * (x - (lam ^ 2 - 2 * x)) - y) =
      x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  have h1 : 8 * y * (x ^ 3 + b) * (lam * (x - (lam ^ 2 - 2 * x)) - y) =
      12 * x * y ^ 2 * (lam * (2 * y)) - (lam * (2 * y)) ^ 3 - 8 * (y ^ 2) ^ 2 := by
    rw [← hcurve]
    ring
  rw [h1, hlam, hcurve]
  ring

/-- On E_b : y^2 = x^3 + b over any field F, non-2-torsion (y ≠ 0) is equivalent to x^3 + b ≠ 0. -/
theorem denom_ne_zero_iff {F : Type*} [Field F] {b x y : F}
    (hcurve : y ^ 2 = x ^ 3 + b) :
    y ≠ 0 ↔ x ^ 3 + b ≠ 0 := by
  rw [← hcurve]
  exact ⟨fun hy => pow_ne_zero 2 hy, fun h2 h0 => h2 (by rw [h0]; norm_num)⟩

/-- Component theorem: tangent-line doubling x-coordinate equals dblX b x. -/
theorem tangent_dblX_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b x y lam : F) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b)
    (hlam : lam * (2 * y) = 3 * x ^ 2) :
    lam ^ 2 - 2 * x = dblX b x := by
  unfold dblX
  have hxb : x ^ 3 + b ≠ 0 := (denom_ne_zero_iff hcurve).mp hy
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = (2 : F) ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have hden : 4 * (x ^ 3 + b) ≠ 0 := mul_ne_zero h4 hxb
  have hpoly := dblX_poly_collapse hcurve hlam
  field_simp [hden]
  linear_combination hpoly

/-- Component theorem: tangent-line doubling y-coordinate equals dblY b x y. -/
theorem tangent_dblY_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b x y lam : F) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b)
    (hlam : lam * (2 * y) = 3 * x ^ 2) :
    lam * (x - (lam ^ 2 - 2 * x)) - y = dblY b x y := by
  unfold dblY
  have hxb : x ^ 3 + b ≠ 0 := (denom_ne_zero_iff hcurve).mp hy
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = (2 : F) ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h2
  have hden : 8 * y * (x ^ 3 + b) ≠ 0 := mul_ne_zero (mul_ne_zero h8 hy) hxb
  have hpoly := dblY_poly_collapse hcurve hlam
  field_simp [hden]
  linear_combination hpoly

/-- Reduction contract ECDLP.R969J0.H1: for any field F with (2 : F) ≠ 0 and
b, x, y, lam ∈ F with y ≠ 0, y^2 = x^3 + b, and lam * (2 * y) = 3 * x^2,
tangent-line doubling collapses to (dblX b x, dblY b x y). -/
theorem H1 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b x y lam : F) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b)
    (hlam : lam * (2 * y) = 3 * x ^ 2) :
    lam ^ 2 - 2 * x = dblX b x ∧
    lam * (x - (lam ^ 2 - 2 * x)) - y = dblY b x y :=
  ⟨tangent_dblX_eq h2 b x y lam hy hcurve hlam,
   tangent_dblY_eq h2 b x y lam hy hcurve hlam⟩

/-- Explicit rational-expression form of ECDLP.R969J0.H1 (unfolded dblX, dblY). -/
theorem H1_explicit {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b x y lam : F) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b)
    (hlam : lam * (2 * y) = 3 * x ^ 2) :
    lam ^ 2 - 2 * x = x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) ∧
    lam * (x - (lam ^ 2 - 2 * x)) - y =
      (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y * (x ^ 3 + b)) :=
  H1 h2 b x y lam hy hcurve hlam

/-- Negation equivariance of the rational doubling map: [2](-P) = -[2]P. -/
theorem dbl_neg_equivariant {F : Type*} [Field F] (b x y : F) :
    dblX b x = dblX b x ∧ dblY b x (-y) = -dblY b x y := by
  unfold dblY
  constructor
  · rfl
  · rw [show 8 * -y * (x ^ 3 + b) = -(8 * y * (x ^ 3 + b)) by ring, div_neg]

/-- Unconditional CommRing polynomial curve-preservation identity for (dblX, dblY). -/
theorem dbl_poly_curve_identity {R : Type*} [CommRing R] (b x : R) :
    (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) ^ 2 =
      x ^ 3 * (x ^ 3 - 8 * b) ^ 3 + 64 * b * (x ^ 3 + b) ^ 3 := by
  ring

/-- Curve soundness of the collapsed doubling map: (dblX b x, dblY b x y) lies on E_b. -/
theorem dbl_on_curve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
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

/-- Strict CM φ-equivariance of the collapsed doubling map: [2](φ(P)) = φ([2]P). -/
theorem dbl_phi_equivariant {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) :
    dblX b (ω * x) = ω * dblX b x ∧ dblY b (ω * x) y = dblY b x y := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  unfold dblX dblY
  have hcube : (ω * x) ^ 3 = x ^ 3 := by
    calc
      (ω * x) ^ 3 = ω ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [h3]
      _ = x ^ 3 := by ring
  have h6 : (ω * x) ^ 6 = x ^ 6 := by
    calc
      (ω * x) ^ 6 = ((ω * x) ^ 3) ^ 2 := by ring
      _ = (x ^ 3) ^ 2 := by rw [hcube]
      _ = x ^ 6 := by ring
  rw [hcube, h6]
  constructor
  · ring
  · rfl

/-- Standard secp256k1 (a = 0) projective Jacobian doubling (X, Y, Z) -> (X3, Y3, Z3)
with M = 3 X^2, S = 4 X Y^2, X3 = M^2 - 2 S, Y3 = M (S - X3) - 8 Y^4, Z3 = 2 Y Z
recovers (dblX, dblY) upon affine dehomogenization (X3/Z3^2, Y3/Z3^3). -/
theorem jacobian_dbl_eq_affine {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b x y z : F) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcurve : (y / z ^ 3) ^ 2 = (x / z ^ 2) ^ 3 + b) :
    let M := 3 * x ^ 2
    let S := 4 * x * y ^ 2
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * y ^ 4
    let Z3 := 2 * y * z
    X3 / Z3 ^ 2 = dblX b (x / z ^ 2) ∧ Y3 / Z3 ^ 3 = dblY b (x / z ^ 2) (y / z ^ 3) := by
  dsimp only
  have hlam : (3 * (x / z ^ 2) ^ 2 / (2 * (y / z ^ 3))) * (2 * (y / z ^ 3)) =
      3 * (x / z ^ 2) ^ 2 := by
    have h2yz : 2 * (y / z ^ 3) ≠ 0 := mul_ne_zero h2 (div_ne_zero hy (pow_ne_zero 3 hz))
    exact div_mul_cancel₀ _ h2yz
  have hyz : y / z ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero 3 hz)
  have hH1 := H1 h2 b (x / z ^ 2) (y / z ^ 3)
    (3 * (x / z ^ 2) ^ 2 / (2 * (y / z ^ 3))) hyz hcurve hlam
  rw [← hH1.1, ← hH1.2]
  constructor
  · field_simp [h2, hy, hz]
    ring
  · field_simp [h2, hy, hz]
    ring

end ECDLP.R969J0
