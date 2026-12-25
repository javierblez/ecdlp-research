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

/-- Over any commutative ring, ω^2 + ω + 1 = 0 implies ω^3 = 1. -/
theorem omega_cube_eq_one {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Over any commutative ring, ω^2 also satisfies the third cyclotomic equation. -/
theorem omega_sq_cyclotomic {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
  linear_combination (ω ^ 2 - ω + 1) * hω

/-- Over any commutative ring, the Eisenstein prime π = 1 + 2ω satisfies π^2 = -3. -/
theorem eisenstein_sqrt_neg_three {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (1 + 2 * ω) ^ 2 = -3 := by
  linear_combination 4 * hω

/-- Over any field, ω^2 + ω + 1 = 0 implies ω ≠ 0. -/
theorem omega_ne_zero {F : Type*} [Field F] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ω ≠ 0 := by
  intro h0
  rw [h0] at hω
  simp at hω

/-- Over any field, ω^2 + ω + 1 = 0 implies ω⁻¹ = ω^2. -/
theorem omega_inv_eq_sq {F : Type*} [Field F] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ω⁻¹ = ω ^ 2 := by
  have hne : ω ≠ 0 := omega_ne_zero hω
  have h3 : ω ^ 3 = 1 := omega_cube_eq_one hω
  field_simp [hne]
  linear_combination -h3

/-- Cleared-denominator polynomial φ-equivariance for velu3X over any commutative ring R
(requires neither Field nor x ≠ 0). -/
theorem velu3X_phi_poly_equivariant {R : Type*} [CommRing R] {b ω x : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ((ω * x) ^ 3 + 4 * b) * x ^ 2 = ω * (x ^ 3 + 4 * b) * (ω * x) ^ 2 := by
  have h3 : ω ^ 3 = 1 := omega_cube_eq_one hω
  linear_combination -4 * b * x ^ 2 * h3

/-- Cleared-denominator polynomial φ-equivariance for velu3Y over any commutative ring R
(requires neither Field nor x ≠ 0). -/
theorem velu3Y_phi_poly_equivariant {R : Type*} [CommRing R] {b ω x y : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    y * ((ω * x) ^ 3 - 8 * b) * x ^ 3 = y * (x ^ 3 - 8 * b) * (ω * x) ^ 3 := by
  have h3 : ω ^ 3 = 1 := omega_cube_eq_one hω
  linear_combination 8 * b * y * x ^ 3 * h3

/-- Component theorem: x-coordinate φ-equivariance of the Vélu 3-isogeny. -/
theorem velu3X_phi_equivariant {F : Type*} [Field F] (b ω x : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx : x ≠ 0) :
    velu3X b (ω * x) = ω * velu3X b x := by
  unfold velu3X
  have hne : ω ≠ 0 := omega_ne_zero hω
  have h3 : ω ^ 3 = 1 := omega_cube_eq_one hω
  field_simp [hne, hx]
  linear_combination -4 * b * h3

/-- Component theorem: y-coordinate φ-equivariance of the Vélu 3-isogeny. -/
theorem velu3Y_phi_equivariant {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx : x ≠ 0) :
    velu3Y b (ω * x) y = velu3Y b x y := by
  unfold velu3Y
  have hne : ω ≠ 0 := omega_ne_zero hω
  have h3 : ω ^ 3 = 1 := omega_cube_eq_one hω
  field_simp [hne, hx]
  linear_combination 8 * b * y * h3

/-- Reduction contract ECDLP.R968J0.H2: for any field F and b, ω, x, y ∈ F with
ω^2 + ω + 1 = 0 and x ≠ 0, the Vélu 3-isogeny is strictly φ-equivariant:
velu3X(b, ωx) = ω · velu3X(b, x) and velu3Y(b, ωx, y) = velu3Y(b, x, y). -/
theorem H2 {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx : x ≠ 0) :
    velu3X b (ω * x) = ω * velu3X b x ∧ velu3Y b (ω * x) y = velu3Y b x y :=
  ⟨velu3X_phi_equivariant b ω x hω hx, velu3Y_phi_equivariant b ω x y hω hx⟩

/-- φ²-equivariance of the Vélu 3-isogeny (second non-trivial cube root ω^2). -/
theorem velu3_phi_sq_equivariant {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx : x ≠ 0) :
    velu3X b (ω ^ 2 * x) = ω ^ 2 * velu3X b x ∧ velu3Y b (ω ^ 2 * x) y = velu3Y b x y :=
  H2 b (ω ^ 2) x y (omega_sq_cyclotomic hω) hx

/-- Full inductive power φ^k-equivariance for every natural number k : ℕ. -/
theorem velu3_phi_pow_equivariant {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx : x ≠ 0) :
    ∀ k : ℕ,
      velu3X b (ω ^ k * x) = ω ^ k * velu3X b x ∧
      velu3Y b (ω ^ k * x) y = velu3Y b x y := by
  have hne : ω ≠ 0 := omega_ne_zero hω
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hkx : ω ^ k * x ≠ 0 := mul_ne_zero (pow_ne_zero k hne) hx
    have hstep := H2 b ω (ω ^ k * x) y hω hkx
    constructor
    · calc
        velu3X b (ω ^ (k + 1) * x) = velu3X b (ω * (ω ^ k * x)) := by ring_nf
        _ = ω * velu3X b (ω ^ k * x) := hstep.1
        _ = ω * (ω ^ k * velu3X b x) := by rw [ih.1]
        _ = ω ^ (k + 1) * velu3X b x := by ring
    · calc
        velu3Y b (ω ^ (k + 1) * x) y = velu3Y b (ω * (ω ^ k * x)) y := by ring_nf
        _ = velu3Y b (ω ^ k * x) y := hstep.2
        _ = velu3Y b x y := ih.2

/-- Full 6-element CM automorphism group G_6 = ⟨φ, [-1]⟩ equivariance:
for every k : ℕ and sign factor s ∈ F (in particular s ∈ {1, -1}),
velu3(ω^k · x, s · y) = (ω^k · velu3X(x), s · velu3Y(x, y)). -/
theorem velu3_g6_equivariant {F : Type*} [Field F] (b ω x y s : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx : x ≠ 0) (k : ℕ) :
    velu3X b (ω ^ k * x) = ω ^ k * velu3X b x ∧
    velu3Y b (ω ^ k * x) (s * y) = s * velu3Y b x y := by
  have hpow := velu3_phi_pow_equivariant b ω x (s * y) hω hx k
  constructor
  · exact hpow.1
  · rw [hpow.2]
    unfold velu3Y
    ring

/-- The CM automorphism φ fixes the 3-isogeny kernel points (0, ±√b) pointwise,
confirming kernel invariance under G_6. -/
theorem phi_fixes_kernel {R : Type*} [CommRing R] (ω y : R) :
    (ω * 0, y) = ((0 : R), y) := by
  simp

/-- Dual 3-isogeny φ-equivariance on E_{-27b} -> E_b whenever X ≠ 0 and char(F) ≠ 3. -/
theorem dual3_phi_equivariant {F : Type*} [Field F] (b ω X Y : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hX : X ≠ 0) (h3 : (3 : F) ≠ 0) :
    dual3X b (ω * X) = ω * dual3X b X ∧ dual3Y b (ω * X) Y = dual3Y b X Y := by
  have hne : ω ≠ 0 := omega_ne_zero hω
  have h3cube : ω ^ 3 = 1 := omega_cube_eq_one hω
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = (3 : F) ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h3
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = (3 : F) ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h3
  unfold dual3X dual3Y
  constructor
  · field_simp [hne, hX, h9]
    linear_combination 108 * b * h3cube
  · field_simp [hne, hX, h27]
    linear_combination -216 * b * Y * h3cube

/-- End-to-end 3-isogeny cycle φ-commutativity: dual3 ∘ velu3 commutes with φ on E_b. -/
theorem cycle_phi_equivariant {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx : x ≠ 0) (hX : velu3X b x ≠ 0) (h3 : (3 : F) ≠ 0) :
    dual3X b (velu3X b (ω * x)) = ω * dual3X b (velu3X b x) ∧
    dual3Y b (velu3X b (ω * x)) (velu3Y b (ω * x) y) = dual3Y b (velu3X b x) (velu3Y b x y) := by
  have h1 := H2 b ω x y hω hx
  rw [h1.1, h1.2]
  exact dual3_phi_equivariant b ω (velu3X b x) (velu3Y b x y) hω hX h3

end ECDLP.R968J0
