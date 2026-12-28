import Mathlib.Tactic

/-!
# T-9950 (Wave R992 Step 1 on `T-0104`): Machine-Checked `τ = φ - φ²` Chord Identity & Isogeny Soundness

Proves over arbitrary commutative rings `[CommRing R]` and fields `[Field K]` for
`j = 0` CM elliptic curves `E_b : y^2 = x^3 + b` with primitive cube root of unity
`β^2 + β + 1 = 0` and `δ = β - β^2`:

1. **Eisenstein Cube-Root Identities (`eisenstein_identities`, `delta_ne_zero`):**
   `β^3 = 1`, `δ = 2*β + 1`, `δ^2 = -3`, `δ^3 = -3*δ`, `δ^6 = -27`, and `δ ≠ 0`
   whenever `(3 : K) ≠ 0`.
2. **Cleared-Denominator & Rational Isogeny Soundness (`tau_poly_identity`, `tau_curve_sound`):**
   Proves `OnJ0 b (tauX b (β - β^2) x) (tauY b (β - β^2) x y)` for all `(x, y)` on `E_b`
   with `(3 : K) ≠ 0`, `β^2 + β + 1 = 0`, and `x ≠ 0`.
3. **Exact Affine Chord-Tangent Identity (`tau_eq_chord_phi_sub_phi2`):**
   Proves `tau(x, y) = chordAdd (β * x, y) (β^2 * x, -y) = φ(P) - φ²(P)` identically
   for all `(x, y)` on `E_b` with `x ≠ 0`.
4. **Endomorphism Equivariance & Kernel Locus (`tau_neg_equiv`, `tau_phi_comm`,
   `tau_kernel_x_zero`):**
   Proves `τ(-P) = -τ(P)`, `τ(φ(P)) = φ(τ(P))`, and `φ(0, y) = φ²(0, y)` on the
   3-torsion kernel locus `x = 0`.
-/

namespace ECDLP.R992.TauChord

/-- `j = 0` short-Weierstrass curve predicate `E_b : y^2 = x^3 + b`. -/
def OnJ0 {R : Type*} [CommRing R] (b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Order-3 CM endomorphism `φ(x, y) = (β * x, y)`. -/
def phiX {R : Type*} [CommRing R] (β x : R) : R :=
  β * x

/-- Affine chord addition `(x₁, y₁) + (x₂, y₂)` on `E_b`. -/
def chordAddX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

def chordAddY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) * (x1 - chordAddX x1 y1 x2 y2) - y1

/-- Explicit degree-3 CM self-endomorphism `τ = φ - φ² : E_b → E_b` (`δ = β - β²`). -/
def tauX {K : Type*} [Field K] (b δ x : K) : K :=
  (x ^ 3 + 4 * b) / (δ ^ 2 * x ^ 2)

def tauY {K : Type*} [Field K] (b δ x y : K) : K :=
  y * (x ^ 3 - 8 * b) / (δ ^ 3 * x ^ 3)

-- ============================================================================
-- Section 1: Eisenstein Cube-Root Identities
-- ============================================================================

/-- **Theorem 1a (Eisenstein Cube-Root Identities over `[CommRing R]`):**
From `β^2 + β + 1 = 0`, deduces `β^3 = 1`, `β - β^2 = 2*β + 1`, `(β - β^2)^2 = -3`,
`(β - β^2)^3 = -3*(β - β^2)`, and `(β - β^2)^6 = -27`. -/
theorem eisenstein_identities {R : Type*} [CommRing R] (β : R) (hβ : β ^ 2 + β + 1 = 0) :
    β ^ 3 = 1 ∧
    β - β ^ 2 = 2 * β + 1 ∧
    (β - β ^ 2) ^ 2 = -3 ∧
    (β - β ^ 2) ^ 3 = -3 * (β - β ^ 2) ∧
    (β - β ^ 2) ^ 6 = -27 := by
  have hβ3 : β ^ 3 = 1 := by linear_combination (β - 1) * hβ
  have hlin : β - β ^ 2 = 2 * β + 1 := by linear_combination -hβ
  have hsq : (β - β ^ 2) ^ 2 = -3 := by linear_combination (β ^ 2 - 3 * β + 3) * hβ
  have hcube : (β - β ^ 2) ^ 3 = -3 * (β - β ^ 2) := by
    calc (β - β ^ 2) ^ 3 = (β - β ^ 2) ^ 2 * (β - β ^ 2) := by ring
      _ = -3 * (β - β ^ 2) := by rw [hsq]
  have h6 : (β - β ^ 2) ^ 6 = -27 := by
    calc (β - β ^ 2) ^ 6 = ((β - β ^ 2) ^ 2) ^ 3 := by ring
      _ = (-3) ^ 3 := by rw [hsq]
      _ = -27 := by ring
  exact ⟨hβ3, hlin, hsq, hcube, h6⟩

/-- **Theorem 1b (Non-vanishing in `char K ≠ 3`):**
If `(3 : K) ≠ 0` and `β^2 + β + 1 = 0`, then `β ≠ 0`, `β - β^2 ≠ 0`, and `β^2 - β ≠ 0`. -/
theorem delta_ne_zero {K : Type*} [Field K] (β : K) (h3 : (3 : K) ≠ 0)
    (hβ : β ^ 2 + β + 1 = 0) :
    β ≠ 0 ∧ β - β ^ 2 ≠ 0 ∧ β ^ 2 - β ≠ 0 := by
  have hsq := (eisenstein_identities β hβ).2.2.1
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ
    norm_num at hβ
  have hd : β - β ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hsq
    exact h3 (by linear_combination hsq)
  have hd' : β ^ 2 - β ≠ 0 := by
    intro h0
    exact hd (by linear_combination -h0)
  exact ⟨hβ0, hd, hd'⟩

-- ============================================================================
-- Section 2: Isogeny Curve Soundness of φ, -φ², and τ : E_b → E_b
-- ============================================================================

/-- Both `φ(x, y) = (β*x, y)` and `-φ²(x, y) = (β²*x, -y)` lie on `E_b`. -/
theorem phi_and_neg_phi2_sound {R : Type*} [CommRing R] (b β x y : R)
    (hβ : β ^ 2 + β + 1 = 0) (hP : OnJ0 b x y) :
    OnJ0 b (β * x) y ∧ OnJ0 b (β ^ 2 * x) (-y) := by
  have hβ3 := (eisenstein_identities β hβ).1
  unfold OnJ0 at hP ⊢
  constructor
  · linear_combination hP - x ^ 3 * hβ3
  · linear_combination hP - x ^ 3 * (β ^ 3 + 1) * hβ3

/-- **Theorem 2a (Universal Cleared-Denominator Polynomial Identity over `[CommRing R]`):**
`y²*(x³ - 8b)² - ((x³ + 4b)³ - 27*b*x⁶) = (x³ - 8b)² * (y² - (x³ + b))`. -/
theorem tau_poly_identity {R : Type*} [CommRing R] (b x y : R) :
    y ^ 2 * (x ^ 3 - 8 * b) ^ 2 - ((x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6) =
      (x ^ 3 - 8 * b) ^ 2 * (y ^ 2 - (x ^ 3 + b)) := by
  ring

/-- **Theorem 2b (Exact Self-Isogeny Curve Soundness `τ : E_b → E_b`):**
Over any `[Field K]` with `(3 : K) ≠ 0`, `β^2 + β + 1 = 0`, `x ≠ 0`, and `OnJ0 b x y`,
`τ(x, y)` lies on `E_b`. -/
theorem tau_curve_sound {K : Type*} [Field K] (b β x y : K)
    (h3 : (3 : K) ≠ 0) (hβ : β ^ 2 + β + 1 = 0) (hx : x ≠ 0) (hP : OnJ0 b x y) :
    OnJ0 b (tauX b (β - β ^ 2) x) (tauY b (β - β ^ 2) x y) := by
  have hid := eisenstein_identities β hβ
  have hd6 : (β - β ^ 2) ^ 6 = -27 := hid.2.2.2.2
  have h27 : (27 : K) ≠ 0 := by
    rw [show (27 : K) = 3 * 3 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero h3 h3) h3
  unfold OnJ0 at hP ⊢
  unfold tauX tauY
  have hlhs : (y * (x ^ 3 - 8 * b) / ((β - β ^ 2) ^ 3 * x ^ 3)) ^ 2 =
      -(y ^ 2 * (x ^ 3 - 8 * b) ^ 2) / (27 * x ^ 6) := by
    have hpow : ((β - β ^ 2) ^ 3 * x ^ 3) ^ 2 = (β - β ^ 2) ^ 6 * x ^ 6 := by ring
    rw [div_pow, hpow, hd6]
    field_simp [h27, hx]
  have hrhs : ((x ^ 3 + 4 * b) / ((β - β ^ 2) ^ 2 * x ^ 2)) ^ 3 + b =
      -((x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6) / (27 * x ^ 6) := by
    have hpow : ((β - β ^ 2) ^ 2 * x ^ 2) ^ 3 = (β - β ^ 2) ^ 6 * x ^ 6 := by ring
    rw [div_pow, hpow, hd6]
    field_simp [h27, hx]
    ring
  rw [hlhs, hrhs]
  have hpoly := tau_poly_identity b x y
  have hzero : y ^ 2 * (x ^ 3 - 8 * b) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
    linear_combination hpoly + (x ^ 3 - 8 * b) ^ 2 * hP
  rw [hzero]

-- ============================================================================
-- Section 3: Exact Affine Chord-Tangent Identity τ(P) = φ(P) - φ²(P)
-- ============================================================================

/-- **Theorem 3 (Exact Affine Chord Identity `τ(P) = φ(P) + (-φ²(P))`):**
Over any `[Field K]` with `(3 : K) ≠ 0`, `β^2 + β + 1 = 0`, `x ≠ 0`, and `OnJ0 b x y`,
`τ(x, y) = chordAdd (β * x, y) (β^2 * x, -y)`. -/
theorem tau_eq_chord_phi_sub_phi2 {K : Type*} [Field K] (b β x y : K)
    (h3 : (3 : K) ≠ 0) (hβ : β ^ 2 + β + 1 = 0) (hx : x ≠ 0) (hP : OnJ0 b x y) :
    tauX b (β - β ^ 2) x = chordAddX (β * x) y (β ^ 2 * x) (-y) ∧
    tauY b (β - β ^ 2) x y = chordAddY (β * x) y (β ^ 2 * x) (-y) := by
  have hid := eisenstein_identities β hβ
  have hlin : β - β ^ 2 = 2 * β + 1 := hid.2.1
  have hsq : (β - β ^ 2) ^ 2 = -3 := hid.2.2.1
  have hcube : (β - β ^ 2) ^ 3 = -3 * (β - β ^ 2) := hid.2.2.2.1
  have hne := delta_ne_zero β h3 hβ
  have hd : β - β ^ 2 ≠ 0 := hne.2.1
  have hslope : (-y - y) / (β ^ 2 * x - β * x) = 2 * y / ((β - β ^ 2) * x) := by
    have hneg : β ^ 2 * x - β * x = -((β - β ^ 2) * x) := by ring
    rw [hneg]
    field_simp [hd, hx]
    ring
  unfold OnJ0 at hP
  have hx_eq : tauX b (β - β ^ 2) x = chordAddX (β * x) y (β ^ 2 * x) (-y) := by
    unfold tauX chordAddX
    rw [hslope]
    have hsq_div : (2 * y / ((β - β ^ 2) * x)) ^ 2 = 4 * y ^ 2 / (-3 * x ^ 2) := by
      rw [div_pow]
      have : ((β - β ^ 2) * x) ^ 2 = (β - β ^ 2) ^ 2 * x ^ 2 := by ring
      rw [this, hsq]
      ring
    rw [hsq_div, hsq]
    field_simp [h3, hx]
    linear_combination 4 * hP + 3 * x ^ 3 * hβ
  refine ⟨hx_eq, ?_⟩
  unfold chordAddY
  rw [← hx_eq, hslope]
  unfold tauX tauY
  have h2b1 : 2 * β + 1 ≠ 0 := by rw [← hlin]; exact hd
  rw [hsq, hcube, hlin]
  field_simp [h3, h2b1, hx]
  ring

-- ============================================================================
-- Section 4: Endomorphism Equivariance & 3-Torsion Kernel Locus
-- ============================================================================

/-- Negation-equivariance: `τ(x, -y) = (τ_X(x), -τ_Y(x, y))`. -/
theorem tau_neg_equiv {K : Type*} [Field K] (b δ x y : K) :
    tauX b δ x = tauX b δ x ∧ tauY b δ x (-y) = -tauY b δ x y := by
  unfold tauY
  exact ⟨rfl, by ring⟩

/-- Exact `φ`-commutation: `τ(φ(P)) = φ(τ(P))`. -/
theorem tau_phi_comm {K : Type*} [Field K] (b β δ x y : K)
    (hβ : β ^ 2 + β + 1 = 0) (hx : x ≠ 0) :
    tauX b δ (β * x) = β * tauX b δ x ∧ tauY b δ (β * x) y = tauY b δ x y := by
  have hβ3 : β ^ 3 = 1 := (eisenstein_identities β hβ).1
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ
    norm_num at hβ
  by_cases hd0 : δ = 0
  · subst hd0
    unfold tauX tauY
    simp
  · constructor
    · unfold tauX
      rw [mul_pow, hβ3, one_mul]
      field_simp [hd0, hx, hβ0]
      rw [hβ3, mul_one]
    · unfold tauY
      rw [mul_pow, hβ3, one_mul]

/-- Kernel locus at `x = 0`: `φ(0, y) = (0, y) = φ²(0, y)`, so `φ(P) - φ²(P) = O`. -/
theorem tau_kernel_x_zero {R : Type*} [CommRing R] (β y : R) :
    phiX β 0 = 0 ∧ phiX β (phiX β 0) = 0 ∧ (phiX β 0, y) = (phiX β (phiX β 0), y) := by
  unfold phiX
  simp

end ECDLP.R992.TauChord
