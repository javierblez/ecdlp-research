import Mathlib.Tactic

/-!
# T-9911 (D-07): General Short-Weierstrass Degree-3 Vélu Isogeny in Lean 4

Machine-checks the general short-Weierstrass degree-3 Vélu isogeny
`φ : E_{a,b} → E_{a',b'}` over an arbitrary field `[Field K]` (and polynomial identities
over `[CommRing R]`) for a rational 3-torsion point `T = (x₀, y₀)` satisfying
`ψ₃(a, b, x₀) = 3*x₀^4 + 6*a*x₀^2 + 12*b*x₀ - a^2 = 0`:

1. **3-Torsion Characterization (`dblX_eq_iff_psi3`):**
   For `(2 : K) ≠ 0`, `y₀ ≠ 0`, `y₀^2 = x₀^3 + a*x₀ + b`, proves `x([2]T) = x₀ ↔ ψ₃(a, b, x₀) = 0`.
2. **Exact Cleared-Denominator Polynomial Identity & Curve Soundness (`velu3_poly_identity`,
   `velu3_curve_sound`):**
   Exact 6-term `CommRing` cofactor identity showing `φ(x, y) ∈ E_{a',b'}` for all `x ≠ x₀`.
3. **Negation-Equivariance (`velu3_neg_equiv`):**
   `φ(x, -y) = (φ_X(x), -φ_Y(x, y))`.
4. **Exact Kernel-Shift Invariance (`velu3_kernel_invariant`):**
   Proves `φ(P + T) = φ(P)` for `x ≠ x₀` and `x(P + T) ≠ x₀` via Vélu's symmetric
   fiber-sum identities `φ_X(P) = x(P) + x(P+T) + x(P-T) - 2*x₀`,
   `φ_Y(P) = y(P) + y(P+T) + y(P-T)` and the exact 3-cycle `(P+T)-T = P`, `(P+T)+T = P-T`.
5. **Exact `j = 0` Specializations (`velu3_j0_spec`, `velu3_j0_origin_spec`):**
   `a = 0, x₀^3 = -4*b → a' = -30*x₀^2, b' = 253*b, disc(E') = 9*disc(E)`, and
   `a = 0, x₀ = 0 → a' = 0, b' = -27*b, disc(E') = 729*disc(E)`.
6. **Exact General Discriminant Relation (`disc_velu3_domain`, `disc_velu3_codomain`,
   `disc_velu3_relation`):**
   With `g = 3*x₀^2 + a`, `h = x₀^2 + 3*a`, proves `16*x₀^2*disc(E) = g^3*h`,
   `16*x₀^2*disc(E') = 81*g*h^3`, and `g^2*disc(E') = 81*h^2*disc(E)`.
-/

namespace ECDLP.Velu3

/-- Short-Weierstrass curve predicate `E_{a,b} : y^2 = x^3 + a*x + b`. -/
def OnSW {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- 3-division polynomial `ψ₃(a, b, x₀) = 3*x₀^4 + 6*a*x₀^2 + 12*b*x₀ - a^2`. -/
def psi3 {R : Type*} [CommRing R] (a b x0 : R) : R :=
  3 * x0 ^ 4 + 6 * a * x0 ^ 2 + 12 * b * x0 - a ^ 2

/-- Discriminant quantity `4*a^3 + 27*b^2`. -/
def discSW {R : Type*} [CommRing R] (a b : R) : R :=
  4 * a ^ 3 + 27 * b ^ 2

/-- Vélu degree-3 auxiliary quantities `t`, `u`, `w` and codomain parameters `a'`, `b'`. -/
def veluT {R : Type*} [CommRing R] (a x0 : R) : R :=
  6 * x0 ^ 2 + 2 * a

def veluU {R : Type*} [CommRing R] (a b x0 : R) : R :=
  4 * (x0 ^ 3 + a * x0 + b)

def veluW {R : Type*} [CommRing R] (a b x0 : R) : R :=
  veluU a b x0 + x0 * veluT a x0

def veluA {R : Type*} [CommRing R] (a x0 : R) : R :=
  a - 5 * veluT a x0

def veluB {R : Type*} [CommRing R] (a b x0 : R) : R :=
  b - 7 * veluW a b x0

theorem veluA_explicit {R : Type*} [CommRing R] (a x0 : R) :
    veluA a x0 = -9 * a - 30 * x0 ^ 2 := by
  unfold veluA veluT
  ring

theorem veluB_explicit {R : Type*} [CommRing R] (a b x0 : R) :
    veluB a b x0 = -27 * b - 42 * a * x0 - 70 * x0 ^ 3 := by
  unfold veluB veluW veluU veluT
  ring

/-- Degree-3 Vélu isogeny `φ(x, y) = (phiX, phiY)` for `x ≠ x₀`. -/
def phiX {K : Type*} [Field K] (a b x0 x : K) : K :=
  x + veluT a x0 / (x - x0) + veluU a b x0 / (x - x0) ^ 2

def phiY {K : Type*} [Field K] (a b x0 x y : K) : K :=
  y * (1 - veluT a x0 / (x - x0) ^ 2 - 2 * veluU a b x0 / (x - x0) ^ 3)

/-- Affine doubling `x`-coordinate on `E_{a,b}`. -/
def dblX {K : Type*} [Field K] (a x y : K) : K :=
  ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x

/-- Affine chord-addition coordinates on `E_{a,b}`. -/
def addX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

def addY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) * (x1 - addX x1 y1 x2 y2) - y1

-- ============================================================================
-- Section 1: 3-Torsion Characterization x([2]T) = x₀ ↔ ψ₃(a, b, x₀) = 0
-- ============================================================================

/-- **Theorem 1 (3-Torsion Equivalence):**
For `T = (x₀, y₀)` on `E_{a,b}` with `(2 : K) ≠ 0` and `y₀ ≠ 0`,
`x([2]T) = x₀ ↔ ψ₃(a, b, x₀) = 0`. -/
theorem dblX_eq_iff_psi3 {K : Type*} [Field K] (a b x0 y0 : K)
    (h2 : (2 : K) ≠ 0) (hT : OnSW a b x0 y0) (hy0 : y0 ≠ 0) :
    dblX a x0 y0 = x0 ↔ psi3 a b x0 = 0 := by
  have h2y : 2 * y0 ≠ 0 := mul_ne_zero h2 hy0
  have h4y2 : (2 * y0) ^ 2 ≠ 0 := pow_ne_zero 2 h2y
  unfold OnSW at hT
  have hrel : (dblX a x0 y0 - x0) * (2 * y0) ^ 2 = -psi3 a b x0 := by
    unfold dblX psi3
    have hmul : ((3 * x0 ^ 2 + a) / (2 * y0)) ^ 2 * (2 * y0) ^ 2 = (3 * x0 ^ 2 + a) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ h4y2]
    linear_combination hmul - 12 * x0 * hT
  constructor
  · intro h
    have h0 : (dblX a x0 y0 - x0) * (2 * y0) ^ 2 = 0 := by rw [sub_eq_zero.mpr h, zero_mul]
    linear_combination hrel - h0
  · intro hpsi
    have h0 : (dblX a x0 y0 - x0) * (2 * y0) ^ 2 = 0 := by rw [hrel, hpsi, neg_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h4y2)

-- ============================================================================
-- Section 2: Cleared-Denominator Polynomial Identity & Curve Soundness
-- ============================================================================

/-- **Theorem 2a (Universal Cleared-Denominator Identity over `[CommRing R]`):**
Exact 6-term cofactor factorization of `φ_Y^2 - (φ_X^3 + a'*φ_X + b')` modulo `ψ₃(a, b, x₀)`. -/
theorem velu3_poly_identity {R : Type*} [CommRing R] (a b x0 x : R) :
    (x ^ 3 + a * x + b) * ((x - x0) ^ 3 - veluT a x0 * (x - x0) - 2 * veluU a b x0) ^ 2 -
      ((x * (x - x0) ^ 2 + veluT a x0 * (x - x0) + veluU a b x0) ^ 3 +
        veluA a x0 * (x * (x - x0) ^ 2 + veluT a x0 * (x - x0) + veluU a b x0) * (x - x0) ^ 4 +
        veluB a b x0 * (x - x0) ^ 6) =
      (-6 * (x - x0) ^ 5 + (4 * a + 12 * x0 ^ 2) * (x - x0) ^ 3 +
        12 * (x0 ^ 3 + a * x0 + b) * (x - x0) ^ 2) * psi3 a b x0 := by
  simp only [veluA, veluB, veluW, veluU, veluT, psi3]
  ring

/-- **Theorem 2b (General Short-Weierstrass Curve Soundness):**
For any `(x, y)` on `E_{a,b}` with `ψ₃(a, b, x₀) = 0` and `x ≠ x₀`,
`(phiX a b x0 x, phiY a b x0 x y)` lies on `E_{a',b'}`. -/
theorem velu3_curve_sound {K : Type*} [Field K] (a b x0 x y : K)
    (hP : OnSW a b x y) (hpsi : psi3 a b x0 = 0) (hne : x ≠ x0) :
    OnSW (veluA a x0) (veluB a b x0) (phiX a b x0 x) (phiY a b x0 x y) := by
  have hdx : x - x0 ≠ 0 := sub_ne_zero.mpr hne
  have hpoly := velu3_poly_identity a b x0 x
  rw [hpsi, mul_zero] at hpoly
  unfold OnSW at hP ⊢
  unfold phiX phiY
  field_simp [hdx]
  linear_combination
    ((x - x0) ^ 3 - veluT a x0 * (x - x0) - 2 * veluU a b x0) ^ 2 * hP + hpoly

-- ============================================================================
-- Section 3: Exact Negation-Equivariance
-- ============================================================================

/-- **Theorem 3 (Negation-Equivariance):** `φ(x, -y) = (φ_X(x), -φ_Y(x, y))`. -/
theorem velu3_neg_equiv {K : Type*} [Field K] (a b x0 x y : K) :
    phiX a b x0 x = phiX a b x0 x ∧
    phiY a b x0 x (-y) = -phiY a b x0 x y := by
  unfold phiY
  exact ⟨rfl, by ring⟩

-- ============================================================================
-- Section 4: Exact Kernel-Shift Invariance φ(P + T) = φ(P)
-- ============================================================================

/-- Vélu symmetric fiber sum for `φ_X`: `φ_X(P) = x(P) + x(P+T) + x(P-T) - 2*x₀`. -/
theorem phiX_eq_fiber_sum {K : Type*} [Field K] (a b x0 y0 x y : K)
    (hP : OnSW a b x y) (hT : OnSW a b x0 y0) (hne : x ≠ x0) :
    phiX a b x0 x = x + addX x y x0 y0 + addX x y x0 (-y0) - 2 * x0 := by
  have hdx : x - x0 ≠ 0 := sub_ne_zero.mpr hne
  have hneg : x0 - x = -(x - x0) := by ring
  unfold OnSW at hP hT
  unfold phiX addX veluT veluU
  rw [hneg]
  field_simp [hdx]
  linear_combination -2 * hP - 2 * hT

/-- Vélu symmetric fiber sum for `φ_Y`: `φ_Y(P) = y(P) + y(P+T) + y(P-T)`. -/
theorem phiY_eq_fiber_sum {K : Type*} [Field K] (a b x0 y0 x y : K)
    (hP : OnSW a b x y) (hT : OnSW a b x0 y0) (hne : x ≠ x0) :
    phiY a b x0 x y = y + addY x y x0 y0 + addY x y x0 (-y0) := by
  have hdx : x - x0 ≠ 0 := sub_ne_zero.mpr hne
  have hneg : x0 - x = -(x - x0) := by ring
  unfold OnSW at hP hT
  unfold phiY addY addX veluT veluU
  rw [hneg]
  field_simp [hdx]
  linear_combination 2 * y * hP + 6 * y * hT

/-- Chord-addition curve soundness: `P + Q` lies on `E_{a,b}` whenever `x₁ ≠ x₂`. -/
theorem chordAdd_sound {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (h1 : OnSW a b x1 y1) (h2 : OnSW a b x2 y2) (hne : x1 ≠ x2) :
    OnSW a b (addX x1 y1 x2 y2) (addY x1 y1 x2 y2) := by
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold OnSW at h1 h2 ⊢
  unfold addY addX
  generalize hs_def : (y2 - y1) / (x2 - x1) = s
  have hs : s * (x2 - x1) = y2 - y1 := by
    rw [← hs_def]
    exact div_mul_cancel₀ _ h21
  have hq : s ^ 2 * (x1 - x2) - 2 * s * y1 + x2 ^ 2 + x1 * x2 + x1 ^ 2 + a = 0 := by
    apply mul_left_cancel₀ h21
    linear_combination
      -(s * (x2 - x1) + (y2 - y1) + 2 * y1) * hs - h2 + h1
  linear_combination h1 + (x1 - (s ^ 2 - x1 - x2)) * hq

/-- Exact chord-addition inverse cancellation: `(P + T) + (-T) = P`. -/
theorem chordAdd_sub_cancel {K : Type*} [Field K] (x y x0 y0 : K)
    (hne : x ≠ x0) (hne1 : addX x y x0 y0 ≠ x0) :
    addX (addX x y x0 y0) (addY x y x0 y0) x0 (-y0) = x ∧
    addY (addX x y x0 y0) (addY x y x0 y0) x0 (-y0) = y := by
  have hdx : x0 - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdx1 : x0 - addX x y x0 y0 ≠ 0 := sub_ne_zero.mpr hne1.symm
  have haux : ∀ (s x1 y1 : K),
      s * (x0 - x) = y0 - y →
      x1 = s ^ 2 - x - x0 →
      y1 = s * (x - x1) - y →
      x0 - x1 ≠ 0 →
      addX x1 y1 x0 (-y0) = x ∧ addY x1 y1 x0 (-y0) = y := by
    intro s x1 y1 hs_mul hx1 hy1 hdx1'
    have hslope : (-y0 - y1) / (x0 - x1) = -s := by
      rw [div_eq_iff hdx1']
      linear_combination -hy1 + hs_mul
    have hback : addX x1 y1 x0 (-y0) = x := by
      unfold addX
      rw [hslope]
      linear_combination -hx1
    refine ⟨hback, ?_⟩
    unfold addY
    rw [hslope, hback]
    linear_combination -hy1
  exact haux ((y0 - y) / (x0 - x)) (addX x y x0 y0) (addY x y x0 y0)
    (div_mul_cancel₀ _ hdx) rfl rfl hdx1

private theorem chordAdd_twice_eq_sub_aux {K : Type*} [Field K]
    (a b x0 y0 x y x1 y1 xm ym z z1 zm s1 sm s2 : K)
    (hP : y ^ 2 = x ^ 3 + a * x + b)
    (hT : y0 ^ 2 = x0 ^ 3 + a * x0 + b)
    (hpsi : psi3 a b x0 = 0)
    (hz : z ≠ 0) (hz1 : z1 ≠ 0)
    (hz_def : z = x - x0) (hz1_def : z1 = x1 - x0) (hzm_def : zm = xm - x0)
    (hx1_def : x1 = s1 ^ 2 - x - x0)
    (hy1_def : y1 = s1 * (x - x1) - y)
    (hxm_def : xm = sm ^ 2 - x - x0)
    (hym_def : ym = sm * (x - xm) - y)
    (hs1_mul : s1 * z = y - y0)
    (hsm_rel : sm = s1 + 2 * y0 / z)
    (hs2_rel : s2 = -s1 - 2 * y0 / z1) :
    s2 ^ 2 - x1 - x0 = xm ∧ s2 * (x1 - xm) - y1 = ym := by
  -- Core linear identity: z * z1 + 2 * s1 * y0 = 3*x0^2 + a
  have hlin : z * z1 + 2 * s1 * y0 = 3 * x0 ^ 2 + a := by
    have hcurv : y ^ 2 - y0 ^ 2 = z * (z ^ 2 + 3 * x0 * z + 3 * x0 ^ 2 + a) := by
      rw [hz_def]
      linear_combination hP - hT
    have hcurv2 : y ^ 2 - y0 ^ 2 = s1 ^ 2 * z ^ 2 + 2 * s1 * y0 * z := by
      have hy : y = s1 * z + y0 := by linear_combination -hs1_mul
      rw [hy]
      ring
    have hz1_eq : z1 = s1 ^ 2 - z - 3 * x0 := by
      linear_combination hz1_def + hx1_def + hz_def
    have hmul_z : z * (z * z1 + 2 * s1 * y0) = z * (3 * x0 ^ 2 + a) := by
      linear_combination hcurv - hcurv2 + z ^ 2 * hz1_eq
    exact mul_left_cancel₀ hz hmul_z
  -- Core quadratic identity: z^2 * z1^2 + 4 * s1 * y0 * z * z1 + 4 * y0^2 * (z + z1) = 0
  have hquad : z ^ 2 * z1 ^ 2 + 4 * s1 * y0 * z * z1 + 4 * y0 ^ 2 * (z + z1) = 0 := by
    have hz1_eq : s1 ^ 2 = z + z1 + 3 * x0 := by
      linear_combination -hx1_def - hz1_def - hz_def
    unfold psi3 at hpsi
    linear_combination
      (z * z1 + 2 * s1 * y0 + 3 * x0 ^ 2 + a) * hlin -
      4 * y0 ^ 2 * hz1_eq - 12 * x0 * hT - hpsi
  have hzm_eq : zm = z1 + 4 * s1 * y0 / z + 4 * y0 ^ 2 / z ^ 2 := by
    have hs1_sq : s1 ^ 2 = z + z1 + 3 * x0 := by
      linear_combination -hx1_def - hz1_def - hz_def
    rw [hzm_def, hxm_def, hsm_rel]
    have hx_z : x = z + x0 := by linear_combination -hz_def
    rw [hx_z]
    field_simp [hz]
    linear_combination z ^ 2 * hs1_sq
  have hx_eq : s2 ^ 2 - x1 - x0 = xm := by
    rw [hs2_rel]
    apply sub_eq_zero.mp
    have hdiff : ((-s1 - 2 * y0 / z1) ^ 2 - x1 - x0) - xm =
        (z - z1) * (z ^ 2 * z1 ^ 2 + 4 * s1 * y0 * z * z1 + 4 * y0 ^ 2 * (z + z1)) /
          (z ^ 2 * z1 ^ 2) := by
      have hx1_z : x1 = z1 + x0 := by linear_combination -hz1_def
      have hxm_z : xm = zm + x0 := by linear_combination -hzm_def
      have hs1_sq : s1 ^ 2 = z + z1 + 3 * x0 := by
        linear_combination -hx1_def - hz1_def - hz_def
      rw [hx1_z, hxm_z, hzm_eq]
      field_simp [hz, hz1]
      linear_combination (z ^ 2 * z1 ^ 2) * hs1_sq
    rw [hdiff, hquad, mul_zero, zero_div]
  refine ⟨hx_eq, ?_⟩
  rw [hs2_rel, hym_def, hsm_rel]
  apply sub_eq_zero.mp
  have hy_sub : (-s1 - 2 * y0 / z1) * (x1 - xm) - y1 - ((s1 + 2 * y0 / z) * (x - xm) - y) =
      2 * (s1 * z + y0) * (z ^ 2 * z1 ^ 2 + 4 * s1 * y0 * z * z1 + 4 * y0 ^ 2 * (z + z1)) /
        (z ^ 3 * z1) := by
    have hx1_z : x1 = z1 + x0 := by linear_combination -hz1_def
    have hxm_z : xm = zm + x0 := by linear_combination -hzm_def
    have hx_z : x = z + x0 := by linear_combination -hz_def
    have hy1_z : y1 = -s1 * z1 - y0 := by
      rw [hy1_def, hx_z, hx1_z]
      linear_combination hs1_mul
    have hy_z : y = s1 * z + y0 := by linear_combination -hs1_mul
    rw [hx1_z, hxm_z, hx_z, hy1_z, hy_z, hzm_eq]
    field_simp [hz, hz1]
    ring
  rw [hy_sub, hquad, mul_zero, zero_div]

/-- Exact 3-cycle shift `(P + T) + T = P + (-T)` for a 3-torsion point `T = (x₀, y₀)`. -/
theorem chordAdd_twice_eq_sub {K : Type*} [Field K] (a b x0 y0 x y : K)
    (hP : OnSW a b x y) (hT : OnSW a b x0 y0) (hpsi : psi3 a b x0 = 0)
    (hne : x ≠ x0) (hne1 : addX x y x0 y0 ≠ x0) :
    addX (addX x y x0 y0) (addY x y x0 y0) x0 y0 = addX x y x0 (-y0) ∧
    addY (addX x y x0 y0) (addY x y x0 y0) x0 y0 = addY x y x0 (-y0) := by
  have hz : x - x0 ≠ 0 := sub_ne_zero.mpr hne
  have hz1 : addX x y x0 y0 - x0 ≠ 0 := sub_ne_zero.mpr hne1
  have hdx : x0 - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have hs1_mul : (y0 - y) / (x0 - x) * (x - x0) = y - y0 := by
    have h := div_mul_cancel₀ (y0 - y) hdx
    have hneg : x - x0 = -(x0 - x) := by ring
    rw [hneg, mul_neg, h]
    ring
  have hsm_rel : (-y0 - y) / (x0 - x) = (y0 - y) / (x0 - x) + 2 * y0 / (x - x0) := by
    have hneg : x0 - x = -(x - x0) := by ring
    rw [hneg]
    field_simp [hz]
    ring
  have hs2_rel :
      (y0 - addY x y x0 y0) / (x0 - addX x y x0 y0) =
        -((y0 - y) / (x0 - x)) - 2 * y0 / (addX x y x0 y0 - x0) := by
    have hneg1 : x0 - addX x y x0 y0 = -(addX x y x0 y0 - x0) := by ring
    have hnum : y0 - addY x y x0 y0 =
        2 * y0 + (y0 - y) / (x0 - x) * (addX x y x0 y0 - x0) := by
      unfold addY
      linear_combination -hs1_mul
    rw [hneg1, hnum]
    field_simp [hz1]
    ring
  have hmain := chordAdd_twice_eq_sub_aux a b x0 y0 x y
    (addX x y x0 y0) (addY x y x0 y0)
    (addX x y x0 (-y0)) (addY x y x0 (-y0))
    (x - x0) (addX x y x0 y0 - x0) (addX x y x0 (-y0) - x0)
    ((y0 - y) / (x0 - x)) ((-y0 - y) / (x0 - x))
    ((y0 - addY x y x0 y0) / (x0 - addX x y x0 y0))
    hP hT hpsi hz hz1 rfl rfl rfl rfl rfl rfl rfl hs1_mul hsm_rel hs2_rel
  have hx_eq : addX (addX x y x0 y0) (addY x y x0 y0) x0 y0 = addX x y x0 (-y0) := hmain.1
  refine ⟨hx_eq, ?_⟩
  change (y0 - addY x y x0 y0) / (x0 - addX x y x0 y0) *
      (addX x y x0 y0 - addX (addX x y x0 y0) (addY x y x0 y0) x0 y0) - addY x y x0 y0 =
      addY x y x0 (-y0)
  rw [hx_eq]
  exact hmain.2

/-- **Theorem 4 (Exact Kernel-Shift Invariance `φ(P + T) = φ(P)`):**
For `P = (x, y)` and 3-torsion `T = (x₀, y₀)` on `E_{a,b}` with `x ≠ x₀` and `x(P + T) ≠ x₀`,
`φ(P + T) = φ(P)`. -/
theorem velu3_kernel_invariant {K : Type*} [Field K] (a b x0 y0 x y : K)
    (hP : OnSW a b x y) (hT : OnSW a b x0 y0) (hpsi : psi3 a b x0 = 0)
    (hne : x ≠ x0) (hne1 : addX x y x0 y0 ≠ x0) :
    phiX a b x0 (addX x y x0 y0) = phiX a b x0 x ∧
    phiY a b x0 (addX x y x0 y0) (addY x y x0 y0) = phiY a b x0 x y := by
  have hP1 : OnSW a b (addX x y x0 y0) (addY x y x0 y0) := chordAdd_sound a b x y x0 y0 hP hT hne
  have hsub := chordAdd_sub_cancel x y x0 y0 hne hne1
  have htwice := chordAdd_twice_eq_sub a b x0 y0 x y hP hT hpsi hne hne1
  constructor
  · rw [phiX_eq_fiber_sum a b x0 y0 (addX x y x0 y0) (addY x y x0 y0) hP1 hT hne1]
    rw [phiX_eq_fiber_sum a b x0 y0 x y hP hT hne]
    rw [htwice.1, hsub.1]
    ring
  · rw [phiY_eq_fiber_sum a b x0 y0 (addX x y x0 y0) (addY x y x0 y0) hP1 hT hne1]
    rw [phiY_eq_fiber_sum a b x0 y0 x y hP hT hne]
    rw [htwice.2, hsub.2]
    ring

-- ============================================================================
-- Section 5: Exact j = 0 Specializations
-- ============================================================================

/-- **Theorem 5a (`j = 0` Nonzero 3-Torsion Specialization):**
When `a = 0` and `x₀^3 = -4*b`, `ψ₃(0, b, x₀) = 0`, `a' = -30*x₀^2`, `b' = 253*b`,
and `discSW a' b' = 9 * discSW 0 b`. -/
theorem velu3_j0_spec {R : Type*} [CommRing R] (b x0 : R) (hx0 : x0 ^ 3 = -4 * b) :
    psi3 (0 : R) b x0 = 0 ∧
    veluA (0 : R) x0 = -30 * x0 ^ 2 ∧
    veluB (0 : R) b x0 = 253 * b ∧
    discSW (veluA (0 : R) x0) (veluB (0 : R) b x0) = 9 * discSW (0 : R) b := by
  have ha' : veluA (0 : R) x0 = -30 * x0 ^ 2 := by
    rw [veluA_explicit]; ring
  have hb' : veluB (0 : R) b x0 = 253 * b := by
    rw [veluB_explicit]; linear_combination -70 * hx0
  refine ⟨?_, ha', hb', ?_⟩
  · unfold psi3; linear_combination 3 * x0 * hx0
  · rw [ha', hb']
    unfold discSW
    have hx6 : x0 ^ 6 = 16 * b ^ 2 := by
      calc x0 ^ 6 = (x0 ^ 3) ^ 2 := by ring
        _ = (-4 * b) ^ 2 := by rw [hx0]
        _ = 16 * b ^ 2 := by ring
    linear_combination -108000 * hx6

/-- **Theorem 5b (`j = 0` Origin 3-Torsion Specialization `x₀ = 0, a = 0`):**
`a' = 0`, `b' = -27*b`, and `discSW 0 (-27*b) = 729 * discSW 0 b`. -/
theorem velu3_j0_origin_spec {R : Type*} [CommRing R] (b : R) :
    psi3 (0 : R) b (0 : R) = 0 ∧
    veluA (0 : R) (0 : R) = 0 ∧
    veluB (0 : R) b (0 : R) = -27 * b ∧
    discSW (veluA (0 : R) (0 : R)) (veluB (0 : R) b (0 : R)) = 729 * discSW (0 : R) b := by
  unfold psi3 veluA veluB veluW veluU veluT discSW
  exact ⟨by ring, by ring, by ring, by ring⟩

-- ============================================================================
-- Section 6: Exact General Discriminant Factorization & Relation
-- ============================================================================

/-- **Theorem 6a (Domain Discriminant Factorization modulo `ψ₃`):**
With `g = 3*x₀^2 + a`, `h = x₀^2 + 3*a`, whenever `ψ₃(a, b, x₀) = 0`,
`16 * x₀^2 * discSW a b = g^3 * h`. -/
theorem disc_velu3_domain {R : Type*} [CommRing R] (a b x0 : R)
    (hpsi : psi3 a b x0 = 0) :
    16 * x0 ^ 2 * discSW a b = (3 * x0 ^ 2 + a) ^ 3 * (x0 ^ 2 + 3 * a) := by
  unfold discSW
  unfold psi3 at hpsi
  linear_combination (36 * b * x0 - 18 * a * x0 ^ 2 + 3 * a ^ 2 - 9 * x0 ^ 4) * hpsi

/-- **Theorem 6b (Codomain Discriminant Factorization modulo `ψ₃`):**
Whenever `ψ₃(a, b, x₀) = 0`,
`16 * x₀^2 * discSW (veluA a x0) (veluB a b x0) = 81 * (3*x₀^2 + a) * (x₀^2 + 3*a)^3`. -/
theorem disc_velu3_codomain {R : Type*} [CommRing R] (a b x0 : R)
    (hpsi : psi3 a b x0 = 0) :
    16 * x0 ^ 2 * discSW (veluA a x0) (veluB a b x0) =
      81 * (3 * x0 ^ 2 + a) * (x0 ^ 2 + 3 * a) ^ 3 := by
  unfold discSW veluA veluB veluW veluU veluT
  unfold psi3 at hpsi
  linear_combination (26244 * b * x0 + 68526 * a * x0 ^ 2 + 2187 * a ^ 2 + 129519 * x0 ^ 4) * hpsi

/-- **Theorem 6c (Exact General Discriminant Relation `E_{a,b} → E_{a',b'}`):**
Over any `[Field K]` with `(2 : K) ≠ 0`, `x₀ ≠ 0`, and `ψ₃(a, b, x₀) = 0`,
`(3*x₀^2 + a)^2 * discSW (veluA a x0) (veluB a b x0) = 81 * (x₀^2 + 3*a)^2 * discSW a b`. -/
theorem disc_velu3_relation {K : Type*} [Field K] (a b x0 : K)
    (h2 : (2 : K) ≠ 0) (hx0 : x0 ≠ 0) (hpsi : psi3 a b x0 = 0) :
    (3 * x0 ^ 2 + a) ^ 2 * discSW (veluA a x0) (veluB a b x0) =
      81 * (x0 ^ 2 + 3 * a) ^ 2 * discSW a b := by
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 * 2 * 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2
  have h16x : 16 * x0 ^ 2 ≠ 0 := mul_ne_zero h16 (pow_ne_zero 2 hx0)
  have hd1 := disc_velu3_domain a b x0 hpsi
  have hd2 := disc_velu3_codomain a b x0 hpsi
  apply mul_left_cancel₀ h16x
  calc 16 * x0 ^ 2 * ((3 * x0 ^ 2 + a) ^ 2 * discSW (veluA a x0) (veluB a b x0))
      = (3 * x0 ^ 2 + a) ^ 2 * (16 * x0 ^ 2 * discSW (veluA a x0) (veluB a b x0)) := by ring
    _ = (3 * x0 ^ 2 + a) ^ 2 * (81 * (3 * x0 ^ 2 + a) * (x0 ^ 2 + 3 * a) ^ 3) := by rw [hd2]
    _ = 81 * (x0 ^ 2 + 3 * a) ^ 2 * ((3 * x0 ^ 2 + a) ^ 3 * (x0 ^ 2 + 3 * a)) := by ring
    _ = 81 * (x0 ^ 2 + 3 * a) ^ 2 * (16 * x0 ^ 2 * discSW a b) := by rw [← hd1]
    _ = 16 * x0 ^ 2 * (81 * (x0 ^ 2 + 3 * a) ^ 2 * discSW a b) := by ring

end ECDLP.Velu3
