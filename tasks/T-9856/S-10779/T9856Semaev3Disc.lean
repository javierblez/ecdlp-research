import Mathlib.Tactic

/-!
# T-9856 (D-10): Exact Discriminant Factorization and Two-Root Splitting of Semaev's `S₃`

Machine-checks over arbitrary commutative rings `[CommRing R]`, integral domains
`[CommRing R] [IsDomain R]`, and fields `[Field K]`:

1. **Exact Discriminant Factorization (`discS3_eq`):**
   `A₁² - 4 * A₂ * A₀ = 16 * (x₁³ + a*x₁ + b) * (x₂³ + a*x₂ + b)` over `[CommRing R]`.
2. **2-Torsion Double-Root Characterization (`discS3_eq_zero_iff`):**
   Over `[CommRing R] [IsDomain R]` with `(2 : R) ≠ 0`,
   `A₁² - 4 * A₂ * A₀ = 0 ↔ x₁³ + a*x₁ + b = 0 ∨ x₂³ + a*x₂ + b = 0`.
3. **Exact Two-Root Splitting on Curve Points (`S3_two_root_splitting`,
   `S3_two_root_splitting_and_double_root`):**
   Over `[Field K]` with `(2 : K) ≠ 0`, for `P₁ = (x₁, y₁)` and `P₂ = (x₂, y₂)` on
   `y² = x³ + a*x + b` with `x₁ ≠ x₂`,
   `S₃(a, b; x₁, x₂, x₃) = (x₁ - x₂)² * (x₃ - x₊) * (x₃ - x₋)` for all `x₃ : K`,
   together with Vieta sum/product formulas, root vanishing, `S₃` symmetry, and the
   exact double-root equivalence `x₊ = x₋ ↔ y₁ = 0 ∨ y₂ = 0`.
-/

namespace ECDLP.Semaev3Disc

/-- Quadratic leading coefficient `A₂ = (x₁ - x₂)²` of `S₃` in `x₃`. -/
def coeffA2 {R : Type*} [CommRing R] (x1 x2 : R) : R :=
  (x1 - x2) ^ 2

/-- Linear coefficient `A₁ = -2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b)` of `S₃` in `x₃`. -/
def coeffA1 {R : Type*} [CommRing R] (a b x1 x2 : R) : R :=
  -2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)

/-- Constant coefficient `A₀ = (x₁ * x₂ - a)² - 4 * b * (x₁ + x₂)` of `S₃` in `x₃`. -/
def coeffA0 {R : Type*} [CommRing R] (a b x1 x2 : R) : R :=
  (x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)

/-- Semaev's third summation polynomial `S₃(a, b; x₁, x₂, x₃) = A₂*x₃² + A₁*x₃ + A₀`. -/
def S3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  coeffA2 x1 x2 * x3 ^ 2 + coeffA1 a b x1 x2 * x3 + coeffA0 a b x1 x2

/-- Discriminant of `S₃` as a quadratic in `x₃`: `Δ_{x₃}(S₃) = A₁² - 4 * A₂ * A₀`. -/
def discS3 {R : Type*} [CommRing R] (a b x1 x2 : R) : R :=
  coeffA1 a b x1 x2 ^ 2 - 4 * coeffA2 x1 x2 * coeffA0 a b x1 x2

/-- `x`-coordinate of `P₁ + P₂` on `y² = x³ + a*x + b` for `x₁ ≠ x₂`. -/
def xPlus {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

/-- `x`-coordinate of `P₁ - P₂` on `y² = x³ + a*x + b` for `x₁ ≠ x₂`. -/
def xMinus {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

-- ============================================================================
-- Section 1: Exact Discriminant Factorization over [CommRing R]
-- ============================================================================

/-- **Theorem 1 (Exact Discriminant Factorization):**
Over any `CommRing R`, `A₁² - 4 * A₂ * A₀ = 16 * (x₁³ + a*x₁ + b) * (x₂³ + a*x₂ + b)`. -/
theorem discS3_eq {R : Type*} [CommRing R] (a b x1 x2 : R) :
    discS3 a b x1 x2 = 16 * (x1 ^ 3 + a * x1 + b) * (x2 ^ 3 + a * x2 + b) := by
  unfold discS3 coeffA2 coeffA1 coeffA0
  ring

/-- `S₃` is symmetric in its three variables (`S₃(x₁, x₂, x₃) = S₃(x₂, x₁, x₃)`). -/
theorem S3_symm_12 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    S3 a b x1 x2 x3 = S3 a b x2 x1 x3 := by
  unfold S3 coeffA2 coeffA1 coeffA0
  ring

/-- `S₃` is symmetric in its last two variables (`S₃(x₁, x₂, x₃) = S₃(x₁, x₃, x₂)`). -/
theorem S3_symm_23 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    S3 a b x1 x2 x3 = S3 a b x1 x3 x2 := by
  unfold S3 coeffA2 coeffA1 coeffA0
  ring

-- ============================================================================
-- Section 2: 2-Torsion Double-Root Characterization over Integral Domains
-- ============================================================================

/-- **Theorem 2 (2-Torsion Double-Root Characterization):**
Over any integral domain `R` with `(2 : R) ≠ 0`,
`Δ_{x₃}(S₃) = 0 ↔ x₁³ + a*x₁ + b = 0 ∨ x₂³ + a*x₂ + b = 0`. -/
theorem discS3_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] (a b x1 x2 : R)
    (h2 : (2 : R) ≠ 0) :
    discS3 a b x1 x2 = 0 ↔ x1 ^ 3 + a * x1 + b = 0 ∨ x2 ^ 3 + a * x2 + b = 0 := by
  rw [discS3_eq]
  have h16 : (16 : R) ≠ 0 := by
    have hEq : (16 : R) = 2 * 2 * 2 * 2 := by norm_num
    rw [hEq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2
  simp [mul_eq_zero, h16]

-- ============================================================================
-- Section 3: Vieta Identities & Exact Two-Root Splitting on Curve Points
-- ============================================================================

/-- Vieta sum identity: `(x₁ - x₂)² * (x₊ + x₋) = -A₁(a, b, x₁, x₂)`. -/
theorem vieta_sum {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x1 ≠ x2) :
    coeffA2 x1 x2 * (xPlus x1 y1 x2 y2 + xMinus x1 y1 x2 y2) = -coeffA1 a b x1 x2 := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have hneg : x2 - x1 = -(x1 - x2) := by ring
  unfold coeffA2 coeffA1 xPlus xMinus
  rw [hneg]
  field_simp [h12]
  linear_combination 2 * h1 + 2 * h2

/-- Vieta product identity: `(x₁ - x₂)² * (x₊ * x₋) = A₀(a, b, x₁, x₂)`. -/
theorem vieta_prod {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x1 ≠ x2) :
    coeffA2 x1 x2 * (xPlus x1 y1 x2 y2 * xMinus x1 y1 x2 y2) = coeffA0 a b x1 x2 := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have hneg : x2 - x1 = -(x1 - x2) := by ring
  have hdiff : y2 ^ 2 - y1 ^ 2 = (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) := by
    linear_combination h2 - h1
  unfold coeffA2 coeffA0 xPlus xMinus
  rw [hneg]
  field_simp [h12]
  have hdiff' : y2 ^ 2 - y1 ^ 2 = -(x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) := by
    linear_combination hdiff
  linear_combination
    ((y2 ^ 2 - y1 ^ 2) - (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a)) * hdiff' -
    2 * (x1 + x2) * (x1 - x2) ^ 2 * (h1 + h2)

/-- **Theorem 3a (Exact Two-Root Splitting on Curve Points):**
For curve points `P₁ = (x₁, y₁)` and `P₂ = (x₂, y₂)` with `x₁ ≠ x₂`,
`S₃(a, b; x₁, x₂, x₃) = (x₁ - x₂)² * (x₃ - x₊) * (x₃ - x₋)` for all `x₃ : K`. -/
theorem S3_two_root_splitting {K : Type*} [Field K] (a b x1 y1 x2 y2 x3 : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x1 ≠ x2) :
    S3 a b x1 x2 x3 = (x1 - x2) ^ 2 * (x3 - xPlus x1 y1 x2 y2) * (x3 - xMinus x1 y1 x2 y2) := by
  have hsum := vieta_sum a b x1 y1 x2 y2 h1 h2 hne
  have hprod := vieta_prod a b x1 y1 x2 y2 h1 h2 hne
  unfold S3 coeffA2 at hsum hprod ⊢
  linear_combination x3 * hsum - hprod

/-- Exact root difference: `(x₁ - x₂)² * (x₋ - x₊) = 4 * y₁ * y₂`. -/
theorem xMinus_sub_xPlus {K : Type*} [Field K] (x1 y1 x2 y2 : K) (hne : x1 ≠ x2) :
    (x1 - x2) ^ 2 * (xMinus x1 y1 x2 y2 - xPlus x1 y1 x2 y2) = 4 * y1 * y2 := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have hneg : x2 - x1 = -(x1 - x2) := by ring
  unfold xMinus xPlus
  rw [hneg]
  field_simp [h12]
  ring

/-- Double-root equivalence: over `[Field K]` with `(2 : K) ≠ 0`, `x₊ = x₋ ↔ y₁ = 0 ∨ y₂ = 0`. -/
theorem xPlus_eq_xMinus_iff {K : Type*} [Field K] (x1 y1 x2 y2 : K)
    (hchar2 : (2 : K) ≠ 0) (hne : x1 ≠ x2) :
    xPlus x1 y1 x2 y2 = xMinus x1 y1 x2 y2 ↔ y1 = 0 ∨ y2 = 0 := by
  have h12_sq : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero hchar2 hchar2
  have hrel := xMinus_sub_xPlus x1 y1 x2 y2 hne
  constructor
  · intro heq
    have h0 : 4 * y1 * y2 = 0 := by
      rw [← hrel, heq, sub_self, mul_zero]
    rcases mul_eq_zero.mp h0 with h4y1 | hy2
    · exact Or.inl ((mul_eq_zero.mp h4y1).resolve_left h4)
    · exact Or.inr hy2
  · intro h0
    have hrhs : (x1 - x2) ^ 2 * (xMinus x1 y1 x2 y2 - xPlus x1 y1 x2 y2) = 0 := by
      rw [hrel]
      rcases h0 with rfl | rfl <;> ring
    have hsub : xMinus x1 y1 x2 y2 - xPlus x1 y1 x2 y2 = 0 :=
      (mul_eq_zero.mp hrhs).resolve_left h12_sq
    exact (sub_eq_zero.mp hsub).symm

/-- **Theorem 3b (Combined Two-Root Splitting & Double-Root Equivalence for `char K ≠ 2`):**
For curve points `P₁ = (x₁, y₁)`, `P₂ = (x₂, y₂)` over `[Field K]` with `(2 : K) ≠ 0` and
`x₁ ≠ x₂`, `S₃(a, b; x₁, x₂, x₃)` splits into `(x₁ - x₂)² * (x₃ - x₊) * (x₃ - x₋)` for all
`x₃ : K`, and the two roots coincide (`x₊ = x₋`) iff `y₁ = 0 ∨ y₂ = 0`. -/
theorem S3_two_root_splitting_and_double_root {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (hchar2 : (2 : K) ≠ 0)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x1 ≠ x2) :
    (∀ x3 : K, S3 a b x1 x2 x3 =
      (x1 - x2) ^ 2 * (x3 - xPlus x1 y1 x2 y2) * (x3 - xMinus x1 y1 x2 y2)) ∧
    (xPlus x1 y1 x2 y2 = xMinus x1 y1 x2 y2 ↔ y1 = 0 ∨ y2 = 0) :=
  ⟨fun x3 => S3_two_root_splitting a b x1 y1 x2 y2 x3 h1 h2 hne,
   xPlus_eq_xMinus_iff x1 y1 x2 y2 hchar2 hne⟩

/-- `S₃` vanishes at `x₃ = x(P₁ + P₂)` and `x₃ = x(P₁ - P₂)`. -/
theorem S3_vanishes_at_roots {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x1 ≠ x2) :
    S3 a b x1 x2 (xPlus x1 y1 x2 y2) = 0 ∧
    S3 a b x1 x2 (xMinus x1 y1 x2 y2) = 0 := by
  constructor
  · rw [S3_two_root_splitting a b x1 y1 x2 y2 (xPlus x1 y1 x2 y2) h1 h2 hne]
    ring
  · rw [S3_two_root_splitting a b x1 y1 x2 y2 (xMinus x1 y1 x2 y2) h1 h2 hne]
    ring

end ECDLP.Semaev3Disc
