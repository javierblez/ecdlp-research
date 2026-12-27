import Mathlib.Tactic

/-!
# T-9853 (D-02): Montgomery-Curve `x`-Only Doubling and Differential-Addition Identities

Over any field `K` with `(2 : K) ≠ 0` and `A, B : K` with `B ≠ 0`, defines the
Montgomery curve `M_{A,B} : B * y^2 = x^3 + A * x^2 + x` and proves:

1. **Montgomery `x`-only doubling (`montDbl_denom_ne_zero`, `montDblX_eq`):**
   For `(x, y)` on `M_{A,B}` with `y ≠ 0` and `x ≠ 0`, `4 * x * (x^2 + A * x + 1) ≠ 0` and
   `B * ((3*x^2 + 2*A*x + 1) / (2*B*y))^2 - A - 2*x = (x^2 - 1)^2 / (4 * x * (x^2 + A*x + 1))`.
2. **Montgomery differential-addition product identity (`montDiffAdd_prod`):**
   For `(x₁, y₁)` and `(x₂, y₂)` on `M_{A,B}` with `x₁ ≠ x₂`,
   `x₊ * x₋ * (x₁ - x₂)^2 = (x₁ * x₂ - 1)^2`.
3. **Montgomery differential-addition sum identity (`montDiffAdd_sum`):**
   Under the same hypotheses,
   `(x₊ + x₋) * (x₁ - x₂)^2 = 2 * (x₁ + x₂) * (x₁ * x₂ + 1) + 4 * A * x₁ * x₂`.
4. **Corollaries:**
   - Vieta quadratic satisfied by both `x₊` and `x₋`.
   - Exact projective `x`-only doubling and differential-addition identities
     (`X_{2P} / Z_{2P} = x_{2P}` and `x₊ * x₋ = (X₁*X₂ - Z₁*Z₂)^2 / (X₁*Z₂ - X₂*Z₁)^2`).
-/

namespace ECDLP.MontgomeryXOnly

/-- Affine Montgomery curve predicate `M_{A,B} : B * y^2 = x^3 + A * x^2 + x`. -/
def OnMont {K : Type*} [Field K] (A B x y : K) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- Tangent slope `λ = (3*x^2 + 2*A*x + 1) / (2*B*y)` for doubling on `M_{A,B}`. -/
def montDblSlope {K : Type*} [Field K] (A B x y : K) : K :=
  (3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)

/-- Affine doubling `x`-coordinate `x_{2P} = B * λ^2 - A - 2*x`. -/
def montDblX {K : Type*} [Field K] (A B x y : K) : K :=
  B * (montDblSlope A B x y) ^ 2 - A - 2 * x

/-- Chord slope `λ₊ = (y₂ - y₁) / (x₂ - x₁)` for `P + Q`. -/
def montAddSlope {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (y2 - y1) / (x2 - x1)

/-- Chord slope `λ₋ = (-y₂ - y₁) / (x₂ - x₁)` for `P - Q`. -/
def montSubSlope {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (-y2 - y1) / (x2 - x1)

/-- Affine `x`-coordinate `x₊ = B * λ₊^2 - A - x₁ - x₂` of `P + Q`. -/
def montAddX {K : Type*} [Field K] (A B x1 y1 x2 y2 : K) : K :=
  B * (montAddSlope x1 y1 x2 y2) ^ 2 - A - x1 - x2

/-- Affine `x`-coordinate `x₋ = B * λ₋^2 - A - x₁ - x₂` of `P - Q`. -/
def montSubX {K : Type*} [Field K] (A B x1 y1 x2 y2 : K) : K :=
  B * (montSubSlope x1 y1 x2 y2) ^ 2 - A - x1 - x2

-- ============================================================================
-- Theorem 1: Montgomery x-Only Doubling
-- ============================================================================

/-- Nonvanishing of the doubling denominator `4 * x * (x^2 + A*x + 1) ≠ 0`. -/
theorem montDbl_denom_ne_zero {K : Type*} [Field K] (A B x y : K)
    (h2 : (2 : K) ≠ 0) (hB : B ≠ 0)
    (hP : OnMont A B x y) (hy : y ≠ 0) :
    4 * x * (x ^ 2 + A * x + 1) ≠ 0 := by
  unfold OnMont at hP
  have heq : 4 * x * (x ^ 2 + A * x + 1) = 2 * 2 * B * (y * y) := by
    linear_combination -4 * hP
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) hB) (mul_ne_zero hy hy)

/-- **Theorem 1 (Montgomery `x`-Only Doubling Formula):**
For `(x, y)` on `M_{A,B}` with `(2 : K) ≠ 0`, `B ≠ 0`, `y ≠ 0`, and `x ≠ 0`,
`montDblX A B x y = (x^2 - 1)^2 / (4 * x * (x^2 + A*x + 1))`. -/
theorem montDblX_eq {K : Type*} [Field K] (A B x y : K)
    (h2 : (2 : K) ≠ 0) (hB : B ≠ 0)
    (hP : OnMont A B x y) (hy : y ≠ 0) (_hx : x ≠ 0) :
    montDblX A B x y = (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hsub : 4 * x * (x ^ 2 + A * x + 1) = 4 * B * y ^ 2 := by
    unfold OnMont at hP
    linear_combination -4 * hP
  rw [hsub]
  unfold OnMont at hP
  have hden : 4 * B * y ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero h4 hB) (pow_ne_zero 2 hy)
  rw [eq_div_iff hden]
  unfold montDblX montDblSlope
  have hmul : B * ((3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)) ^ 2 * (4 * B * y ^ 2) =
      (3 * x ^ 2 + 2 * A * x + 1) ^ 2 := by
    field_simp [h2, h4, hB, hy]
    ring
  calc (B * ((3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)) ^ 2 - A - 2 * x) * (4 * B * y ^ 2)
      = B * ((3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)) ^ 2 * (4 * B * y ^ 2) -
        4 * (A + 2 * x) * (B * y ^ 2) := by ring
    _ = (3 * x ^ 2 + 2 * A * x + 1) ^ 2 - 4 * (A + 2 * x) * (x ^ 3 + A * x ^ 2 + x) := by
        rw [hmul, hP]
    _ = (x ^ 2 - 1) ^ 2 := by ring

-- ============================================================================
-- Helper Linear Decomposition for x₊ and x₋
-- ============================================================================

private theorem montAddX_mul_sq {K : Type*} [Field K] (A B x1 y1 x2 y2 : K)
    (hP : OnMont A B x1 y1) (hQ : OnMont A B x2 y2) (hne : x1 ≠ x2) :
    montAddX A B x1 y1 x2 y2 * (x1 - x2) ^ 2 =
      ((x1 + x2) * (x1 * x2 + 1) + 2 * A * x1 * x2) - 2 * B * y1 * y2 := by
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [show (x1 - x2) ^ 2 = (x2 - x1) ^ 2 by ring]
  unfold montAddX montAddSlope
  unfold OnMont at hP hQ
  field_simp [h21]
  linear_combination hP + hQ

private theorem montSubX_mul_sq {K : Type*} [Field K] (A B x1 y1 x2 y2 : K)
    (hP : OnMont A B x1 y1) (hQ : OnMont A B x2 y2) (hne : x1 ≠ x2) :
    montSubX A B x1 y1 x2 y2 * (x1 - x2) ^ 2 =
      ((x1 + x2) * (x1 * x2 + 1) + 2 * A * x1 * x2) + 2 * B * y1 * y2 := by
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [show (x1 - x2) ^ 2 = (x2 - x1) ^ 2 by ring]
  unfold montSubX montSubSlope
  unfold OnMont at hP hQ
  field_simp [h21]
  linear_combination hP + hQ

-- ============================================================================
-- Theorem 2: Montgomery Differential-Addition Product Identity
-- ============================================================================

/-- **Theorem 2 (Montgomery Differential-Addition Product Identity):**
For `(x₁, y₁)` and `(x₂, y₂)` on `M_{A,B}` with `x₁ ≠ x₂`,
`x₊ * x₋ * (x₁ - x₂)^2 = (x₁ * x₂ - 1)^2`. -/
theorem montDiffAdd_prod {K : Type*} [Field K] (A B x1 y1 x2 y2 : K)
    (hP : OnMont A B x1 y1) (hQ : OnMont A B x2 y2) (hne : x1 ≠ x2) :
    montAddX A B x1 y1 x2 y2 * montSubX A B x1 y1 x2 y2 * (x1 - x2) ^ 2 =
      (x1 * x2 - 1) ^ 2 := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have h12sq : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 h12
  have hadd := montAddX_mul_sq A B x1 y1 x2 y2 hP hQ hne
  have hsub := montSubX_mul_sq A B x1 y1 x2 y2 hP hQ hne
  unfold OnMont at hP hQ
  have hscaled :
      (montAddX A B x1 y1 x2 y2 * montSubX A B x1 y1 x2 y2 * (x1 - x2) ^ 2) * (x1 - x2) ^ 2 =
        (x1 * x2 - 1) ^ 2 * (x1 - x2) ^ 2 := by
    calc (montAddX A B x1 y1 x2 y2 * montSubX A B x1 y1 x2 y2 * (x1 - x2) ^ 2) * (x1 - x2) ^ 2
        = (montAddX A B x1 y1 x2 y2 * (x1 - x2) ^ 2) *
          (montSubX A B x1 y1 x2 y2 * (x1 - x2) ^ 2) := by ring
      _ = (((x1 + x2) * (x1 * x2 + 1) + 2 * A * x1 * x2) - 2 * B * y1 * y2) *
          (((x1 + x2) * (x1 * x2 + 1) + 2 * A * x1 * x2) + 2 * B * y1 * y2) := by
          rw [hadd, hsub]
      _ = ((x1 + x2) * (x1 * x2 + 1) + 2 * A * x1 * x2) ^ 2 -
          4 * (B * y1 ^ 2) * (B * y2 ^ 2) := by ring
      _ = ((x1 + x2) * (x1 * x2 + 1) + 2 * A * x1 * x2) ^ 2 -
          4 * (x1 ^ 3 + A * x1 ^ 2 + x1) * (x2 ^ 3 + A * x2 ^ 2 + x2) := by
          rw [hP, hQ]
      _ = (x1 * x2 - 1) ^ 2 * (x1 - x2) ^ 2 := by ring
  exact mul_right_cancel₀ h12sq hscaled

-- ============================================================================
-- Theorem 3: Montgomery Differential-Addition Sum Identity
-- ============================================================================

/-- **Theorem 3 (Montgomery Differential-Addition Sum Identity):**
For `(x₁, y₁)` and `(x₂, y₂)` on `M_{A,B}` with `x₁ ≠ x₂`,
`(x₊ + x₋) * (x₁ - x₂)^2 = 2 * (x₁ + x₂) * (x₁ * x₂ + 1) + 4 * A * x₁ * x₂`. -/
theorem montDiffAdd_sum {K : Type*} [Field K] (A B x1 y1 x2 y2 : K)
    (hP : OnMont A B x1 y1) (hQ : OnMont A B x2 y2) (hne : x1 ≠ x2) :
    (montAddX A B x1 y1 x2 y2 + montSubX A B x1 y1 x2 y2) * (x1 - x2) ^ 2 =
      2 * (x1 + x2) * (x1 * x2 + 1) + 4 * A * x1 * x2 := by
  have hadd := montAddX_mul_sq A B x1 y1 x2 y2 hP hQ hne
  have hsub := montSubX_mul_sq A B x1 y1 x2 y2 hP hQ hne
  linear_combination hadd + hsub

-- ============================================================================
-- Section 4: Corollaries (Vieta Quadratic & Projective Montgomery Ladder Form)
-- ============================================================================

/-- Vieta quadratic identity: both `x₊` and `x₋` are roots of
`(x₁ - x₂)^2 * T^2 - (2*(x₁+x₂)*(x₁*x₂+1) + 4*A*x₁*x₂) * T + (x₁*x₂ - 1)^2 = 0`. -/
theorem montAddX_vieta_quadratic {K : Type*} [Field K] (A B x1 y1 x2 y2 : K)
    (hP : OnMont A B x1 y1) (hQ : OnMont A B x2 y2) (hne : x1 ≠ x2) :
    (x1 - x2) ^ 2 * (montAddX A B x1 y1 x2 y2) ^ 2 -
      (2 * (x1 + x2) * (x1 * x2 + 1) + 4 * A * x1 * x2) * montAddX A B x1 y1 x2 y2 +
      (x1 * x2 - 1) ^ 2 = 0 := by
  have hprod := montDiffAdd_prod A B x1 y1 x2 y2 hP hQ hne
  have hsum := montDiffAdd_sum A B x1 y1 x2 y2 hP hQ hne
  linear_combination montAddX A B x1 y1 x2 y2 * hsum - hprod

/-- Projective `x`-only Montgomery doubling formula (XZ-coordinates):
when `x = X / Z` with `Z ≠ 0`, `X_{2P} / Z_{2P} = x_{2P}`. -/
theorem montDblX_projective_XZ {K : Type*} [Field K] (A B X Z y : K)
    (h2 : (2 : K) ≠ 0) (hB : B ≠ 0) (hZ : Z ≠ 0)
    (hP : OnMont A B (X / Z) y) (hy : y ≠ 0) (hX : X ≠ 0) :
    montDblX A B (X / Z) y =
      ((X + Z) ^ 2 * (X - Z) ^ 2) /
        (4 * X * Z * ((X - Z) ^ 2 + ((A + 2) / 4) * (4 * X * Z))) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hx : X / Z ≠ 0 := div_ne_zero hX hZ
  rw [montDblX_eq A B (X / Z) y h2 hB hP hy hx]
  have hden1 : 4 * (X / Z) * ((X / Z) ^ 2 + A * (X / Z) + 1) ≠ 0 :=
    montDbl_denom_ne_zero A B (X / Z) y h2 hB hP hy
  have hden2 : 4 * X * Z * ((X - Z) ^ 2 + ((A + 2) / 4) * (4 * X * Z)) ≠ 0 := by
    have hrel : 4 * X * Z * ((X - Z) ^ 2 + ((A + 2) / 4) * (4 * X * Z)) =
        Z ^ 4 * (4 * (X / Z) * ((X / Z) ^ 2 + A * (X / Z) + 1)) := by
      field_simp [h2, h4, hZ]
      ring
    rw [hrel]
    exact mul_ne_zero (pow_ne_zero 4 hZ) hden1
  field_simp [h2, h4, hZ, hden1, hden2]
  ring

/-- Projective `x`-only differential-addition product identity (XZ-coordinates):
when `x₁ = X₁ / Z₁`, `x₂ = X₂ / Z₂` with `Z₁ ≠ 0`, `Z₂ ≠ 0`, `x₁ ≠ x₂`,
`x₊ * x₋ = (X₁*X₂ - Z₁*Z₂)^2 / (X₁*Z₂ - X₂*Z₁)^2`. -/
theorem montDiffAdd_prod_projective_XZ {K : Type*} [Field K]
    (A B X1 Z1 y1 X2 Z2 y2 : K)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hP : OnMont A B (X1 / Z1) y1) (hQ : OnMont A B (X2 / Z2) y2)
    (hne : X1 / Z1 ≠ X2 / Z2) :
    montAddX A B (X1 / Z1) y1 (X2 / Z2) y2 * montSubX A B (X1 / Z1) y1 (X2 / Z2) y2 =
      (X1 * X2 - Z1 * Z2) ^ 2 / (X1 * Z2 - X2 * Z1) ^ 2 := by
  have hprod := montDiffAdd_prod A B (X1 / Z1) y1 (X2 / Z2) y2 hP hQ hne
  have h12 : X1 / Z1 - X2 / Z2 ≠ 0 := sub_ne_zero.mpr hne
  have hcross : X1 * Z2 - X2 * Z1 ≠ 0 := by
    intro h0
    apply h12
    field_simp [hZ1, hZ2]
    linear_combination h0
  have hdiv : montAddX A B (X1 / Z1) y1 (X2 / Z2) y2 *
      montSubX A B (X1 / Z1) y1 (X2 / Z2) y2 =
      ((X1 / Z1) * (X2 / Z2) - 1) ^ 2 / (X1 / Z1 - X2 / Z2) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h12)]
    exact hprod
  rw [hdiv]
  field_simp [hZ1, hZ2, h12, hcross]

end ECDLP.MontgomeryXOnly
