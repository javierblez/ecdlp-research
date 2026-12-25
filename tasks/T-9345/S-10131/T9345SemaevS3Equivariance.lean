import Mathlib.Tactic

namespace ECDLP.R967J0

/-- The 3rd Semaev summation polynomial for the j = 0 elliptic curve E_b : y^2 = x^3 + b
over an arbitrary commutative ring R. -/
def S3 {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * x₁ * x₂ + 2 * b) * x₃ +
    (x₁ * x₂) ^ 2 - 4 * b * (x₁ + x₂)

/-- Any root of ω^2 + ω + 1 = 0 satisfies ω^3 = 1. -/
theorem omega_cube {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  calc
    ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
    _ = (ω - 1) * 0 + 1 := by rw [hω]
    _ = 1 := by ring

/-- Any root of ω^2 + ω + 1 = 0 satisfies ω^4 = ω. -/
theorem omega_fourth {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 4 = ω := by
  calc
    ω ^ 4 = ω * ω ^ 3 := by ring
    _ = ω * 1 := by rw [omega_cube hω]
    _ = ω := by ring

/-- Transposition symmetry in the first two arguments: S3(x₁, x₂, x₃) = S3(x₂, x₁, x₃). -/
theorem s3_swap_12 {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ = S3 b x₂ x₁ x₃ := by
  unfold S3
  ring

/-- Transposition symmetry in the last two arguments: S3(x₁, x₂, x₃) = S3(x₁, x₃, x₂). -/
theorem s3_swap_23 {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ = S3 b x₁ x₃ x₂ := by
  unfold S3
  ring

/-- Transposition symmetry in the first and third arguments: S3(x₁, x₂, x₃) = S3(x₃, x₂, x₁). -/
theorem s3_swap_13 {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ = S3 b x₃ x₂ x₁ := by
  unfold S3
  ring

/-- Cyclic 3-permutation symmetry: S3(x₁, x₂, x₃) = S3(x₂, x₃, x₁). -/
theorem s3_cyclic {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ = S3 b x₂ x₃ x₁ := by
  unfold S3
  ring

/-- Manifestly symmetric expanded form of S3 on E_b : y^2 = x^3 + b. -/
theorem s3_symmetric_form {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ =
      (x₁ * x₂) ^ 2 + (x₂ * x₃) ^ 2 + (x₃ * x₁) ^ 2 -
        2 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) - 4 * b * (x₁ + x₂ + x₃) := by
  unfold S3
  ring

/-- Elementary-symmetric factorization: S3 = e₂^2 - 4 e₁ (e₃ + b). -/
theorem s3_elem_symm {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ =
      (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ^ 2 -
        4 * (x₁ + x₂ + x₃) * (x₁ * x₂ * x₃ + b) := by
  unfold S3
  ring

/-- Weight-1 β-equivariance: S3(ω x₁, ω x₂, ω x₃) = ω * S3(x₁, x₂, x₃) whenever ω^2 + ω + 1 = 0. -/
theorem s3_beta_equivariant {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    S3 b (ω * x₁) (ω * x₂) (ω * x₃) = ω * S3 b x₁ x₂ x₃ := by
  have h4 : ω ^ 4 = ω := omega_fourth hω
  unfold S3
  calc
    (ω * x₁ - ω * x₂) ^ 2 * (ω * x₃) ^ 2 -
        2 * ((ω * x₁ + ω * x₂) * (ω * x₁) * (ω * x₂) + 2 * b) * (ω * x₃) +
        (ω * x₁ * (ω * x₂)) ^ 2 - 4 * b * (ω * x₁ + ω * x₂)
      = ω ^ 4 * ((x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * x₁ * x₂) * x₃ + (x₁ * x₂) ^ 2) -
        ω * (4 * b * x₃ + 4 * b * (x₁ + x₂)) := by ring
    _ = ω * ((x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * x₁ * x₂) * x₃ + (x₁ * x₂) ^ 2) -
        ω * (4 * b * x₃ + 4 * b * (x₁ + x₂)) := by rw [h4]
    _ = ω * ((x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * x₁ * x₂ + 2 * b) * x₃ +
        (x₁ * x₂) ^ 2 - 4 * b * (x₁ + x₂)) := by ring

/-- Weight-1 equivariance under the squared automorphism ω^2. -/
theorem s3_beta_sq_equivariant {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    S3 b (ω ^ 2 * x₁) (ω ^ 2 * x₂) (ω ^ 2 * x₃) = ω ^ 2 * S3 b x₁ x₂ x₃ := by
  have hmul : ∀ x : R, ω ^ 2 * x = ω * (ω * x) := fun x => by ring
  rw [hmul x₁, hmul x₂, hmul x₃, s3_beta_equivariant hω, s3_beta_equivariant hω]
  ring

/-- Vanishing of S3 is invariant under simultaneous diagonal β-scaling. -/
theorem s3_zero_iff_beta {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    S3 b (ω * x₁) (ω * x₂) (ω * x₃) = 0 ↔ S3 b x₁ x₂ x₃ = 0 := by
  constructor
  · intro h
    rw [s3_beta_equivariant hω] at h
    have hc : ω ^ 3 = 1 := omega_cube hω
    calc
      S3 b x₁ x₂ x₃ = 1 * S3 b x₁ x₂ x₃ := by ring
      _ = ω ^ 3 * S3 b x₁ x₂ x₃ := by rw [hc]
      _ = ω ^ 2 * (ω * S3 b x₁ x₂ x₃) := by ring
      _ = ω ^ 2 * 0 := by rw [h]
      _ = 0 := by ring
  · intro h
    rw [s3_beta_equivariant hω, h, mul_zero]

/-- Trace of S3 along the diagonal β-orbit vanishes identically. -/
theorem s3_beta_orbit_sum_zero {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ + S3 b (ω * x₁) (ω * x₂) (ω * x₃) +
        S3 b (ω ^ 2 * x₁) (ω ^ 2 * x₂) (ω ^ 2 * x₃) = 0 := by
  rw [s3_beta_equivariant hω, s3_beta_sq_equivariant hω]
  calc
    S3 b x₁ x₂ x₃ + ω * S3 b x₁ x₂ x₃ + ω ^ 2 * S3 b x₁ x₂ x₃
      = (ω ^ 2 + ω + 1) * S3 b x₁ x₂ x₃ := by ring
    _ = 0 * S3 b x₁ x₂ x₃ := by rw [hω]
    _ = 0 := by ring

/-- Product of S3 along the diagonal β-orbit equals S3^3. -/
theorem s3_beta_orbit_prod_eq_cube {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ * S3 b (ω * x₁) (ω * x₂) (ω * x₃) *
        S3 b (ω ^ 2 * x₁) (ω ^ 2 * x₂) (ω ^ 2 * x₃) = (S3 b x₁ x₂ x₃) ^ 3 := by
  rw [s3_beta_equivariant hω, s3_beta_sq_equivariant hω]
  have hc : ω ^ 3 = 1 := omega_cube hω
  calc
    S3 b x₁ x₂ x₃ * (ω * S3 b x₁ x₂ x₃) * (ω ^ 2 * S3 b x₁ x₂ x₃)
      = ω ^ 3 * (S3 b x₁ x₂ x₃) ^ 3 := by ring
    _ = 1 * (S3 b x₁ x₂ x₃) ^ 3 := by rw [hc]
    _ = (S3 b x₁ x₂ x₃) ^ 3 := by ring

/-- Diagonal specialization recovers the exact j = 0 doubling denominator and numerator. -/
theorem s3_diagonal_doubling {R : Type*} [CommRing R] (b x x₃ : R) :
    S3 b x x x₃ = -4 * (x ^ 3 + b) * x₃ + x ^ 4 - 8 * b * x := by
  unfold S3
  ring

/-- Reduction contract ECDLP.R967J0.H1: S3 swap symmetry and weight-1 β-equivariance
over an arbitrary commutative ring R with ω^2 + ω + 1 = 0. -/
theorem H1 {R : Type*} [CommRing R] (b ω x₁ x₂ x₃ : R) (hω : ω ^ 2 + ω + 1 = 0) :
    S3 b x₁ x₂ x₃ = S3 b x₂ x₁ x₃ ∧
    S3 b (ω * x₁) (ω * x₂) (ω * x₃) = ω * S3 b x₁ x₂ x₃ :=
  ⟨s3_swap_12 b x₁ x₂ x₃, s3_beta_equivariant hω b x₁ x₂ x₃⟩

end ECDLP.R967J0
