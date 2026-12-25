import Mathlib.Tactic

namespace ECDLP.R967J0

/-- The 3rd Semaev summation polynomial for the j = 0 elliptic curve E_b : y^2 = x^3 + b
over an arbitrary commutative ring R. -/
def S3 {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * x₁ * x₂ + 2 * b) * x₃ +
    (x₁ * x₂) ^ 2 - 4 * b * (x₁ + x₂)

/-- The β-orbit norm N3 of S3 over the 3-element orbit {x₃, ω x₃, ω^2 x₃}. -/
def N3 {R : Type*} [CommRing R] (b ω x₁ x₂ x₃ : R) : R :=
  S3 b x₁ x₂ x₃ * S3 b x₁ x₂ (ω * x₃) * S3 b x₁ x₂ (ω ^ 2 * x₃)

/-- Quadratic coefficient A(x₁, x₂) of x₃^2 in S3. -/
def s3CoeffA {R : Type*} [CommRing R] (x₁ x₂ : R) : R :=
  (x₁ - x₂) ^ 2

/-- Linear coefficient B(b, x₁, x₂) of x₃ in S3. -/
def s3CoeffB {R : Type*} [CommRing R] (b x₁ x₂ : R) : R :=
  -(2 * ((x₁ + x₂) * x₁ * x₂ + 2 * b))

/-- Constant term C(b, x₁, x₂) of S3 with respect to x₃. -/
def s3CoeffC {R : Type*} [CommRing R] (b x₁ x₂ : R) : R :=
  (x₁ * x₂) ^ 2 - 4 * b * (x₁ + x₂)

/-- Explicit degree-2 quotient polynomial U3(b, x₁, x₂, u₃) in u₃ = x₃^3 such that
N3(b, ω, x₁, x₂, x₃) = U3(b, x₁, x₂, x₃^3) whenever ω^2 + ω + 1 = 0. -/
def U3 {R : Type*} [CommRing R] (b x₁ x₂ u₃ : R) : R :=
  s3CoeffA x₁ x₂ ^ 3 * u₃ ^ 2 +
    (s3CoeffB b x₁ x₂ ^ 3 - 3 * s3CoeffA x₁ x₂ * s3CoeffB b x₁ x₂ * s3CoeffC b x₁ x₂) * u₃ +
    s3CoeffC b x₁ x₂ ^ 3

/-- Any root of ω^2 + ω + 1 = 0 satisfies ω^3 = 1. -/
theorem omega_cube {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Any root of ω^2 + ω + 1 = 0 satisfies ω^4 = ω. -/
theorem omega_fourth {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 4 = ω := by
  linear_combination ω * (ω - 1) * hω

/-- Classical circulant cubic-norm identity over any commutative ring with ω^2 + ω + 1 = 0:
(u + v + w)(u ω^2 + v ω + w)(u ω + v ω^2 + w) = u^3 + v^3 + w^3 - 3 u v w. -/
theorem circulant_norm_cube {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (u v w : R) :
    (u + v + w) * (u * ω ^ 2 + v * ω + w) * (u * ω + v * ω ^ 2 + w) =
      u ^ 3 + v ^ 3 + w ^ 3 - 3 * u * v * w := by
  have h3 : ω ^ 3 = 1 := omega_cube hω
  have h4 : ω ^ 4 = ω := omega_fourth hω
  have h12 : ω ^ 2 + ω = -1 := by linear_combination hω
  have hpair :
      (u * ω ^ 2 + v * ω + w) * (u * ω + v * ω ^ 2 + w) =
        u ^ 2 + v ^ 2 + w ^ 2 - u * v - u * w - v * w := by
    calc
      (u * ω ^ 2 + v * ω + w) * (u * ω + v * ω ^ 2 + w)
        = (u ^ 2 + v ^ 2) * ω ^ 3 + w ^ 2 + u * v * (ω ^ 4 + ω ^ 2) +
          (u * w + v * w) * (ω ^ 2 + ω) := by ring
      _ = (u ^ 2 + v ^ 2) * 1 + w ^ 2 + u * v * (ω + ω ^ 2) +
          (u * w + v * w) * (-1) := by rw [h3, h4, h12]
      _ = (u ^ 2 + v ^ 2) + w ^ 2 + u * v * (ω ^ 2 + ω) - (u * w + v * w) := by ring
      _ = (u ^ 2 + v ^ 2) + w ^ 2 + u * v * (-1) - (u * w + v * w) := by rw [h12]
      _ = u ^ 2 + v ^ 2 + w ^ 2 - u * v - u * w - v * w := by ring
  calc
    (u + v + w) * (u * ω ^ 2 + v * ω + w) * (u * ω + v * ω ^ 2 + w)
      = (u + v + w) * ((u * ω ^ 2 + v * ω + w) * (u * ω + v * ω ^ 2 + w)) := by ring
    _ = (u + v + w) * (u ^ 2 + v ^ 2 + w ^ 2 - u * v - u * w - v * w) := by rw [hpair]
    _ = u ^ 3 + v ^ 3 + w ^ 3 - 3 * u * v * w := by ring

/-- Exact β-orbit norm of any quadratic polynomial A t^2 + B t + C descends to a
degree-2 polynomial in t^3: A^3 (t^3)^2 + (B^3 - 3 A B C) t^3 + C^3. -/
theorem quad_omega_norm {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (A B C t : R) :
    (A * t ^ 2 + B * t + C) *
      (A * (ω * t) ^ 2 + B * (ω * t) + C) *
      (A * (ω ^ 2 * t) ^ 2 + B * (ω ^ 2 * t) + C) =
      A ^ 3 * (t ^ 3) ^ 2 + (B ^ 3 - 3 * A * B * C) * t ^ 3 + C ^ 3 := by
  have h4 : ω ^ 4 = ω := omega_fourth hω
  have hf1 : A * (ω * t) ^ 2 + B * (ω * t) + C = (A * t ^ 2) * ω ^ 2 + (B * t) * ω + C := by
    ring
  have hf2 : A * (ω ^ 2 * t) ^ 2 + B * (ω ^ 2 * t) + C =
      (A * t ^ 2) * ω + (B * t) * ω ^ 2 + C := by
    calc
      A * (ω ^ 2 * t) ^ 2 + B * (ω ^ 2 * t) + C
        = A * t ^ 2 * ω ^ 4 + (B * t) * ω ^ 2 + C := by ring
      _ = A * t ^ 2 * ω + (B * t) * ω ^ 2 + C := by rw [h4]
  rw [hf1, hf2, circulant_norm_cube hω (A * t ^ 2) (B * t) C]
  ring

/-- Quadratic form of S3 in x₃ using s3CoeffA, s3CoeffB, s3CoeffC. -/
theorem s3_eq_quad {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) :
    S3 b x₁ x₂ x₃ = s3CoeffA x₁ x₂ * x₃ ^ 2 + s3CoeffB b x₁ x₂ * x₃ + s3CoeffC b x₁ x₂ := by
  unfold S3 s3CoeffA s3CoeffB s3CoeffC
  ring

/-- Constructive quotient-descent theorem: N3(b, ω, x₁, x₂, x₃) equals the explicit
degree-2 polynomial U3(b, x₁, x₂, x₃^3) evaluated strictly at u₃ = x₃^3. -/
theorem n3_eq_quotient_poly {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    N3 b ω x₁ x₂ x₃ = U3 b x₁ x₂ (x₃ ^ 3) := by
  unfold N3 U3
  rw [s3_eq_quad b x₁ x₂ x₃, s3_eq_quad b x₁ x₂ (ω * x₃), s3_eq_quad b x₁ x₂ (ω ^ 2 * x₃)]
  exact quad_omega_norm hω (s3CoeffA x₁ x₂) (s3CoeffB b x₁ x₂) (s3CoeffC b x₁ x₂) x₃

/-- Reduction contract ECDLP.R967J0.H3: the β-orbit norm N3 is strictly invariant under
x₃ ↦ ω x₃ over any commutative ring R with ω^2 + ω + 1 = 0. -/
theorem H3 {R : Type*} [CommRing R] (b ω x₁ x₂ x₃ : R) (hω : ω ^ 2 + ω + 1 = 0) :
    N3 b ω x₁ x₂ (ω * x₃) = N3 b ω x₁ x₂ x₃ := by
  have h3 : ω ^ 3 = 1 := omega_cube hω
  rw [n3_eq_quotient_poly hω, n3_eq_quotient_poly hω]
  have hcube : (ω * x₃) ^ 3 = x₃ ^ 3 := by
    calc
      (ω * x₃) ^ 3 = ω ^ 3 * x₃ ^ 3 := by ring
      _ = 1 * x₃ ^ 3 := by rw [h3]
      _ = x₃ ^ 3 := by ring
  rw [hcube]

/-- Invariance of N3 under x₃ ↦ ω^2 x₃. -/
theorem n3_beta_sq_invariant {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    N3 b ω x₁ x₂ (ω ^ 2 * x₃) = N3 b ω x₁ x₂ x₃ := by
  have hmul : ω ^ 2 * x₃ = ω * (ω * x₃) := by ring
  rw [hmul, H3 b ω x₁ x₂ (ω * x₃) hω, H3 b ω x₁ x₂ x₃ hω]

/-- Pure x₃^3-dependence: any two coordinates with the same cube produce the exact same N3. -/
theorem n3_depends_only_on_x3_cube {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ x₃' : R) (hcube : x₃ ^ 3 = x₃' ^ 3) :
    N3 b ω x₁ x₂ x₃ = N3 b ω x₁ x₂ x₃' := by
  rw [n3_eq_quotient_poly hω, n3_eq_quotient_poly hω, hcube]

/-- Transposition symmetry of N3 in (x₁, x₂). -/
theorem n3_swap_12 {R : Type*} [CommRing R] (b ω x₁ x₂ x₃ : R) :
    N3 b ω x₁ x₂ x₃ = N3 b ω x₂ x₁ x₃ := by
  have hswap : ∀ t : R, S3 b x₁ x₂ t = S3 b x₂ x₁ t := fun t => by unfold S3; ring
  unfold N3
  rw [hswap x₃, hswap (ω * x₃), hswap (ω ^ 2 * x₃)]

/-- Weight-1 equivariance helper for S3 under simultaneous diagonal ω-scaling. -/
theorem s3_diag_equiv {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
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

/-- Strict weight-0 invariance of N3 under simultaneous diagonal scaling (ω x₁, ω x₂, ω x₃). -/
theorem n3_diagonal_beta_invariant {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    N3 b ω (ω * x₁) (ω * x₂) (ω * x₃) = N3 b ω x₁ x₂ x₃ := by
  have h3 : ω ^ 3 = 1 := omega_cube hω
  unfold N3
  have ha : ω * (ω * x₃) = ω * (ω * x₃) := rfl
  have hb : ω ^ 2 * (ω * x₃) = ω * (ω ^ 2 * x₃) := by ring
  rw [hb, s3_diag_equiv hω b x₁ x₂ x₃, s3_diag_equiv hω b x₁ x₂ (ω * x₃),
    s3_diag_equiv hω b x₁ x₂ (ω ^ 2 * x₃)]
  calc
    ω * S3 b x₁ x₂ x₃ * (ω * S3 b x₁ x₂ (ω * x₃)) * (ω * S3 b x₁ x₂ (ω ^ 2 * x₃))
      = ω ^ 3 * (S3 b x₁ x₂ x₃ * S3 b x₁ x₂ (ω * x₃) * S3 b x₁ x₂ (ω ^ 2 * x₃)) := by ring
    _ = 1 * (S3 b x₁ x₂ x₃ * S3 b x₁ x₂ (ω * x₃) * S3 b x₁ x₂ (ω ^ 2 * x₃)) := by rw [h3]
    _ = S3 b x₁ x₂ x₃ * S3 b x₁ x₂ (ω * x₃) * S3 b x₁ x₂ (ω ^ 2 * x₃) := by ring

/-- Strict weight-0 invariance of N3 under simultaneous scaling of the first two arguments
(ω x₁, ω x₂, x₃), combining diagonal invariance with H3. -/
theorem n3_pair_beta_invariant {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (b x₁ x₂ x₃ : R) :
    N3 b ω (ω * x₁) (ω * x₂) x₃ = N3 b ω x₁ x₂ x₃ := by
  rw [← H3 b ω (ω * x₁) (ω * x₂) x₃ hω, n3_diagonal_beta_invariant hω]

/-- Over any integral domain, N3 vanishes iff S3 vanishes at some point of the β-orbit
{x₃, ω x₃, ω^2 x₃}, establishing exact quotient-locus soundness and completeness. -/
theorem n3_zero_iff_orbit_root {R : Type*} [CommRing R] [IsDomain R]
    (b ω x₁ x₂ x₃ : R) :
    N3 b ω x₁ x₂ x₃ = 0 ↔
      S3 b x₁ x₂ x₃ = 0 ∨ S3 b x₁ x₂ (ω * x₃) = 0 ∨ S3 b x₁ x₂ (ω ^ 2 * x₃) = 0 := by
  unfold N3
  simp [mul_eq_zero, or_assoc]

/-- Quotient polynomial U3(b, x₁, x₂, x₃^3) vanishes whenever S3 vanishes on x₃. -/
theorem u3_sound_from_s3 {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    {b x₁ x₂ x₃ : R} (hs : S3 b x₁ x₂ x₃ = 0) :
    U3 b x₁ x₂ (x₃ ^ 3) = 0 := by
  rw [← n3_eq_quotient_poly hω]
  unfold N3
  rw [hs, zero_mul, zero_mul]

end ECDLP.R967J0
