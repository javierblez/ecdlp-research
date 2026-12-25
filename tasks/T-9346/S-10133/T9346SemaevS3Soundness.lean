import Mathlib.Tactic

namespace ECDLP.R967J0

/-- The 3rd Semaev summation polynomial for the j = 0 elliptic curve E_b : y^2 = x^3 + b
over an arbitrary commutative ring R. -/
def S3 {R : Type*} [CommRing R] (b x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * x₁ * x₂ + 2 * b) * x₃ +
    (x₁ * x₂) ^ 2 - 4 * b * (x₁ + x₂)

/-- Exact quadratic factorization of (x₁ - x₂)^2 * S3(x₁, x₂, x₃) for any two points
(x₁, y₁), (x₂, y₂) on E_b : y^2 = x^3 + b over an arbitrary commutative ring R.
The two linear factors correspond to the sum x(P₁ + P₂) and difference x(P₁ - P₂). -/
theorem s3_quadratic_factorization {R : Type*} [CommRing R] {b x₁ y₁ x₂ y₂ x₃ : R}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + b) :
    (x₁ - x₂) ^ 2 * S3 b x₁ x₂ x₃ =
      ((x₁ - x₂) ^ 2 * x₃ - ((x₁ + x₂) * x₁ * x₂ + 2 * b - 2 * y₁ * y₂)) *
        ((x₁ - x₂) ^ 2 * x₃ - ((x₁ + x₂) * x₁ * x₂ + 2 * b + 2 * y₁ * y₂)) := by
  unfold S3
  linear_combination 4 * y₂ ^ 2 * h1 + 4 * (x₁ ^ 3 + b) * h2

/-- Cleared-denominator chord x-coordinate identity on E_b : y^2 = x^3 + b over any CommRing R. -/
theorem chord_x3_scaled {R : Type*} [CommRing R] {b x₁ y₁ x₂ y₂ lam x₃ : R}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + b)
    (hlam : lam * (x₂ - x₁) = y₂ - y₁) (hx3 : x₃ = lam ^ 2 - x₁ - x₂) :
    (x₁ - x₂) ^ 2 * x₃ = (x₁ + x₂) * x₁ * x₂ + 2 * b - 2 * y₁ * y₂ := by
  linear_combination (x₁ - x₂) ^ 2 * hx3 + (lam * (x₂ - x₁) + (y₂ - y₁)) * hlam + h1 + h2

/-- Cleared-denominator chord difference identity (replacing P₂ by -P₂ = (x₂, -y₂)). -/
theorem chord_diff_x3_scaled {R : Type*} [CommRing R] {b x₁ y₁ x₂ y₂ lam x₃ : R}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + b)
    (hlam : lam * (x₂ - x₁) = -y₂ - y₁) (hx3 : x₃ = lam ^ 2 - x₁ - x₂) :
    (x₁ - x₂) ^ 2 * x₃ = (x₁ + x₂) * x₁ * x₂ + 2 * b + 2 * y₁ * y₂ := by
  have h2neg : (-y₂) ^ 2 = x₂ ^ 3 + b := by linear_combination h2
  have h := chord_x3_scaled h1 h2neg hlam hx3
  linear_combination h

/-- Unconditional cleared-denominator chord soundness over an arbitrary commutative ring R
(requires neither x₁ ≠ x₂ nor Field). -/
theorem s3_chord_scaled_zero {R : Type*} [CommRing R] {b x₁ y₁ x₂ y₂ lam x₃ : R}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + b)
    (hlam : lam * (x₂ - x₁) = y₂ - y₁) (hx3 : x₃ = lam ^ 2 - x₁ - x₂) :
    (x₁ - x₂) ^ 2 * S3 b x₁ x₂ x₃ = 0 := by
  rw [s3_quadratic_factorization h1 h2, chord_x3_scaled h1 h2 hlam hx3]
  ring

/-- Chord addition soundness of S3 over any field F when the two summands have
distinct x-coordinates (x₁ ≠ x₂). -/
theorem H2_chord {F : Type*} [Field F] {b x₁ y₁ x₂ y₂ lam x₃ : F}
    (hx : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + b)
    (hlam : lam * (x₂ - x₁) = y₂ - y₁) (hx3 : x₃ = lam ^ 2 - x₁ - x₂) :
    S3 b x₁ x₂ x₃ = 0 := by
  have hscaled := s3_chord_scaled_zero h1 h2 hlam hx3
  have hne : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  exact (mul_eq_zero.mp hscaled).resolve_left hne

/-- Unconditional tangent (doubling) soundness of S3 over an arbitrary commutative ring R
when x₁ = x₂ and 2 * lam * y₁ = 3 * x₁^2. -/
theorem H2_tangent {R : Type*} [CommRing R] {b x₁ y₁ lam x₃ : R}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b)
    (htan : 2 * lam * y₁ = 3 * x₁ ^ 2)
    (hx3 : x₃ = lam ^ 2 - x₁ - x₁) :
    S3 b x₁ x₁ x₃ = 0 := by
  unfold S3
  linear_combination -4 * (x₁ ^ 3 + b) * hx3 + 4 * lam ^ 2 * h1 -
    (2 * lam * y₁ + 3 * x₁ ^ 2) * htan

/-- Unified chord-and-tangent soundness theorem ECDLP.R967J0.H2 over any field F:
for points (x₁, y₁), (x₂, y₂) on E_b : y^2 = x^3 + b and x₃ = lam^2 - x₁ - x₂,
either chord addition (x₁ ≠ x₂ and lam * (x₂ - x₁) = y₂ - y₁) or tangent doubling
(x₁ = x₂ and 2 * lam * y₁ = 3 * x₁^2) implies S3(x₁, x₂, x₃) = 0. -/
theorem H2 {F : Type*} [Field F] {b x₁ y₁ x₂ y₂ lam x₃ : F}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + b)
    (hx3 : x₃ = lam ^ 2 - x₁ - x₂)
    (hslope : (x₁ ≠ x₂ ∧ lam * (x₂ - x₁) = y₂ - y₁) ∨ (x₁ = x₂ ∧ 2 * lam * y₁ = 3 * x₁ ^ 2)) :
    S3 b x₁ x₂ x₃ = 0 := by
  rcases hslope with ⟨hne, hlam⟩ | ⟨heq, htan⟩
  · exact H2_chord hne h1 h2 hlam hx3
  · subst heq
    exact H2_tangent h1 htan hx3

/-- Exact soundness AND completeness of S3 over any field F for distinct x-coordinates x₁ ≠ x₂:
S3(x₁, x₂, x₃) = 0 if and only if x₃ equals x(P₁ + P₂) or x(P₁ - P₂). -/
theorem s3_zero_iff_chord_sum_or_diff {F : Type*} [Field F] {b x₁ y₁ x₂ y₂ x₃ : F}
    (hx : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + b) :
    S3 b x₁ x₂ x₃ = 0 ↔
      x₃ = ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ ∨
      x₃ = ((-y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ := by
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hd2 : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  have hsum : (x₁ - x₂) ^ 2 * (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂) =
      (x₁ + x₂) * x₁ * x₂ + 2 * b - 2 * y₁ * y₂ := by
    apply chord_x3_scaled h1 h2
    · exact div_mul_cancel₀ (y₂ - y₁) hsub
    · rfl
  have hdiff : (x₁ - x₂) ^ 2 * (((-y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂) =
      (x₁ + x₂) * x₁ * x₂ + 2 * b + 2 * y₁ * y₂ := by
    apply chord_diff_x3_scaled h1 h2
    · exact div_mul_cancel₀ (-y₂ - y₁) hsub
    · rfl
  constructor
  · intro hs3
    have hfac := s3_quadratic_factorization (x₃ := x₃) h1 h2
    rw [hs3, mul_zero] at hfac
    rcases mul_eq_zero.mp hfac.symm with hL | hR
    · left
      have hEq : (x₁ - x₂) ^ 2 * x₃ =
          (x₁ - x₂) ^ 2 * (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂) := by
        rw [hsum]
        linear_combination hL
      exact mul_left_cancel₀ hd2 hEq
    · right
      have hEq : (x₁ - x₂) ^ 2 * x₃ =
          (x₁ - x₂) ^ 2 * (((-y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂) := by
        rw [hdiff]
        linear_combination hR
      exact mul_left_cancel₀ hd2 hEq
  · intro hcases
    rcases hcases with hx3 | hx3
    · exact H2_chord hx h1 h2 (div_mul_cancel₀ (y₂ - y₁) hsub) hx3
    · have h2neg : (-y₂) ^ 2 = x₂ ^ 3 + b := by linear_combination h2
      exact H2_chord hx h1 h2neg (div_mul_cancel₀ (-y₂ - y₁) hsub) hx3

/-- Chord curve closure: the chord-addition sum point (x₃, y₃) lies on E_b : y₃^2 = x₃^3 + b. -/
theorem chord_point_on_curve {F : Type*} [Field F] {b x₁ y₁ x₂ y₂ lam x₃ y₃ : F}
    (hx : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + b)
    (hlam : lam * (x₂ - x₁) = y₂ - y₁)
    (hx3 : x₃ = lam ^ 2 - x₁ - x₂)
    (hy3 : y₃ = lam * (x₁ - x₃) - y₁) :
    y₃ ^ 2 = x₃ ^ 3 + b := by
  subst hy3
  subst hx3
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hscaled : (x₂ - x₁) * ((lam * (x₁ - (lam ^ 2 - x₁ - x₂)) - y₁) ^ 2 -
      ((lam ^ 2 - x₁ - x₂) ^ 3 + b)) = 0 := by
    linear_combination
      (x₂ - (lam ^ 2 - x₁ - x₂)) * h1 +
      ((lam ^ 2 - x₁ - x₂) - x₁) * h2 +
      ((lam ^ 2 - x₁ - x₂) - x₁) * (lam * (x₂ - x₁) + y₂ + y₁) * hlam
  exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left hsub)

/-- Tangent curve closure: the doubling point (x₃, y₃) lies on E_b : y₃^2 = x₃^3 + b
over an arbitrary commutative ring R. -/
theorem tangent_point_on_curve {R : Type*} [CommRing R] {b x₁ y₁ lam x₃ y₃ : R}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + b)
    (htan : 2 * lam * y₁ = 3 * x₁ ^ 2)
    (hx3 : x₃ = lam ^ 2 - x₁ - x₁)
    (hy3 : y₃ = lam * (x₁ - x₃) - y₁) :
    y₃ ^ 2 = x₃ ^ 3 + b := by
  subst hy3
  subst hx3
  linear_combination h1 - (3 * x₁ - lam ^ 2) * htan

/-- Necessity of distinctness (or tangent slope) in H2: over ℚ, the degenerate equal-point
tuple (b, x₁, y₁, x₂, y₂, lam, x₃) = (3, 1, 2, 1, 2, 0, -2) satisfies all four chord
equations y₁^2 = x₁^3 + b, y₂^2 = x₂^3 + b, lam*(x₂ - x₁) = y₂ - y₁, and x₃ = lam^2 - x₁ - x₂,
yet S3(1, 1, -2) = 9 ≠ 0. -/
theorem s3_chord_requires_distinct_x :
    ∃ (b x₁ y₁ x₂ y₂ lam x₃ : ℚ),
      y₁ ^ 2 = x₁ ^ 3 + b ∧
      y₂ ^ 2 = x₂ ^ 3 + b ∧
      lam * (x₂ - x₁) = y₂ - y₁ ∧
      x₃ = lam ^ 2 - x₁ - x₂ ∧
      S3 b x₁ x₂ x₃ ≠ 0 := by
  refine ⟨3, 1, 2, 1, 2, 0, -2, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · unfold S3
    norm_num

end ECDLP.R967J0
