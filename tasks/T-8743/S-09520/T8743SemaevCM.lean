import Mathlib.Tactic

/-!
# T-8743 (`ECDLP.R410J0.H2`): Semaev S_3 diagonal CM beta-equivariance,
trivial phi-orbit zero locus, and 3-fold beta-norm descent

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R410J0`.
-/

namespace ECDLP.R410J0

/-- Semaev S_3 in symmetric-polynomial form. -/
def s3 {R : Type*} [CommRing R] (b X1 X2 X3 : R) : R :=
  let e1 := X1 + X2 + X3
  let e2 := X1 * X2 + X2 * X3 + X3 * X1
  let e3 := X1 * X2 * X3
  e2 ^ 2 - 4 * e1 * (e3 + b)

/-- Quadratic coefficient `A` of `S_3` in `X1`. -/
def s3A {R : Type*} [CommRing R] (_b X2 X3 : R) : R :=
  (X2 - X3) ^ 2

/-- Linear coefficient `B` of `S_3` in `X1`. -/
def s3B {R : Type*} [CommRing R] (b X2 X3 : R) : R :=
  -2 * (X2 * X3 * (X2 + X3) + 2 * b)

/-- Constant coefficient `C` of `S_3` in `X1`. -/
def s3C {R : Type*} [CommRing R] (b X2 X3 : R) : R :=
  X2 ^ 2 * X3 ^ 2 - 4 * b * (X2 + X3)

/-- `S_3` as a quadratic in its first argument. -/
theorem s3_quadratic_X1 {R : Type*} [CommRing R] (b X1 X2 X3 : R) :
    s3 b X1 X2 X3 =
      s3A b X2 X3 * X1 ^ 2 + s3B b X2 X3 * X1 + s3C b X2 X3 := by
  unfold s3 s3A s3B s3C
  ring

/-- `beta^2 + beta + 1 = 0` implies `beta^3 = 1`. -/
theorem beta_cube_of_quadratic {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

/-- Diagonal CM beta-equivariance. -/
theorem s3_beta_equivariant {R : Type*} [CommRing R]
    (b beta X1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    s3 b (beta * X1) (beta * X2) (beta * X3) =
        beta * s3 b X1 X2 X3 ∧
      s3 b (beta ^ 2 * X1) (beta ^ 2 * X2) (beta ^ 2 * X3) =
        beta ^ 2 * s3 b X1 X2 X3 := by
  have h3 : beta ^ 3 = 1 := beta_cube_of_quadratic beta hbeta
  unfold s3
  constructor
  · linear_combination
      (beta * ((X1 * X2 + X2 * X3 + X3 * X1) ^ 2 -
        4 * (X1 + X2 + X3) * (X1 * X2 * X3))) * h3
  · linear_combination
      (beta ^ 2 * (beta ^ 3 + 1) *
        ((X1 * X2 + X2 * X3 + X3 * X1) ^ 2 -
          4 * (X1 + X2 + X3) * (X1 * X2 * X3))) * h3

/-- Trivial phi-orbit vanishing: `S_3 b x (beta*x) (beta^2*x) = 0`. -/
theorem s3_phi_orbit_zero {R : Type*} [CommRing R]
    (b beta x : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    s3 b x (beta * x) (beta ^ 2 * x) = 0 := by
  have h3 : beta ^ 3 = 1 := beta_cube_of_quadratic beta hbeta
  unfold s3
  linear_combination
    (x * (-4 * b + beta ^ 4 * x ^ 3 - 3 * beta ^ 3 * x ^ 3 +
      beta ^ 2 * x ^ 3)) * hbeta

/-- Exact 3-fold quadratic beta-norm identity. -/
theorem norm3_identity {R : Type*} [CommRing R]
    (A B C t beta : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    (A * t ^ 2 + B * t + C) *
        (A * (beta * t) ^ 2 + B * (beta * t) + C) *
        (A * (beta ^ 2 * t) ^ 2 + B * (beta ^ 2 * t) + C) =
      A ^ 3 * (t ^ 3) ^ 2 + (B ^ 3 - 3 * A * B * C) * t ^ 3 + C ^ 3 := by
  linear_combination
    (t * (A * t ^ 2 + B * t + C) *
      (A ^ 2 * beta ^ 4 * t ^ 3 - A ^ 2 * beta ^ 3 * t ^ 3 +
        A ^ 2 * beta * t ^ 3 - A ^ 2 * t ^ 3 +
        A * B * beta ^ 3 * t ^ 2 - A * B * beta * t ^ 2 +
        A * B * t ^ 2 + A * C * beta ^ 2 * t - A * C * beta * t +
        A * C * t + B ^ 2 * beta * t - B ^ 2 * t + B * C)) * hbeta

/-- Semaev `S_3` descent to `u_1 = X_1^3` via the exact 3-fold beta-norm. -/
theorem s3_norm_descent {R : Type*} [CommRing R]
    (b beta X1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    s3 b X1 X2 X3 * s3 b (beta * X1) X2 X3 * s3 b (beta ^ 2 * X1) X2 X3 =
      (s3A b X2 X3) ^ 3 * (X1 ^ 3) ^ 2 +
        ((s3B b X2 X3) ^ 3 -
          3 * s3A b X2 X3 * s3B b X2 X3 * s3C b X2 X3) * X1 ^ 3 +
        (s3C b X2 X3) ^ 3 := by
  rw [s3_quadratic_X1 b X1 X2 X3,
    s3_quadratic_X1 b (beta * X1) X2 X3,
    s3_quadratic_X1 b (beta ^ 2 * X1) X2 X3]
  exact norm3_identity (s3A b X2 X3) (s3B b X2 X3) (s3C b X2 X3)
    X1 beta hbeta

/-- **T-8743 target theorem `ECDLP.R410J0.H2`**. -/
theorem H2 {R : Type*} [CommRing R]
    (b beta X1 X2 X3 A B C t x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    s3 b (beta * X1) (beta * X2) (beta * X3) =
        beta * s3 b X1 X2 X3 ∧
      s3 b (beta ^ 2 * X1) (beta ^ 2 * X2) (beta ^ 2 * X3) =
        beta ^ 2 * s3 b X1 X2 X3 ∧
      s3 b x (beta * x) (beta ^ 2 * x) = 0 ∧
      (A * t ^ 2 + B * t + C) *
          (A * (beta * t) ^ 2 + B * (beta * t) + C) *
          (A * (beta ^ 2 * t) ^ 2 + B * (beta ^ 2 * t) + C) =
        A ^ 3 * (t ^ 3) ^ 2 + (B ^ 3 - 3 * A * B * C) * t ^ 3 + C ^ 3 ∧
      s3 b X1 X2 X3 * s3 b (beta * X1) X2 X3 * s3 b (beta ^ 2 * X1) X2 X3 =
        (s3A b X2 X3) ^ 3 * (X1 ^ 3) ^ 2 +
          ((s3B b X2 X3) ^ 3 -
            3 * s3A b X2 X3 * s3B b X2 X3 * s3C b X2 X3) * X1 ^ 3 +
          (s3C b X2 X3) ^ 3 := by
  exact ⟨(s3_beta_equivariant b beta X1 X2 X3 hbeta).1,
    (s3_beta_equivariant b beta X1 X2 X3 hbeta).2,
    s3_phi_orbit_zero b beta x hbeta,
    norm3_identity A B C t beta hbeta,
    s3_norm_descent b beta X1 X2 X3 hbeta⟩

end ECDLP.R410J0
