import Mathlib.Tactic

/-!
# T-8744 (`ECDLP.R410J0.H3`): 9-fold phi-orbit quotient norm N_9,
independent beta-invariance in all three arguments, and exact degree-6
leading coefficient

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

/-- One three-factor row of the 9-fold quotient norm (varying `X2` over its
three `beta`-orbit representatives at fixed first argument). -/
def row1 {R : Type*} [CommRing R] (b beta Y1 X2 X3 : R) : R :=
  s3 b Y1 X2 X3 *
    s3 b Y1 (beta * X2) X3 *
    s3 b Y1 (beta ^ 2 * X2) X3

/-- 9-fold phi-orbit quotient norm `N_9` as the product over the three
`beta`-orbit rows of `X1`. -/
def N9 {R : Type*} [CommRing R] (b beta X1 X2 X3 : R) : R :=
  row1 b beta X1 X2 X3 *
    row1 b beta (beta * X1) X2 X3 *
    row1 b beta (beta ^ 2 * X1) X2 X3

/-- 3-fold norm `R_3` in the first argument. -/
def R3 {R : Type*} [CommRing R] (b beta X1 X2 X3 : R) : R :=
  s3 b X1 X2 X3 *
    s3 b (beta * X1) X2 X3 *
    s3 b (beta ^ 2 * X1) X2 X3

/-- `beta^2 + beta + 1 = 0` implies `beta^3 = 1`. -/
theorem beta_cube {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

/-- Diagonal CM beta-equivariance of `S_3`. -/
theorem s3_beta_equivariant {R : Type*} [CommRing R]
    (b beta X1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    s3 b (beta * X1) (beta * X2) (beta * X3) = beta * s3 b X1 X2 X3 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  unfold s3
  linear_combination
    (beta * ((X1 * X2 + X2 * X3 + X3 * X1) ^ 2 -
      4 * (X1 + X2 + X3) * (X1 * X2 * X3))) * h3

/-- `row1` is invariant under multiplying its `X2` argument by `beta`. -/
theorem row1_beta_X2 {R : Type*} [CommRing R]
    (b beta Y1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    row1 b beta Y1 (beta * X2) X3 = row1 b beta Y1 X2 X3 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have h1 : beta * (beta * X2) = beta ^ 2 * X2 := by ring
  have h2 : beta ^ 2 * (beta * X2) = X2 := by
    calc
      beta ^ 2 * (beta * X2) = beta ^ 3 * X2 := by ring
      _ = X2 := by rw [h3, one_mul]
  unfold row1
  rw [h1, h2]
  ring

/-- `row1` is invariant under multiplying its `X2` argument by `beta^2`. -/
theorem row1_beta2_X2 {R : Type*} [CommRing R]
    (b beta Y1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    row1 b beta Y1 (beta ^ 2 * X2) X3 = row1 b beta Y1 X2 X3 := by
  have h := row1_beta_X2 b beta Y1 (beta * X2) X3 hbeta
  have harg : beta * (beta * X2) = beta ^ 2 * X2 := by ring
  rw [harg] at h
  exact h.trans (row1_beta_X2 b beta Y1 X2 X3 hbeta)

/-- `N_9` is invariant under multiplying `X1` by `beta`. -/
theorem N9_beta_X1 {R : Type*} [CommRing R]
    (b beta X1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    N9 b beta (beta * X1) X2 X3 = N9 b beta X1 X2 X3 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have h1 : beta * (beta * X1) = beta ^ 2 * X1 := by ring
  have h2 : beta ^ 2 * (beta * X1) = X1 := by
    calc
      beta ^ 2 * (beta * X1) = beta ^ 3 * X1 := by ring
      _ = X1 := by rw [h3, one_mul]
  unfold N9
  rw [h1, h2]
  ring

/-- `N_9` is invariant under multiplying `X2` by `beta`. -/
theorem N9_beta_X2 {R : Type*} [CommRing R]
    (b beta X1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    N9 b beta X1 (beta * X2) X3 = N9 b beta X1 X2 X3 := by
  unfold N9
  rw [row1_beta_X2 b beta X1 X2 X3 hbeta,
    row1_beta_X2 b beta (beta * X1) X2 X3 hbeta,
    row1_beta_X2 b beta (beta ^ 2 * X1) X2 X3 hbeta]

/-- Key shifted-row identity: scaling the first and third arguments by
`beta` leaves the three-factor row unchanged (three diagonal equivariance
factors give `beta^3 = 1`). -/
theorem row1_betaY_betaX3 {R : Type*} [CommRing R]
    (b beta Y1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    row1 b beta (beta * Y1) X2 (beta * X3) = row1 b beta Y1 X2 X3 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have hY : beta * (beta ^ 2 * X2) = X2 := by
    calc
      beta * (beta ^ 2 * X2) = beta ^ 3 * X2 := by ring
      _ = X2 := by rw [h3, one_mul]
  have hY2 : beta * (beta * X2) = beta ^ 2 * X2 := by ring
  have t0 : s3 b (beta * Y1) X2 (beta * X3) =
      beta * s3 b Y1 (beta ^ 2 * X2) X3 := by
    have h := s3_beta_equivariant b beta Y1 (beta ^ 2 * X2) X3 hbeta
    rw [hY] at h
    exact h
  have t1 : s3 b (beta * Y1) (beta * X2) (beta * X3) =
      beta * s3 b Y1 X2 X3 :=
    s3_beta_equivariant b beta Y1 X2 X3 hbeta
  have t2 : s3 b (beta * Y1) (beta ^ 2 * X2) (beta * X3) =
      beta * s3 b Y1 (beta * X2) X3 := by
    have h := s3_beta_equivariant b beta Y1 (beta * X2) X3 hbeta
    rw [hY2] at h
    exact h
  unfold row1
  rw [t0, t1, t2]
  calc
    beta * s3 b Y1 (beta ^ 2 * X2) X3 *
        (beta * s3 b Y1 X2 X3) *
        (beta * s3 b Y1 (beta * X2) X3) =
      beta ^ 3 * (s3 b Y1 (beta ^ 2 * X2) X3 *
        s3 b Y1 X2 X3 * s3 b Y1 (beta * X2) X3) := by ring
    _ = s3 b Y1 (beta ^ 2 * X2) X3 *
        s3 b Y1 X2 X3 * s3 b Y1 (beta * X2) X3 := by
      rw [h3, one_mul]
    _ = s3 b Y1 X2 X3 *
        s3 b Y1 (beta * X2) X3 *
        s3 b Y1 (beta ^ 2 * X2) X3 := by ring

/-- `N_9` is invariant under multiplying `X3` by `beta`. -/
theorem N9_beta_X3 {R : Type*} [CommRing R]
    (b beta X1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    N9 b beta X1 X2 (beta * X3) = N9 b beta X1 X2 X3 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have h23 : beta * (beta ^ 2 * X1) = X1 := by
    calc
      beta * (beta ^ 2 * X1) = beta ^ 3 * X1 := by ring
      _ = X1 := by rw [h3, one_mul]
  have r0 : row1 b beta X1 X2 (beta * X3) =
      row1 b beta (beta ^ 2 * X1) X2 X3 := by
    have h := row1_betaY_betaX3 b beta (beta ^ 2 * X1) X2 X3 hbeta
    rwa [h23] at h
  have r1 : row1 b beta (beta * X1) X2 (beta * X3) =
      row1 b beta X1 X2 X3 :=
    row1_betaY_betaX3 b beta X1 X2 X3 hbeta
  have r2 : row1 b beta (beta ^ 2 * X1) X2 (beta * X3) =
      row1 b beta (beta * X1) X2 X3 := by
    have h := row1_betaY_betaX3 b beta (beta * X1) X2 X3 hbeta
    rw [show beta * (beta * X1) = beta ^ 2 * X1 by ring] at h
    exact h
  unfold N9
  rw [r0, r1, r2]
  ring

/-- Equivalence of the row expansion with the product of three 3-fold
norms `R_3`. -/
theorem N9_eq_R3_product {R : Type*} [CommRing R]
    (b beta X1 X2 X3 : R) :
    N9 b beta X1 X2 X3 =
      R3 b beta X1 X2 X3 *
        R3 b beta X1 (beta * X2) X3 *
        R3 b beta X1 (beta ^ 2 * X2) X3 := by
  unfold N9 row1 R3
  ring

/-- Exact linear factor product
`(X2 - X3)(beta X2 - X3)(beta^2 X2 - X3) = X2^3 - X3^3`. -/
theorem linear_orbit_product {R : Type*} [CommRing R]
    (beta X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    (X2 - X3) * (beta * X2 - X3) * (beta ^ 2 * X2 - X3) =
      X2 ^ 3 - X3 ^ 3 := by
  linear_combination
    (X2 * (X2 - X3) * (X2 * beta - X2 - X3)) * hbeta

/-- Exact leading `u_1^6` coefficient identity. -/
theorem leading_u1_6_identity {R : Type*} [CommRing R]
    (beta X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    ((X2 - X3) ^ 2) ^ 3 *
        (((beta * X2 - X3) ^ 2) ^ 3) *
        (((beta ^ 2 * X2 - X3) ^ 2) ^ 3) =
      (X2 ^ 3 - X3 ^ 3) ^ 6 := by
  have hlin := linear_orbit_product beta X2 X3 hbeta
  calc
    ((X2 - X3) ^ 2) ^ 3 *
        (((beta * X2 - X3) ^ 2) ^ 3) *
        (((beta ^ 2 * X2 - X3) ^ 2) ^ 3) =
      ((X2 - X3) * (beta * X2 - X3) * (beta ^ 2 * X2 - X3)) ^ 6 := by
        ring
    _ = (X2 ^ 3 - X3 ^ 3) ^ 6 := by rw [hlin]

/-- Over an integral domain with distinct phi-orbits `X2^3 != X3^3`, the
leading `u_1^6` coefficient is nonzero. -/
theorem leading_u1_6_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (beta X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0)
    (hdistinct : X2 ^ 3 ≠ X3 ^ 3) :
    ((X2 - X3) ^ 2) ^ 3 *
        (((beta * X2 - X3) ^ 2) ^ 3) *
        (((beta ^ 2 * X2 - X3) ^ 2) ^ 3) ≠ 0 := by
  rw [leading_u1_6_identity beta X2 X3 hbeta]
  exact pow_ne_zero 6 (sub_ne_zero.mpr hdistinct)

/-- **T-8744 target theorem `ECDLP.R410J0.H3`**. -/
theorem H3 {R : Type*} [CommRing R]
    (b beta X1 X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    N9 b beta (beta * X1) X2 X3 = N9 b beta X1 X2 X3 ∧
      N9 b beta X1 (beta * X2) X3 = N9 b beta X1 X2 X3 ∧
      N9 b beta X1 X2 (beta * X3) = N9 b beta X1 X2 X3 ∧
      ((X2 - X3) ^ 2) ^ 3 *
          (((beta * X2 - X3) ^ 2) ^ 3) *
          (((beta ^ 2 * X2 - X3) ^ 2) ^ 3) =
        (X2 ^ 3 - X3 ^ 3) ^ 6 ∧
      N9 b beta X1 X2 X3 =
        R3 b beta X1 X2 X3 *
          R3 b beta X1 (beta * X2) X3 *
          R3 b beta X1 (beta ^ 2 * X2) X3 := by
  exact ⟨N9_beta_X1 b beta X1 X2 X3 hbeta,
    N9_beta_X2 b beta X1 X2 X3 hbeta,
    N9_beta_X3 b beta X1 X2 X3 hbeta,
    leading_u1_6_identity beta X2 X3 hbeta,
    N9_eq_R3_product b beta X1 X2 X3⟩

/-- Domain non-vanishing companion to `H3`. -/
theorem H3_domain {R : Type*} [CommRing R] [IsDomain R]
    (beta X2 X3 : R) (hbeta : beta ^ 2 + beta + 1 = 0)
    (hdistinct : X2 ^ 3 ≠ X3 ^ 3) :
    ((X2 - X3) ^ 2) ^ 3 *
        (((beta * X2 - X3) ^ 2) ^ 3) *
        (((beta ^ 2 * X2 - X3) ^ 2) ^ 3) ≠ 0 :=
  leading_u1_6_ne_zero beta X2 X3 hbeta hdistinct

end ECDLP.R410J0
