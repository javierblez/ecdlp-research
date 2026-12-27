import Mathlib

namespace ECDLP.R988

/-- Projective point on the j = 0 curve `E_b : Y^2 Z = X^3 + b Z^3`. -/
def OnProjJ0 {K : Type*} [Field K] (b X Y Z : K) : Prop :=
  Y ^ 2 * Z = X ^ 3 + b * Z ^ 3

/-- Renes-Costello-Batina (2016) complete projective addition, Algorithm 1
specialised to `a = 0`, `b3 = 3 * b`: the `X`-coordinate. -/
def rcb0AddX {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (X1 * Y2 + Y1 * X2) * (Y1 * Y2 - 3 * b * (Z1 * Z2))
    - (Y1 * Z2 + Z1 * Y2) * (3 * b * (X1 * Z2 + Z1 * X2))

/-- The `Y`-coordinate of the RCB-2016 `a = 0` addition. -/
def rcb0AddY {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (Y1 * Y2 - 3 * b * (Z1 * Z2)) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
    + (3 * (X1 * X2)) * (3 * b * (X1 * Z2 + Z1 * X2))

/-- The `Z`-coordinate of the RCB-2016 `a = 0` addition. -/
def rcb0AddZ {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (Y1 * Z2 + Z1 * Y2) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
    + (X1 * Y2 + Y1 * X2) * (3 * (X1 * X2))

/-- The `a = 0` RCB-2016 addition as a projective triple. -/
def rcb0Add {K : Type*} [Field K]
    (b X1 Y1 Z1 X2 Y2 Z2 : K) : K × K × K :=
  (rcb0AddX b X1 Y1 Z1 X2 Y2 Z2,
   rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
   rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)

/-- `beta^2 + beta + 1 = 0` implies `beta^3 = 1`. -/
lemma beta_cube {K : Type*} [Field K] (beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  have h : (beta - 1) * (beta ^ 2 + beta + 1) = beta ^ 3 - 1 := by ring
  have h' : beta ^ 3 - 1 = 0 := by
    rw [← h, hbeta, mul_zero]
  exact sub_eq_zero.mp h'

/-- Curve preservation under `phi(X, Y, Z) = (beta * X, Y, Z)`,
since `(beta * X)^3 = X^3`. -/
theorem onProjJ0_beta {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X Y Z : K) (h : OnProjJ0 b X Y Z) :
    OnProjJ0 b (beta * X) Y Z := by
  unfold OnProjJ0 at h ⊢
  have hx : (beta * X) ^ 3 = X ^ 3 := by
    rw [mul_pow, beta_cube beta hbeta, one_mul]
  rw [hx]
  exact h

/-- Exact `phi`-equivariance of the `X`-coordinate.  This is a pure
ring identity (every term acquires exactly one factor of `beta`),
so the hypothesis on `beta` is not needed. -/
theorem phi_X {K : Type*} [Field K] (b beta : K)
    (_hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddX b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddX
  ring

/-- Exact `phi`-equivariance of the `Y`-coordinate: the only
`beta`-dependence is a factor `beta^3 = 1`. -/
theorem phi_Y {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddY b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      rcb0AddY b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddY
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- Exact `phi`-equivariance of the `Z`-coordinate. -/
theorem phi_Z {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddZ b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddZ
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- Exact coordinatewise `phi`-equivariance of the full triple:
`rcb0Add(phi(P1), phi(P2)) = (beta * X3, Y3, Z3)`. -/
theorem phi_triple {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0Add b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      (beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2,
       rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
       rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0Add
  rw [phi_X b beta hbeta X1 Y1 Z1 X2 Y2 Z2,
    phi_Y b beta hbeta X1 Y1 Z1 X2 Y2 Z2,
    phi_Z b beta hbeta X1 Y1 Z1 X2 Y2 Z2]

/-- Exact `(-phi)`-equivariance of the `X`-coordinate for
`tau(X, Y, Z) = (-beta * X, Y, -Z)`; again a pure ring identity. -/
theorem tau_X {K : Type*} [Field K] (b beta : K)
    (_hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddX b (-(beta * X1)) Y1 (-Z1) (-(beta * X2)) Y2 (-Z2) =
      -(beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0AddX
  ring

/-- Exact `(-phi)`-equivariance of the `Y`-coordinate. -/
theorem tau_Y {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddY b (-(beta * X1)) Y1 (-Z1) (-(beta * X2)) Y2 (-Z2) =
      rcb0AddY b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddY
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- Exact `(-phi)`-equivariance of the `Z`-coordinate. -/
theorem tau_Z {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddZ b (-(beta * X1)) Y1 (-Z1) (-(beta * X2)) Y2 (-Z2) =
      -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0AddZ
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- Exact 6-fold `(-phi)`-equivariance of the full triple:
`rcb0Add(-phi(P1), -phi(P2)) = (-(beta * X3), Y3, -Z3)`. -/
theorem tau_triple {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0Add b (-(beta * X1)) Y1 (-Z1) (-(beta * X2)) Y2 (-Z2) =
      (-(beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2),
       rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
       -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)) := by
  unfold rcb0Add
  rw [tau_X b beta hbeta X1 Y1 Z1 X2 Y2 Z2,
    tau_Y b beta hbeta X1 Y1 Z1 X2 Y2 Z2,
    tau_Z b beta hbeta X1 Y1 Z1 X2 Y2 Z2]

/-- The three clauses of R988 Step 3, bundled as `H3 K`: curve
preservation under `phi`, exact coordinatewise `phi`-equivariance of
the `a = 0` RCB-2016 addition, and exact 6-fold `(-phi)`-equivariance. -/
def H3 (K : Type*) [Field K] : Prop :=
  (∀ (b beta : K), beta ^ 2 + beta + 1 = 0 →
    ∀ (X Y Z : K), OnProjJ0 b X Y Z → OnProjJ0 b (beta * X) Y Z) ∧
  (∀ (b beta : K), beta ^ 2 + beta + 1 = 0 →
    ∀ (X1 Y1 Z1 X2 Y2 Z2 : K),
      rcb0Add b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
        (beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2,
         rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
         rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)) ∧
  (∀ (b beta : K), beta ^ 2 + beta + 1 = 0 →
    ∀ (X1 Y1 Z1 X2 Y2 Z2 : K),
      rcb0Add b (-(beta * X1)) Y1 (-Z1) (-(beta * X2)) Y2 (-Z2) =
        (-(beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2),
         rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
         -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)))

/-- R988 Step 3 (`H3 K`) holds over every field `K`. -/
theorem H3_proved (K : Type*) [Field K] : H3 K :=
  ⟨fun b beta hbeta X Y Z h => onProjJ0_beta b beta hbeta X Y Z h,
   fun b beta hbeta X1 Y1 Z1 X2 Y2 Z2 =>
     phi_triple b beta hbeta X1 Y1 Z1 X2 Y2 Z2,
   fun b beta hbeta X1 Y1 Z1 X2 Y2 Z2 =>
     tau_triple b beta hbeta X1 Y1 Z1 X2 Y2 Z2⟩

end ECDLP.R988
