import Mathlib

namespace ECDLP.R988

/-- Projective point on the j = 0 curve `E_b : Y^2 Z = X^3 + b Z^3`. -/
def OnProjJ0 {K : Type*} [Field K] (b X Y Z : K) : Prop :=
  Y ^ 2 * Z = X ^ 3 + b * Z ^ 3

/-- Renes-Costello-Batina (2016) complete projective addition, Algorithm 1
specialised to `a = 0`, `b3 = 3 * b`. -/
def rcb0AddX {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (X1 * Y2 + Y1 * X2) * (Y1 * Y2 - 3 * b * (Z1 * Z2))
    - (Y1 * Z2 + Z1 * Y2) * (3 * b * (X1 * Z2 + Z1 * X2))

def rcb0AddY {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (Y1 * Y2 - 3 * b * (Z1 * Z2)) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
    + (3 * (X1 * X2)) * (3 * b * (X1 * Z2 + Z1 * X2))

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

/-- Curve preservation under the `X`-scaling `phi(X, Y, Z) = (beta*X, Y, Z)`. -/
theorem onProjJ0_beta {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X Y Z : K) (h : OnProjJ0 b X Y Z) :
    OnProjJ0 b (beta * X) Y Z := by
  unfold OnProjJ0 at h ⊢
  have hx : (beta * X) ^ 3 = X ^ 3 := by
    rw [mul_pow, beta_cube beta hbeta]
    ring
  rw [h, hx]

/-- Exact coordinatewise CM `phi`-equivariance of the `X`-coordinate. -/
theorem phi_X {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddX b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddX
  ring

/-- Exact coordinatewise CM `phi`-equivariance of the `Y`-coordinate. -/
theorem phi_Y {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddY b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      rcb0AddY b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddY
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- Exact coordinatewise CM `phi`-equivariance of the `Z`-coordinate. -/
theorem phi_Z {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddZ b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddZ
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- Exact coordinatewise CM `phi`-equivariance of the full RCB triple. -/
theorem phi_triple {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0Add b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      (beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2,
       rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
       rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2) := by
  rw [rcb0Add]
  exact Prod.ext (phi_X b beta hbeta X1 Y1 Z1 X2 Y2 Z2)
    (Prod.ext (phi_Y b beta hbeta X1 Y1 Z1 X2 Y2 Z2)
              (phi_Z b beta hbeta X1 Y1 Z1 X2 Y2 Z2))

/-- The order-6 automorphism `tau(X, Y, Z) = (-beta*X, Y, -Z)`
(projectively equal to `(beta*X, -Y, Z)`) and its exact `X`-equivariance. -/
theorem tau_X {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddX b (-(beta * X1)) Y1 (-(Z1)) (-(beta * X2)) Y2 (-(Z2)) =
      -(beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0AddX
  ring

/-- Exact 6-fold `(-phi)` equivariance of the `Y`-coordinate. -/
theorem tau_Y {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddY b (-(beta * X1)) Y1 (-(Z1)) (-(beta * X2)) Y2 (-(Z2)) =
      rcb0AddY b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddY
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- Exact 6-fold `(-phi)` equivariance of the `Z`-coordinate. -/
theorem tau_Z {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddZ b (-(beta * X1)) Y1 (-(Z1)) (-(beta * X2)) Y2 (-(Z2)) =
      -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0AddZ
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- Exact 6-fold `(-phi)` equivariance of the full RCB triple:
`rcb0Add(-phi(P1), -phi(P2)) = (-beta*X3, Y3, -Z3)`. -/
theorem tau_triple {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0Add b (-(beta * X1)) Y1 (-(Z1)) (-(beta * X2)) Y2 (-(Z2)) =
      (-(beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2),
       rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
       -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)) := by
  rw [rcb0Add]
  exact Prod.ext (tau_X b beta hbeta X1 Y1 Z1 X2 Y2 Z2)
    (Prod.ext (tau_Y b beta hbeta X1 Y1 Z1 X2 Y2 Z2)
              (tau_Z b beta hbeta X1 Y1 Z1 X2 Y2 Z2))

/-- The equivalent projective representative `tau(X, Y, Z) = (beta*X, -Y, Z)`
gives the same RCB output `(-beta*X3, Y3, -Z3)`. -/
theorem tau2_X {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddX b (beta * X1) (-Y1) Z1 (beta * X2) (-Y2) Z2 =
      -(beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0AddX
  ring

theorem tau2_Y {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddY b (beta * X1) (-Y1) Z1 (beta * X2) (-Y2) Z2 =
      rcb0AddY b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddY
  ring_nf
  rw [beta_cube beta hbeta]
  ring

theorem tau2_Z {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddZ b (beta * X1) (-Y1) Z1 (beta * X2) (-Y2) Z2 =
      -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0AddZ
  ring_nf
  rw [beta_cube beta hbeta]
  ring

/-- The equivalent representative `(beta*X, -Y, Z)` gives the same RCB triple. -/
theorem tau2_triple {K : Type*} [Field K] (b beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0Add b (beta * X1) (-Y1) Z1 (beta * X2) (-Y2) Z2 =
      (-(beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2),
       rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
       -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)) := by
  rw [rcb0Add]
  exact Prod.ext (tau2_X b beta hbeta X1 Y1 Z1 X2 Y2 Z2)
    (Prod.ext (tau2_Y b beta hbeta X1 Y1 Z1 X2 Y2 Z2)
              (tau2_Z b beta hbeta X1 Y1 Z1 X2 Y2 Z2))

/-- The three statements of R988 Step 3, bundled as `H3 K`: curve preservation
under the `X`-scaling `phi`, exact coordinatewise `phi`-equivariance of the
`a = 0` RCB-2016 addition, and exact 6-fold `(-phi)` (order-6 `tau`) equivariance. -/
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
      rcb0Add b (-(beta * X1)) Y1 (-(Z1)) (-(beta * X2)) Y2 (-(Z2)) =
        (-(beta * rcb0AddX b X1 Y1 Z1 X2 Y2 Z2),
         rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
         -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)))

/-- `R988 Step 3` (`H3 K`) holds over every field `K`. -/
theorem H3_proved (K : Type*) [Field K] : H3 K := by
  refine ⟨?_, ?_, ?_⟩
  · intro b beta hbeta X Y Z h
    exact onProjJ0_beta b beta hbeta X Y Z h
  · intro b beta hbeta X1 Y1 Z1 X2 Y2 Z2
    exact phi_triple b beta hbeta X1 Y1 Z1 X2 Y2 Z2
  · intro b beta hbeta X1 Y1 Z1 X2 Y2 Z2
    exact tau_triple b beta hbeta X1 Y1 Z1 X2 Y2 Z2

end ECDLP.R988