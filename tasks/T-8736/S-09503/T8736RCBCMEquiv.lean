import Mathlib.Tactic

/-!
# T-8736 (`ECDLP.R409J0.H3`): CM beta-equivariance of RCB Algorithm 7

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R409J0`.

For any commutative ring `R` and `beta` with `beta^2 + beta + 1 = 0` (so
`beta^3 = 1`), applying the CM map `phi(X : Y : Z) = (beta*X : Y : Z)` to
both inputs of RCB Algorithm 7 yields `(beta*X3, Y3, Z3)` identically:
`rcbAlg7 b (beta*X1) Y1 Z1 (beta*X2) Y2 Z2 = (beta*X3, Y3, Z3)`.
-/

namespace ECDLP.R409J0

/-- Straight-line RCB Algorithm 7 complete projective addition for `a = 0`. -/
def rcbAlg7 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let y3_0 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let t0_1 := (t0 + t0) + t0
  let t2_1 := b3 * t2
  let z3_0 := t1 + t2_1
  let t1_1 := t1 - t2_1
  let y3_1 := b3 * y3_0
  let x3 := t3 * t1_1 - t4 * y3_1
  let y3 := t1_1 * z3_0 + y3_1 * t0_1
  let z3 := z3_0 * t4 + t0_1 * t3
  (x3, y3, z3)

/-- `beta^2 + beta + 1 = 0` implies `beta^3 = 1` over any commutative ring. -/
theorem beta_cube_of_quadratic {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

/-- Exact coordinatewise CM `beta`-equivariance of RCB Algorithm 7 whenever
`beta^2 + beta + 1 = 0`. -/
theorem rcbAlg7_cm_equivariant {R : Type*} [CommRing R]
    (b beta X1 Y1 Z1 X2 Y2 Z2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    rcbAlg7 b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      let p := rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2
      (beta * p.1, p.2.1, p.2.2) := by
  have h3 : beta ^ 3 = 1 := beta_cube_of_quadratic beta hbeta
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · linear_combination 9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1) * h3
  · linear_combination 3 * X1 * X2 * (X1 * Y2 + X2 * Y1) * h3

/-- **T-8736 target theorem `ECDLP.R409J0.H3`**: CM beta-equivariance of
RCB Algorithm 7 under `beta^2 + beta + 1 = 0`. -/
theorem H3 {R : Type*} [CommRing R]
    (b beta X1 Y1 Z1 X2 Y2 Z2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    rcbAlg7 b (beta * X1) Y1 Z1 (beta * X2) Y2 Z2 =
      let p := rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2
      (beta * p.1, p.2.1, p.2.2) :=
  rcbAlg7_cm_equivariant b beta X1 Y1 Z1 X2 Y2 Z2 hbeta

end ECDLP.R409J0
