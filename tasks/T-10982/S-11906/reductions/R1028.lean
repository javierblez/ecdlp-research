import Mathlib
import Mathlib.Tactic

/-!
# ECDLP.R1028.H1: Exact `a = 0` Jacobian-projective mixed-addition `phi`-equivariance

For the prime-order `j = 0` CM curve family
`E_b / F_p : y^2 = x^3 + b` (`a = 0`, `b != 0`) with order-3 endomorphism
`phi(x, y) = (beta * x, y)`, where `beta^2 + beta + 1 = 0` (hence `beta^3 = 1`),
we formalize the Jacobian-affine mixed addition map

* `U2 = x2 * Z1^2`
* `S2 = y2 * Z1^3`
* `H  = U2 - X1`
* `R  = S2 - Y1`
* `X3 = R^2 - H^3 - 2 * X1 * H^2`
* `Y3 = R * (X1 * H^2 - X3) - Y1 * H^3`
* `Z3 = Z1 * H`

and prove, over any commutative ring with `beta^2 + beta + 1 = 0`:

1. `H(beta*X1, beta*x2, Z1) = beta * H(X1, x2, Z1)` and
   `Z3(beta*X1, beta*x2, Z1) = beta * Z3(X1, x2, Z1)` (exact identities, no hypothesis needed);
2. `X3(beta*X1, Y1, Z1, beta*x2, y2) = X3(X1, Y1, Z1, x2, y2)` and
   `Y3(beta*X1, Y1, Z1, beta*x2, y2) = Y3(X1, Y1, Z1, x2, y2)`;
3. `beta * (beta * Z3)^2 = Z3^2` and `(beta * Z3)^3 = Z3^3`,
   so `(X3, Y3, beta * Z3)` represents `phi(P1 + P2)` in Jacobian coordinates
   (since `(beta*Z)^2 = beta^2*Z^2` and `(beta*Z)^3 = Z^3`).

An integer corollary `H1_div` writes the four non-trivial conditions as explicit
divisibilities by an integer `p` whenever `p | beta^2 + beta + 1`.

All theorems use only standard axioms; there is no `sorry` and no custom axiom.
-/

namespace ECDLP
namespace R1028

/-- Derive `beta^3 = 1` from `beta^2 + beta + 1 = 0` in any commutative ring. -/
theorem beta_cube {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  have hzero : (beta - 1) * (beta ^ 2 + beta + 1) = 0 := by
    rw [hbeta, mul_zero]
  calc
    beta ^ 3 = (beta - 1) * (beta ^ 2 + beta + 1) + 1 := by ring
    _ = 0 + 1 := by rw [hzero]
    _ = 1 := by ring

/-- `U2 = x2 * Z1^2`. -/
def U2 {R : Type*} [CommRing R] (x2 Z1 : R) : R := x2 * Z1 ^ 2

/-- `S2 = y2 * Z1^3`. -/
def S2 {R : Type*} [CommRing R] (y2 Z1 : R) : R := y2 * Z1 ^ 3

/-- `H = U2 - X1 = x2 * Z1^2 - X1`. -/
def H {R : Type*} [CommRing R] (X1 x2 Z1 : R) : R := U2 x2 Z1 - X1

/-- `R = S2 - Y1 = y2 * Z1^3 - Y1`. -/
def Rmix {R : Type*} [CommRing R] (Y1 y2 Z1 : R) : R := S2 y2 Z1 - Y1

/-- `X3 = R^2 - H^3 - 2 * X1 * H^2`. -/
def X3 {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R :=
  Rmix Y1 y2 Z1 ^ 2 - H X1 x2 Z1 ^ 3 - 2 * X1 * H X1 x2 Z1 ^ 2

/-- `Y3 = R * (X1 * H^2 - X3) - Y1 * H^3`. -/
def Y3 {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R :=
  Rmix Y1 y2 Z1 * (X1 * H X1 x2 Z1 ^ 2 - X3 X1 Y1 Z1 x2 y2)
    - Y1 * H X1 x2 Z1 ^ 3

/-- `Z3 = Z1 * H`. -/
def Z3 {R : Type*} [CommRing R] (X1 x2 Z1 : R) : R := Z1 * H X1 x2 Z1

/-- `H` is exactly `beta`-equivariant (holds in any commutative ring). -/
theorem H_phi {R : Type*} [CommRing R] (beta X1 x2 Z1 : R) :
    H (beta * X1) (beta * x2) Z1 = beta * H X1 x2 Z1 := by
  simp only [H, U2]
  ring

/-- `Z3` is exactly `beta`-equivariant (holds in any commutative ring). -/
theorem Z3_phi {R : Type*} [CommRing R] (beta X1 x2 Z1 : R) :
    Z3 (beta * X1) (beta * x2) Z1 = beta * Z3 X1 x2 Z1 := by
  simp only [Z3]
  rw [H_phi]
  ring

/-- `X3` is invariant under applying `beta` to the `X`-coordinates when `beta^3 = 1`. -/
theorem X3_phi {R : Type*} [CommRing R] (beta : R) (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 x2 y2 : R) :
    X3 (beta * X1) Y1 Z1 (beta * x2) y2 = X3 X1 Y1 Z1 x2 y2 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  simp only [X3]
  rw [H_phi beta X1 x2 Z1]
  have hcube : (beta * H X1 x2 Z1) ^ 3 = H X1 x2 Z1 ^ 3 := by
    rw [mul_pow, h3, one_mul]
  have hsq : (beta * H X1 x2 Z1) ^ 2 = beta ^ 2 * H X1 x2 Z1 ^ 2 := by
    rw [mul_pow]
  have hterm : 2 * (beta * X1) * (beta ^ 2 * H X1 x2 Z1 ^ 2)
      = 2 * X1 * H X1 x2 Z1 ^ 2 := by
    have hre : 2 * (beta * X1) * (beta ^ 2 * H X1 x2 Z1 ^ 2)
        = beta ^ 3 * (2 * X1 * H X1 x2 Z1 ^ 2) := by ring
    rw [hre, h3, one_mul]
  rw [hcube, hsq, hterm]

/-- `Y3` is invariant under applying `beta` to the `X`-coordinates when `beta^3 = 1`. -/
theorem Y3_phi {R : Type*} [CommRing R] (beta : R) (hbeta : beta ^ 2 + beta + 1 = 0)
    (X1 Y1 Z1 x2 y2 : R) :
    Y3 (beta * X1) Y1 Z1 (beta * x2) y2 = Y3 X1 Y1 Z1 x2 y2 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have hH := H_phi beta X1 x2 Z1
  have hX := X3_phi beta hbeta X1 Y1 Z1 x2 y2
  simp only [Y3]
  rw [hH, hX]
  ring_nf
  rw [h3]
  ring

/-- `(beta * Z3)` has the same square as `Z3` up to the exact factor `beta^2`:
`beta * (beta * Z3)^2 = Z3^2`. -/
theorem Z3_equiv_sq {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) (X1 x2 Z1 : R) :
    beta * (beta * Z3 X1 x2 Z1) ^ 2 = Z3 X1 x2 Z1 ^ 2 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have hre : beta * (beta * Z3 X1 x2 Z1) ^ 2
      = beta ^ 3 * Z3 X1 x2 Z1 ^ 2 := by ring
  rw [hre, h3, one_mul]

/-- `(beta * Z3)^3 = Z3^3`. -/
theorem Z3_equiv_cube {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) (X1 x2 Z1 : R) :
    (beta * Z3 X1 x2 Z1) ^ 3 = Z3 X1 x2 Z1 ^ 3 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  rw [mul_pow, h3, one_mul]

/-- Bundled main theorem `ECDLP.R1028.H1`: all exact mixed-addition
`phi`-equivariance identities over any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) (X1 Y1 Z1 x2 y2 : R) :
    (H (beta * X1) (beta * x2) Z1 = beta * H X1 x2 Z1) ∧
    (Z3 (beta * X1) (beta * x2) Z1 = beta * Z3 X1 x2 Z1) ∧
    (X3 (beta * X1) Y1 Z1 (beta * x2) y2 = X3 X1 Y1 Z1 x2 y2) ∧
    (Y3 (beta * X1) Y1 Z1 (beta * x2) y2 = Y3 X1 Y1 Z1 x2 y2) ∧
    (beta * (beta * Z3 X1 x2 Z1) ^ 2 = Z3 X1 x2 Z1 ^ 2) ∧
    ((beta * Z3 X1 x2 Z1) ^ 3 = Z3 X1 x2 Z1 ^ 3) := by
  refine ⟨H_phi beta X1 x2 Z1, Z3_phi beta X1 x2 Z1,
    X3_phi beta hbeta X1 Y1 Z1 x2 y2, Y3_phi beta hbeta X1 Y1 Z1 x2 y2,
    Z3_equiv_sq beta hbeta X1 x2 Z1, Z3_equiv_cube beta hbeta X1 x2 Z1⟩

/-- Alias for the bundled main theorem. -/
theorem H1_main {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) (X1 Y1 Z1 x2 y2 : R) :
    (H (beta * X1) (beta * x2) Z1 = beta * H X1 x2 Z1) ∧
    (Z3 (beta * X1) (beta * x2) Z1 = beta * Z3 X1 x2 Z1) ∧
    (X3 (beta * X1) Y1 Z1 (beta * x2) y2 = X3 X1 Y1 Z1 x2 y2) ∧
    (Y3 (beta * X1) Y1 Z1 (beta * x2) y2 = Y3 X1 Y1 Z1 x2 y2) ∧
    (beta * (beta * Z3 X1 x2 Z1) ^ 2 = Z3 X1 x2 Z1 ^ 2) ∧
    ((beta * Z3 X1 x2 Z1) ^ 3 = Z3 X1 x2 Z1 ^ 3) :=
  H1 beta hbeta X1 Y1 Z1 x2 y2

/-! ## Integer divisibility form -/

/-- If `p` divides `beta^2 + beta + 1` over `Int`, then `p` divides `beta^3 - 1`. -/
theorem beta_cube_dvd (p beta : ℤ) (hp : p ∣ beta ^ 2 + beta + 1) :
    p ∣ beta ^ 3 - 1 := by
  rcases hp with ⟨k, hk⟩
  have hEq : beta ^ 3 - 1 = (beta - 1) * (beta ^ 2 + beta + 1) := by ring
  refine ⟨(beta - 1) * k, ?_⟩
  rw [hEq, hk]
  ring

/-- Integer divisibility form of `ECDLP.R1028.H1`, matching the task statement:
whenever `p | beta^2 + beta + 1`, the `H` and `Z3` identities hold in `Z`, and
`p` divides the `X3`, `Y3`, and Jacobian-equivalence differences. -/
theorem H1_div (p beta X1 Y1 Z1 x2 y2 : ℤ)
    (hp : p ∣ beta ^ 2 + beta + 1) :
    (H (beta * X1) (beta * x2) Z1 = beta * H X1 x2 Z1) ∧
    (Z3 (beta * X1) (beta * x2) Z1 = beta * Z3 X1 x2 Z1) ∧
    p ∣ (X3 (beta * X1) Y1 Z1 (beta * x2) y2 - X3 X1 Y1 Z1 x2 y2) ∧
    p ∣ (Y3 (beta * X1) Y1 Z1 (beta * x2) y2 - Y3 X1 Y1 Z1 x2 y2) ∧
    p ∣ (beta * (beta * Z3 X1 x2 Z1) ^ 2 - Z3 X1 x2 Z1 ^ 2) ∧
    p ∣ ((beta * Z3 X1 x2 Z1) ^ 3 - Z3 X1 x2 Z1 ^ 3) := by
  have hbet3 : p ∣ beta ^ 3 - 1 := beta_cube_dvd p beta hp
  rcases hbet3 with ⟨kd, hkd⟩
  have hH := H_phi beta X1 x2 Z1
  have hZ := Z3_phi beta X1 x2 Z1
  -- X3 difference identity and witness
  have hXeq : X3 (beta * X1) Y1 Z1 (beta * x2) y2 - X3 X1 Y1 Z1 x2 y2
      = -(beta ^ 3 - 1) *
          (H X1 x2 Z1 ^ 3 + 2 * X1 * H X1 x2 Z1 ^ 2) := by
    simp only [X3]
    rw [H_phi beta X1 x2 Z1]
    ring
  let kx : ℤ := -kd * (H X1 x2 Z1 ^ 3 + 2 * X1 * H X1 x2 Z1 ^ 2)
  have hXval : X3 (beta * X1) Y1 Z1 (beta * x2) y2 - X3 X1 Y1 Z1 x2 y2
      = p * kx := by
    rw [hXeq, hkd]
    simp only [kx]
    ring
  have hXdiv : p ∣ (X3 (beta * X1) Y1 Z1 (beta * x2) y2 - X3 X1 Y1 Z1 x2 y2) :=
    ⟨kx, hXval⟩
  -- Y3 difference identity and witness
  have hYeq : Y3 (beta * X1) Y1 Z1 (beta * x2) y2 - Y3 X1 Y1 Z1 x2 y2
      = Rmix Y1 y2 Z1 *
            ((beta ^ 3 - 1) * X1 * H X1 x2 Z1 ^ 2
              - (X3 (beta * X1) Y1 Z1 (beta * x2) y2 - X3 X1 Y1 Z1 x2 y2))
          - Y1 * (beta ^ 3 - 1) * H X1 x2 Z1 ^ 3 := by
    simp only [Y3]
    rw [H_phi beta X1 x2 Z1]
    ring
  let ky : ℤ := Rmix Y1 y2 Z1 * (kd * X1 * H X1 x2 Z1 ^ 2 - kx)
      - Y1 * kd * H X1 x2 Z1 ^ 3
  have hYval : Y3 (beta * X1) Y1 Z1 (beta * x2) y2 - Y3 X1 Y1 Z1 x2 y2
      = p * ky := by
    rw [hYeq, hkd, hXval]
    simp only [ky]
    ring
  have hYdiv : p ∣ (Y3 (beta * X1) Y1 Z1 (beta * x2) y2 - Y3 X1 Y1 Z1 x2 y2) :=
    ⟨ky, hYval⟩
  -- Jacobian equivalence divisibilities
  have hZsqEq : beta * (beta * Z3 X1 x2 Z1) ^ 2 - Z3 X1 x2 Z1 ^ 2
      = (beta ^ 3 - 1) * Z3 X1 x2 Z1 ^ 2 := by ring
  have hZcubeEq : (beta * Z3 X1 x2 Z1) ^ 3 - Z3 X1 x2 Z1 ^ 3
      = (beta ^ 3 - 1) * Z3 X1 x2 Z1 ^ 3 := by ring
  have hZsqDiv : p ∣ (beta * (beta * Z3 X1 x2 Z1) ^ 2 - Z3 X1 x2 Z1 ^ 2) := by
    refine ⟨kd * Z3 X1 x2 Z1 ^ 2, ?_⟩
    rw [hZsqEq, hkd]
    ring
  have hZcubeDiv : p ∣ ((beta * Z3 X1 x2 Z1) ^ 3 - Z3 X1 x2 Z1 ^ 3) := by
    refine ⟨kd * Z3 X1 x2 Z1 ^ 3, ?_⟩
    rw [hZcubeEq, hkd]
    ring
  exact ⟨hH, hZ, hXdiv, hYdiv, hZsqDiv, hZcubeDiv⟩

end R1028
end ECDLP
