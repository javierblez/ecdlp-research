import Mathlib.Tactic

/-!
# T-8482 companion: norm-13 kernel quadratic, discriminant, and Vélu codomain

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R407J0`
proving `ECDLP.R407J0.H2` over any commutative ring (and its integer
specialization): whenever `beta^2 + beta + 1 = 0`, `eta = 4 + beta`, and
`u1, u2` satisfy the Vieta relations
`u1 + u2 = (-8 - 12*beta)*b` and
`eta*u1*u2 = 16*(1+beta)*b^2`, one obtains:
- `eta*(8 + 12*beta) = 20 + 44*beta`;
- exact kernel discriminant
  `(20+44*beta)^2 b^2 - 4*eta*16*(1+beta)*b^2 = (12*(2*beta+1)*b)^2*eta`;
- the `phi`-orbit sum cancellation `(1+beta+beta^2)*(x1^2+x2^2)=0` and the
  corresponding Vélu `A' = 0` (`j(E') = 0`);
- the Vélu constant term identity
  `-167*b - 210*(u1+u2) = eta^6*b`.
-/

namespace ECDLP.R407J0

/-- Norm-13 kernel quadratic in `u = x^3`:
`K13(u) = eta*u^2 + (20+44*beta)*b*u + 16*(1+beta)*b^2`. -/
def K13 {R : Type*} [CommRing R] (b beta u : R) : R :=
  (4 + beta) * u ^ 2 + (20 + 44 * beta) * b * u +
    16 * (1 + beta) * b ^ 2

/-- Sum of `x^2` over the six x-coordinates in the two `phi`-orbits
`{x1, beta*x1, beta^2*x1}` and `{x2, beta*x2, beta^2*x2}`. -/
def orbitXSqSum {R : Type*} [CommRing R] (beta x1 x2 : R) : R :=
  x1 ^ 2 + (beta * x1) ^ 2 + (beta ^ 2 * x1) ^ 2 +
    x2 ^ 2 + (beta * x2) ^ 2 + (beta ^ 2 * x2) ^ 2

/-- Vélu trace sum `t = sum_{Q != O}(3*x_Q^2 + A)` for an odd-order kernel
with `A = 0` and two 3-element `phi`-orbits (each x-coordinate occurs for
`±Q`): `t = 6 * orbitXSqSum`. -/
def veluT_A0 {R : Type*} [CommRing R] (beta x1 x2 : R) : R :=
  6 * orbitXSqSum beta x1 x2

/-- Vélu codomain `A' = A - 5*t` for `A = 0`. -/
def veluA0 {R : Type*} [CommRing R] (beta x1 x2 : R) : R :=
  0 - 5 * veluT_A0 beta x1 x2

section CommRing

variable {R : Type*} [CommRing R]

/-- `phi`-orbit cancellation of the squared x-coordinates. -/
theorem orbit_sum_cancel (beta x1 x2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (1 + beta + beta ^ 2) * (x1 ^ 2 + x2 ^ 2) = 0 := by
  linear_combination (x1 ^ 2 + x2 ^ 2) * hbeta

/-- The Vélu `A'` coefficient vanishes for `A = 0`, hence `j(E') = 0`. -/
theorem veluA_zero (beta x1 x2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    veluA0 beta x1 x2 = 0 := by
  have hb3 : beta ^ 3 = 1 := by
    have h : beta ^ 3 = 1 + (beta - 1) * (beta ^ 2 + beta + 1) := by ring
    rw [h, hbeta]
    ring
  have hb4 : beta ^ 4 = beta := by
    calc
      beta ^ 4 = beta ^ 3 * beta := by ring
      _ = beta := by rw [hb3]; ring
  have horb1 : orbitXSqSum beta x1 x2 =
      (1 + beta ^ 2 + beta ^ 4) * (x1 ^ 2 + x2 ^ 2) := by
    dsimp only [orbitXSqSum]
    ring
  have horb : orbitXSqSum beta x1 x2 =
      (1 + beta + beta ^ 2) * (x1 ^ 2 + x2 ^ 2) := by
    rw [horb1, hb4]
    ring
  have hcancel := orbit_sum_cancel beta x1 x2 hbeta
  dsimp only [veluA0, veluT_A0]
  rw [horb, hcancel]
  ring

/-- **T-8482 target theorem `ECDLP.R407J0.H2` over a commutative ring**:
norm-13 kernel discriminant, orbit cancellation/`A'=0`, and Vélu constant
term identity. -/
theorem H2_ring (b beta u1 u2 x1 x2 u : R)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hsum : u1 + u2 = (-8 - 12 * beta) * b)
    (hprod : (4 + beta) * u1 * u2 = 16 * (1 + beta) * b ^ 2) :
    let eta : R := 4 + beta
    eta * (8 + 12 * beta) = 20 + 44 * beta ∧
    (20 + 44 * beta) ^ 2 * b ^ 2 -
        4 * eta * (16 * (1 + beta) * b ^ 2) =
      (12 * (2 * beta + 1) * b) ^ 2 * eta ∧
    (1 + beta + beta ^ 2) * (x1 ^ 2 + x2 ^ 2) = 0 ∧
    veluA0 beta x1 x2 = 0 ∧
    -167 * b - 210 * (u1 + u2) = eta ^ 6 * b ∧
    K13 b beta u = (4 + beta) * (u - u1) * (u - u2) := by
  intro eta
  have heta2 : (4 + beta) ^ 2 = 15 + 7 * beta := by
    linear_combination hbeta
  have heta3 : (4 + beta) ^ 3 = 53 + 36 * beta := by
    calc
      (4 + beta) ^ 3 = (4 + beta) ^ 2 * (4 + beta) := by ring
      _ = (15 + 7 * beta) * (4 + beta) := by rw [heta2]
      _ = 53 + 36 * beta := by linear_combination 7 * hbeta
  have heta6 : (4 + beta) ^ 6 = 1513 + 2520 * beta := by
    calc
      (4 + beta) ^ 6 = ((4 + beta) ^ 3) ^ 2 := by ring
      _ = (53 + 36 * beta) ^ 2 := by rw [heta3]
      _ = 1513 + 2520 * beta := by linear_combination 1296 * hbeta
  have hcoef : (4 + beta) * (8 + 12 * beta) = 20 + 44 * beta := by
    linear_combination 12 * hbeta
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [eta]
    exact hcoef
  · dsimp only [eta]
    linear_combination (-144 * b ^ 2 * (4 * beta + 3)) * hbeta
  · exact orbit_sum_cancel beta x1 x2 hbeta
  · exact veluA_zero beta x1 x2 hbeta
  · dsimp only [eta]
    rw [heta6]
    linear_combination (-210 : R) * hsum
  · dsimp only [K13]
    linear_combination (4 + beta) * u * hsum - hprod - b * u * hcoef

/-- Factorization of the kernel quadratic `K13` from its Vieta relations. -/
theorem K13_eq_factor (b beta u1 u2 u : R)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hsum : u1 + u2 = (-8 - 12 * beta) * b)
    (hprod : (4 + beta) * u1 * u2 = 16 * (1 + beta) * b ^ 2) :
    K13 b beta u = (4 + beta) * (u - u1) * (u - u2) := by
  have hcoef : (4 + beta) * (8 + 12 * beta) = 20 + 44 * beta := by
    linear_combination 12 * hbeta
  dsimp only [K13]
  linear_combination (4 + beta) * u * hsum - hprod - b * u * hcoef

end CommRing

/-- **T-8482 target theorem `ECDLP.R407J0.H2` specialized to `ℤ`**. -/
theorem H2 (b beta u1 u2 x1 x2 u : ℤ)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hsum : u1 + u2 = (-8 - 12 * beta) * b)
    (hprod : (4 + beta) * u1 * u2 = 16 * (1 + beta) * b ^ 2) :
    let eta : ℤ := 4 + beta
    eta * (8 + 12 * beta) = 20 + 44 * beta ∧
    (20 + 44 * beta) ^ 2 * b ^ 2 -
        4 * eta * (16 * (1 + beta) * b ^ 2) =
      (12 * (2 * beta + 1) * b) ^ 2 * eta ∧
    (1 + beta + beta ^ 2) * (x1 ^ 2 + x2 ^ 2) = 0 ∧
    veluA0 beta x1 x2 = 0 ∧
    -167 * b - 210 * (u1 + u2) = eta ^ 6 * b ∧
    K13 b beta u = (4 + beta) * (u - u1) * (u - u2) :=
  H2_ring b beta u1 u2 x1 x2 u hbeta hsum hprod

end ECDLP.R407J0
