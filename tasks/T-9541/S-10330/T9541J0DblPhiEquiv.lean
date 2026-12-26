import Mathlib.Tactic

/-!
# R975-3: strict phi_jac-equivariance of a = 0 Jacobian doubling over any CommRing

We use the inversion-free `a = 0` Jacobian doubling formulas from R975:

* `jacDblX X Y = 9 * X^4 - 8 * X * Y^2`
* `jacDblY X Y = 3 * X^2 * (4 * X * Y^2 - jacDblX X Y) - 8 * Y^4`
* `jacDblZ Y Z = 2 * Y * Z`

Over any commutative ring `R`, if `beta^3 = 1`, then the order-3 projective
endomorphism `phi_jac : (X,Y,Z) -> (beta*X, Y, Z)` commutes with projective
doubling: the x-coordinate picks up the factor `beta`, the y-coordinate is
invariant, and the z-coordinate is `2*Y*Z`.

No `sorry`, no custom axioms.
-/

namespace ECDLP.R975J0

variable {R : Type*} [CommRing R]

/-- Inversion-free `a = 0` Jacobian doubling x-coordinate. -/
def jacDblX (X Y : R) : R :=
  9 * X ^ 4 - 8 * X * Y ^ 2

/-- Inversion-free `a = 0` Jacobian doubling y-coordinate. -/
def jacDblY (X Y : R) : R :=
  3 * X ^ 2 * (4 * X * Y ^ 2 - jacDblX X Y) - 8 * Y ^ 4

/-- Inversion-free `a = 0` Jacobian doubling z-coordinate. -/
def jacDblZ (Y Z : R) : R :=
  2 * Y * Z

/-- `jacDblX` is strictly equivariant under `phi_jac` when `beta^3 = 1`. -/
theorem jacDblX_phi (beta X Y : R) (hbeta : beta ^ 3 = 1) :
    jacDblX (beta * X) Y = beta * jacDblX X Y := by
  unfold jacDblX
  have hbeta4 : beta ^ 4 = beta := by
    rw [pow_succ, hbeta]
    ring
  have hx4 : (beta * X) ^ 4 = beta * X ^ 4 := by
    rw [mul_pow, hbeta4]
  rw [hx4]
  ring

/-- `jacDblY` is strictly invariant under `phi_jac` when `beta^3 = 1`. -/
theorem jacDblY_phi (beta X Y : R) (hbeta : beta ^ 3 = 1) :
    jacDblY (beta * X) Y = jacDblY X Y := by
  unfold jacDblY
  have hdx : jacDblX (beta * X) Y = beta * jacDblX X Y :=
    jacDblX_phi beta X Y hbeta
  have hinner :
      4 * (beta * X) * Y ^ 2 - jacDblX (beta * X) Y
        = beta * (4 * X * Y ^ 2 - jacDblX X Y) := by
    rw [hdx]
    ring
  have hbb : beta ^ 2 * beta = 1 := by
    rw [← hbeta]
    ring
  calc
    3 * (beta * X) ^ 2 *
        (4 * (beta * X) * Y ^ 2 - jacDblX (beta * X) Y) - 8 * Y ^ 4
        = 3 * (beta * X) ^ 2 *
            (beta * (4 * X * Y ^ 2 - jacDblX X Y)) - 8 * Y ^ 4 := by
          rw [hinner]
    _ = 3 * (beta ^ 2 * X ^ 2) *
            (beta * (4 * X * Y ^ 2 - jacDblX X Y)) - 8 * Y ^ 4 := by
          rw [mul_pow]
    _ = 3 * ((beta ^ 2 * beta) *
            (X ^ 2 * (4 * X * Y ^ 2 - jacDblX X Y))) - 8 * Y ^ 4 := by
          ring
    _ = 3 * (1 * (X ^ 2 * (4 * X * Y ^ 2 - jacDblX X Y))) - 8 * Y ^ 4 := by
          rw [hbb]
    _ = 3 * X ^ 2 * (4 * X * Y ^ 2 - jacDblX X Y) - 8 * Y ^ 4 := by
          ring

/-- `jacDblZ Y Z` is the definitional z-coordinate `2*Y*Z`. -/
theorem jacDblZ_two_mul (Y Z : R) :
    jacDblZ Y Z = 2 * Y * Z := by
  rfl

/-- H3: over any CommRing `R`, if `beta^3 = 1`, then the inversion-free
`a = 0` Jacobian doubling is strictly `phi_jac`-equivariant in the x-coordinate,
invariant in the y-coordinate, and has z-coordinate `2*Y*Z`. -/
theorem H3 {beta X Y Z : R} (hbeta : beta ^ 3 = 1) :
    jacDblX (beta * X) Y = beta * jacDblX X Y ∧
    jacDblY (beta * X) Y = jacDblY X Y ∧
    jacDblZ Y Z = 2 * Y * Z := by
  exact ⟨jacDblX_phi beta X Y hbeta,
         jacDblY_phi beta X Y hbeta,
         jacDblZ_two_mul Y Z⟩

end ECDLP.R975J0