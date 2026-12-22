import Mathlib.Tactic

/-!
Barreto-Naehrig family with embedding degree 12.
The subgroup order polynomial is
  r(u) = 36 u^4 + 36 u^3 + 18 u^2 + 6 u + 1.
The cyclotomic identity is Phi_12(6 u^2) = r(u) * r(-u),
where Phi_12(x) = x^4 - x^2 + 1.
-/

/-- BN subgroup-order polynomial `r(u)`. -/
def bnR {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- The 12th cyclotomic polynomial evaluated at `6 u^2` factors as `r(u) r(-u)`. -/
theorem j0_bn_cyclotomic12 {R : Type*} [CommRing R] (u : R) :
    (6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1 = bnR u * bnR (-u) := by
  simp only [bnR]
  ring
