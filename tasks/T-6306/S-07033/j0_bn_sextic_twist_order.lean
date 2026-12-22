import Mathlib.Tactic

/-!
Barreto-Naehrig sextic twist over F_{p^2}.
The base-field order is r(u) = p(u) + 1 - t(u).
The twist order factors as r(u) * (2 p(u) - r(u)).
-/

/-- BN field-characteristic polynomial `p(u)`. -/
def bnP {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- BN subgroup-order polynomial `r(u)`. -/
def bnR {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- BN Frobenius-trace polynomial `t(u)`. -/
def bnT {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 1

/-- The sextic-twist order `(p - 1 + t)(p + 1 - t)` factors as `r * (2 p - r)`. -/
theorem j0_bn_sextic_twist_order {R : Type*} [CommRing R] (u : R) :
    bnR u * (2 * bnP u - bnR u) = (bnP u - 1 + bnT u) * (bnP u + 1 - bnT u) := by
  simp only [bnP, bnR, bnT]
  ring
