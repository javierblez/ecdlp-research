import Mathlib.Tactic

/-!
# Proposal companion: symmetric bilinear forms, quadratic forms, and polarization identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) over a commutative ring
`R` for a symmetric 2-variable bilinear form and its quadratic form.
-/

namespace ECDLP.BilinearPolarization

/-- Symmetric bilinear form on `R^2` represented by coefficients `(p,q,r)`:
`B(u,v) = p*u0*v0 + q*(u0*v1+u1*v0) + r*u1*v1`. -/
def bilin {R : Type*} [CommRing R] (p q r : R)
    (u v : R × R) : R :=
  p * u.1 * v.1 + q * (u.1 * v.2 + u.2 * v.1) + r * u.2 * v.2

/-- Associated quadratic form `Q(u) = B(u,u)`. -/
def qform {R : Type*} [CommRing R] (p q r : R) (u : R × R) : R :=
  bilin p q r u u

/-- Parallelogram/polarization identity:
`Q(u+v) + Q(u-v) = 2 Q(u) + 2 Q(v)`. -/
theorem polarization_sum {R : Type*} [CommRing R]
    (p q r : R) (u v : R × R) :
    qform p q r (u.1 + v.1, u.2 + v.2) +
        qform p q r (u.1 - v.1, u.2 - v.2) =
      2 * qform p q r u + 2 * qform p q r v := by
  dsimp only [qform, bilin]
  ring

/-- Quadratic expansion identity:
`Q(u+v) = Q(u) + Q(v) + 2 B(u,v)`. -/
theorem qform_add {R : Type*} [CommRing R]
    (p q r : R) (u v : R × R) :
    qform p q r (u.1 + v.1, u.2 + v.2) =
      qform p q r u + qform p q r v + 2 * bilin p q r u v := by
  dsimp only [qform, bilin]
  ring

/-- Polarization recovers the bilinear form from the quadratic form over
rings where `2` is a unit, expressed as
`4 B(u,v) = Q(u+v) - Q(u-v)`. -/
theorem polarization_difference {R : Type*} [CommRing R]
    (p q r : R) (u v : R × R) :
    qform p q r (u.1 + v.1, u.2 + v.2) -
        qform p q r (u.1 - v.1, u.2 - v.2) =
      4 * bilin p q r u v := by
  dsimp only [qform, bilin]
  ring

end ECDLP.BilinearPolarization
