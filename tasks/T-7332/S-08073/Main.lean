/-
T-7332 (J0-Fermat-Hessian.2, reduction wave R880 over T-0104).

Formalization of the inverse Weierstrass-to-Fermat morphism

    inv_c(X,Y,Z) = (36 c^3 Z + Y, 36 c^3 Z - Y, -6 c X)

from the j = 0 Weierstrass cubic

    E_c : Y^2 Z = X^3 - 432 c^6 Z^3

to the projective Fermat cubic

    F : U^3 + V^3 + W^3 = 0,

together with the forward Fermat-to-Weierstrass map

    fwd_c(U,V,W) = (-12 c^2 W, 36 c^3 (U - V), U + V),

the proof that both maps preserve their respective cubic equations over any
commutative ring, and the exact projective round-trip identities

    fwd_c(inv_c(X,Y,Z)) = [72 c^3] (X,Y,Z),
    inv_c(fwd_c(U,V,W)) = [72 c^3] (U,V,W).

The affine formula in the task description, (U,V,W) = (36 c^3 + y, 36 c^3 - y, -6 c x),
is the specialization Z = 1, also proved explicitly below.
-/

import Mathlib

namespace ECDLP
namespace R350J0

variable {R : Type*} [CommRing R]

/-- Forward projective morphism from the Fermat cubic to the Weierstrass
cubic E_c : Y^2 Z = X^3 - 432 c^6 Z^3. -/
def fwd (c U V W : R) : R × R × R :=
  (-12 * c ^ 2 * W, 36 * c ^ 3 * (U - V), U + V)

/-- Inverse projective morphism from E_c to the Fermat cubic. -/
def inv (c X Y Z : R) : R × R × R :=
  (36 * c ^ 3 * Z + Y, 36 * c ^ 3 * Z - Y, -6 * c * X)

/-- Affine inverse map from y^2 = x^3 - 432 c^6 to (U,V,W) on the Fermat cubic,
exactly as stated in the task. -/
def invAffine (c x y : R) : R × R × R :=
  (36 * c ^ 3 + y, 36 * c ^ 3 - y, -6 * c * x)

/-- The inverse map sends any projective point of E_c to the Fermat cubic
U^3 + V^3 + W^3 = 0. -/
theorem inv_on_fermat (c X Y Z : R)
    (h : Y ^ 2 * Z = X ^ 3 - 432 * c ^ 6 * Z ^ 3) :
    (36 * c ^ 3 * Z + Y) ^ 3 + (36 * c ^ 3 * Z - Y) ^ 3 + (-6 * c * X) ^ 3 = 0 := by
  linear_combination (216 * c ^ 3) * h

/-- The inverse map in the affine chart Z = 1 / y^2 = x^3 - 432 c^6. -/
theorem invAffine_on_fermat (c x y : R)
    (h : y ^ 2 = x ^ 3 - 432 * c ^ 6) :
    (36 * c ^ 3 + y) ^ 3 + (36 * c ^ 3 - y) ^ 3 + (-6 * c * x) ^ 3 = 0 := by
  linear_combination (216 * c ^ 3) * h

/-- The forward map sends any projective point of the Fermat cubic to E_c. -/
theorem fwd_on_weierstrass (c U V W : R)
    (h : U ^ 3 + V ^ 3 + W ^ 3 = 0) :
    (36 * c ^ 3 * (U - V)) ^ 2 * (U + V) =
      (-12 * c ^ 2 * W) ^ 3 - 432 * c ^ 6 * (U + V) ^ 3 := by
  linear_combination (1728 * c ^ 6) * h

/-- Exact projective right inverse: fwd_c composed with inv_c is multiplication
by the scalar 72 c^3 on projective coordinates. -/
theorem fwd_inv (c X Y Z : R) :
    fwd c (36 * c ^ 3 * Z + Y) (36 * c ^ 3 * Z - Y) (-6 * c * X) =
      (72 * c ^ 3 * X, 72 * c ^ 3 * Y, 72 * c ^ 3 * Z) := by
  ext <;> simp [fwd] <;> ring

/-- Exact projective left inverse: inv_c composed with fwd_c is multiplication
by the scalar 72 c^3 on projective coordinates. -/
theorem inv_fwd (c U V W : R) :
    inv c (-12 * c ^ 2 * W) (36 * c ^ 3 * (U - V)) (U + V) =
      (72 * c ^ 3 * U, 72 * c ^ 3 * V, 72 * c ^ 3 * W) := by
  ext <;> simp [inv] <;> ring

/-- Affine round-trip: starting from a point (x,y) on y^2 = x^3 - 432 c^6,
the affine inverse followed by the forward map recovers (x,y,1) up to the
nonzero scalar 72 c^3. -/
theorem fwd_invAffine (c x y : R) :
    fwd c (36 * c ^ 3 + y) (36 * c ^ 3 - y) (-6 * c * x) =
      (72 * c ^ 3 * x, 72 * c ^ 3 * y, 72 * c ^ 3) := by
  ext <;> simp [fwd] <;> ring

/-- Main bundled statement `ECDLP.R350J0.H2`: both maps preserve the cubic
equations over any commutative ring and are exact projective two-sided inverses
up to the scalar 72 c^3. -/
theorem H2 (c : R) :
    (∀ X Y Z : R, Y ^ 2 * Z = X ^ 3 - 432 * c ^ 6 * Z ^ 3 →
      (36 * c ^ 3 * Z + Y) ^ 3 + (36 * c ^ 3 * Z - Y) ^ 3 + (-6 * c * X) ^ 3 = 0) ∧
    (∀ U V W : R, U ^ 3 + V ^ 3 + W ^ 3 = 0 →
      (36 * c ^ 3 * (U - V)) ^ 2 * (U + V) =
        (-12 * c ^ 2 * W) ^ 3 - 432 * c ^ 6 * (U + V) ^ 3) ∧
    (∀ X Y Z : R, fwd c (36 * c ^ 3 * Z + Y) (36 * c ^ 3 * Z - Y) (-6 * c * X) =
        (72 * c ^ 3 * X, 72 * c ^ 3 * Y, 72 * c ^ 3 * Z)) ∧
    (∀ U V W : R, inv c (-12 * c ^ 2 * W) (36 * c ^ 3 * (U - V)) (U + V) =
        (72 * c ^ 3 * U, 72 * c ^ 3 * V, 72 * c ^ 3 * W)) :=
  ⟨inv_on_fermat c, fwd_on_weierstrass c, fwd_inv c, inv_fwd c⟩

end R350J0
end ECDLP
