import Mathlib.Tactic

namespace ECDLP.R975J0

variable {R : Type*} [CommRing R]

/-- The projective `j = 0` curve `Y^2 = X^3 + b*Z^6` over an arbitrary commutative ring. -/
def OnJacJ0 (b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + b * Z ^ 6

/-- H1: the order-3 projective endomorphism `(X,Y,Z) ↦ (β*X,Y,Z)` for `β^3 = 1`,
and the Jacobian weight-(2,3,1) scaling `(X,Y,Z) ↦ (t^2*X, t^3*Y, t*Z)` both
preserve `OnJacJ0`. -/
theorem H1 {b β X Y Z t : R} (h : OnJacJ0 b X Y Z) (hβ : β ^ 3 = 1) :
    OnJacJ0 b (β * X) Y Z ∧ OnJacJ0 b (t ^ 2 * X) (t ^ 3 * Y) (t * Z) := by
  constructor
  · unfold OnJacJ0 at *
    rw [mul_pow, hβ, one_mul]
    exact h
  · unfold OnJacJ0 at *
    calc
      (t ^ 3 * Y) ^ 2 = t ^ 6 * Y ^ 2 := by ring
      _ = t ^ 6 * (X ^ 3 + b * Z ^ 6) := by rw [h]
      _ = (t ^ 2 * X) ^ 3 + b * (t * Z) ^ 6 := by ring

end ECDLP.R975J0
