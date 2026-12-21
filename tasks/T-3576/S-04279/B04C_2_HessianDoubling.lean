import Mathlib.Tactic.Ring

namespace B04C_2

def onHessian {R : Type*} [CommRing R] (d X Y Z : R) : Prop :=
  X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z

/-- Exact projective Hessian cubic doubling preserves `X^3 + Y^3 + Z^3 = 3*d*X*Y*Z`
    over every `CommRing R` without divisions. -/
theorem hessian_double_on_curve {R : Type*} [CommRing R] (d X Y Z : R)
    (h : onHessian d X Y Z) :
    onHessian d (Y * (Z ^ 3 - X ^ 3)) (X * (Y ^ 3 - Z ^ 3)) (Z * (X ^ 3 - Y ^ 3)) := by
  unfold onHessian at h ⊢
  calc
    (Y * (Z ^ 3 - X ^ 3)) ^ 3 + (X * (Y ^ 3 - Z ^ 3)) ^ 3 + (Z * (X ^ 3 - Y ^ 3)) ^ 3
        = (X ^ 3 + Y ^ 3 + Z ^ 3) * (Z ^ 3 - X ^ 3) * (Y ^ 3 - Z ^ 3) * (X ^ 3 - Y ^ 3) := by ring
    _ = (3 * d * X * Y * Z) * (Z ^ 3 - X ^ 3) * (Y ^ 3 - Z ^ 3) * (X ^ 3 - Y ^ 3) := by rw [h]
    _ = 3 * d * (Y * (Z ^ 3 - X ^ 3)) * (X * (Y ^ 3 - Z ^ 3)) * (Z * (X ^ 3 - Y ^ 3)) := by ring

/-- Hessian negation `(X, Y, Z) ↦ (Y, X, Z)` and order-3 cyclic shift `(X, Y, Z) ↦ (Y, Z, X)`
    both preserve the Hessian cubic equation identically. -/
theorem hessian_neg_and_cyclic_symm {R : Type*} [CommRing R] (d X Y Z : R)
    (h : onHessian d X Y Z) :
    onHessian d Y X Z ∧ onHessian d Y Z X := by
  unfold onHessian at h ⊢
  constructor
  · calc
      Y ^ 3 + X ^ 3 + Z ^ 3 = X ^ 3 + Y ^ 3 + Z ^ 3 := by ring
      _ = 3 * d * X * Y * Z := h
      _ = 3 * d * Y * X * Z := by ring
  · calc
      Y ^ 3 + Z ^ 3 + X ^ 3 = X ^ 3 + Y ^ 3 + Z ^ 3 := by ring
      _ = 3 * d * X * Y * Z := h
      _ = 3 * d * Y * Z * X := by ring

end B04C_2
