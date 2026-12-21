import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R150_j0.3: Sextic-Twist Curve Isomorphism E'(F_{p^2}) -> E(F_{p^{12}})
Over any commutative ring `R`, if `w^6 = xi` and `xi * y'^2 = xi * x'^3 + b`,
then `(w^3 * y')^2 = (w^2 * x')^3 + b`.
-/

theorem sextic_twist_curve_iso {R : Type*} [CommRing R] (b w xi x' y' : R)
    (hw : w ^ 6 = xi) (htw : xi * y' ^ 2 = xi * x' ^ 3 + b) :
    (w ^ 3 * y') ^ 2 = (w ^ 2 * x') ^ 3 + b := by
  calc (w ^ 3 * y') ^ 2 = w ^ 6 * y' ^ 2 := by ring
    _ = xi * y' ^ 2 := by rw [hw]
    _ = xi * x' ^ 3 + b := htw
    _ = w ^ 6 * x' ^ 3 + b := by rw [← hw]
    _ = (w ^ 2 * x') ^ 3 + b := by ring
