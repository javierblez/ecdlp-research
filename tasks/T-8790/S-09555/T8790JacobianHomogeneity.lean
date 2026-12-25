import Mathlib.Tactic

/-!
# T-8790 (`ECDLP.R381.H1`): Jacobian weighted homogeneity and negation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R381`.
-/

namespace ECDLP.R381

/-- Jacobian projective curve equation `Y^2 = X^3 + a X Z^4 + b Z^6`. -/
def jacEq {R : Type*} [CommRing R] (a b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6

/-- Weighted scaling `(X,Y,Z) -> (lambda^2 X, lambda^3 Y, lambda Z)`
preserves the Jacobian curve equation. -/
theorem jac_scale {R : Type*} [CommRing R] (a b X Y Z lam : R)
    (h : jacEq a b X Y Z) :
    jacEq a b (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z) := by
  unfold jacEq at *
  linear_combination (lam ^ 6) * h

/-- Negation `(X,Y,Z) -> (X,-Y,Z)` preserves the Jacobian curve equation. -/
theorem jac_neg {R : Type*} [CommRing R] (a b X Y Z : R)
    (h : jacEq a b X Y Z) :
    jacEq a b X (-Y) Z := by
  unfold jacEq at *
  linear_combination h

/-- **T-8790 target theorem `ECDLP.R381.H1`**. -/
theorem H1 {R : Type*} [CommRing R] (a b X Y Z lam : R)
    (h : jacEq a b X Y Z) :
    jacEq a b (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z) ∧
      jacEq a b X (-Y) Z :=
  ⟨jac_scale a b X Y Z lam h, jac_neg a b X Y Z h⟩

end ECDLP.R381
