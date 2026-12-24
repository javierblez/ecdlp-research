import Mathlib

/-!
# T-7955 companion: Jacobian scale invariance, a = -3 factorization, and doubling

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for Jacobian coordinates
on `Y^2 = X^3 + a X Z^4 + b Z^6`:

1. `jac_scale_invariant`: the Jacobian curve equation is invariant under
   `(X, Y, Z) |-> (λ^2 X, λ^3 Y, λ Z)`;
2. `jac_a_neg3_factor`: for `a = -3`, the doubling numerator factorizes as
   `3 X^2 + (-3) Z^4 = 3 (X - Z^2)(X + Z^2)`;
3. `jac_double_on_curve`: standard Jacobian doubling preserves the Jacobian
   curve equation;
4. `jac_double_scale_equivariant` and `jac_double_affine_same`: doubling
   `(λ^2 X, λ^3 Y, λ Z)` gives `(λ^8 X3, λ^12 Y3, λ^4 Z3)`, which represents
   the exact same affine point `(X3/Z3^2, Y3/Z3^3)` when `λ ≠ 0`, `Z3 ≠ 0`.
-/

namespace JacobianWeierstrass

section Jacobian

variable {R : Type*} [CommRing R]

/-- Jacobian curve equation `Y^2 = X^3 + a X Z^4 + b Z^6`. -/
def onJac (a b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6

/-- Scaled Jacobian coordinates `(λ^2 X, λ^3 Y, λ Z)`. -/
def jacScale (lam X Y Z : R) : R × R × R :=
  (lam ^ 2 * X, lam ^ 3 * Y, lam * Z)

/-- Standard Jacobian doubling:
`S = 4 X Y^2`, `M = 3 X^2 + a Z^4`, `(M^2 - 2S, M(S - X3) - 8Y^4, 2YZ)`. -/
def jacDbl (a X Y Z : R) : R × R × R :=
  let S := 4 * X * Y ^ 2
  let M := 3 * X ^ 2 + a * Z ^ 4
  let X3 := M ^ 2 - 2 * S
  let Y3 := M * (S - X3) - 8 * Y ^ 4
  let Z3 := 2 * Y * Z
  (X3, Y3, Z3)

/-- **Scale invariance**: the Jacobian curve equation is invariant under
`(X, Y, Z) |-> (λ^2 X, λ^3 Y, λ Z)`. -/
theorem jac_scale_invariant (a b lam X Y Z : R)
    (h : onJac a b X Y Z) :
    onJac a b (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z) := by
  dsimp only [onJac] at h ⊢
  calc
    (lam ^ 3 * Y) ^ 2 = lam ^ 6 * Y ^ 2 := by ring
    _ = lam ^ 6 * (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) := by rw [h]
    _ = (lam ^ 2 * X) ^ 3 + a * (lam ^ 2 * X) * (lam * Z) ^ 4 +
          b * (lam * Z) ^ 6 := by ring

/-- **`a = -3` factorization**: the Jacobian doubling numerator is
`3 X^2 - 3 Z^4 = 3 (X - Z^2)(X + Z^2)`. -/
theorem jac_a_neg3_factor (X Z : R) :
    3 * X ^ 2 + (-3) * Z ^ 4 = 3 * (X - Z ^ 2) * (X + Z ^ 2) := by
  ring

/-- `a = -3` doubling numerator identity in terms of `X_m = X ^ 2 - Z ^ 4`. -/
theorem jac_a_neg3_doubling_M (X Z : R) :
    3 * X ^ 2 + (-3) * Z ^ 4 = 3 * (X ^ 2 - Z ^ 4) := by ring

/-- **Doubling preserves the Jacobian curve equation** for any `a, b`. -/
theorem jac_double_on_curve (a b X Y Z : R)
    (h : onJac a b X Y Z) :
    onJac a b (jacDbl a X Y Z).1 (jacDbl a X Y Z).2.1 (jacDbl a X Y Z).2.2 := by
  dsimp only [onJac] at h ⊢
  dsimp only [jacDbl]
  linear_combination 64 * Y ^ 6 * h

/-- **Scale equivariance of Jacobian doubling**: doubling
`(λ^2 X, λ^3 Y, λ Z)` yields `(λ^8 X3, λ^12 Y3, λ^4 Z3)` where
`(X3, Y3, Z3) = jacDbl a X Y Z`. -/
theorem jac_double_scale_equivariant (a lam X Y Z : R) :
    let D := jacDbl a X Y Z
    let Ds := jacDbl a (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z)
    Ds.1 = lam ^ 8 * D.1 ∧
    Ds.2.1 = lam ^ 12 * D.2.1 ∧
    Ds.2.2 = lam ^ 4 * D.2.2 := by
  dsimp only [jacDbl]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end Jacobian

section Affine

variable {F : Type*} [Field F]

/-- **Affine point invariance**: the scaled doubled coordinates represent the
same affine point `(X3/Z3^2, Y3/Z3^3)` when `λ ≠ 0` and `Z3 ≠ 0`. -/
theorem jac_double_affine_same (a lam X Y Z : F) (hlam : lam ≠ 0)
    (hZ3 : (jacDbl a X Y Z).2.2 ≠ 0) :
    let D := jacDbl a X Y Z
    let Ds := jacDbl a (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z)
    Ds.1 / Ds.2.2 ^ 2 = D.1 / D.2.2 ^ 2 ∧
    Ds.2.1 / Ds.2.2 ^ 3 = D.2.1 / D.2.2 ^ 3 := by
  obtain ⟨hx, hy, hz⟩ := jac_double_scale_equivariant a lam X Y Z
  dsimp only
  constructor
  · rw [hx, hz]
    field_simp [hlam, hZ3]
  · rw [hy, hz]
    field_simp [hlam, hZ3]

end Affine

end JacobianWeierstrass
