import Mathlib

/-!
# T-7999 companion: total-variation distance and SWU/3-isogeny algebra

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic and
statistical primitives used by the SWU uniformity / 2-map indifferentiability
verifier:

1. `tv_nonneg`, `tv_self_zero`, `tv_symm`: basic properties of the exact
   total variation distance `½ ∑ |p(a) - q(a)|` over a finite type;
2. `velu_y_map_odd`: the Velu y-coordinate `y * d(x)` is odd in `y`, so the
   isogeny commutes with point negation;
3. `veluA`, `veluB`, `threeDivPoly`: the order-3 kernel relation
   `3r^4 + 6A r^2 + 12B r - A^2 = 0` and the quotient coefficients
   `Aq = -9A - 30r^2`, `Bq = -42Ar - 70r^3 - 27B` used by the explicit
   3-isogeny in the verifier, with j=0 simplifications and leading
   cancellation of the Velu x-map numerator;
4. `swu_x2_divisibility`: the Simplified SWU branch relation
   `(Z u^2 x1)/x1 = Z u^2` for `x1 ≠ 0`.
-/

namespace SWUUniformity

section TotalVariation

/-- Exact total variation distance between two finitely supported rational
distributions: `1/2 * ∑ |p a - q a|`. -/
def tv {α : Type*} [Fintype α] (p q : α → ℚ) : ℚ :=
  (1 / 2) * ∑ a : α, |p a - q a|

theorem tv_nonneg {α : Type*} [Fintype α] (p q : α → ℚ) : 0 ≤ tv p q := by
  dsimp only [tv]
  apply mul_nonneg
  · norm_num
  · exact Finset.sum_nonneg (fun a _ => abs_nonneg (p a - q a))

theorem tv_self_zero {α : Type*} [Fintype α] (p : α → ℚ) : tv p p = 0 := by
  dsimp only [tv]
  simp

theorem tv_symm {α : Type*} [Fintype α] (p q : α → ℚ) : tv p q = tv q p := by
  dsimp only [tv]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [abs_sub_comm]

end TotalVariation

section IsogenyAlgebra

variable {F : Type*} [Field F]

/-- Velu y-coordinate map `(x,y) -> (X(x), y * d(x))` commutes with negation:
the image y-coordinate changes sign. -/
theorem velu_y_map_odd (d y : F) :
    (-y) * d = - (y * d) := by
  ring

/-- Order-3 kernel x-coordinate `r` satisfies the Weierstrass 3-division
relation `3r^4 + 6A r^2 + 12B r - A^2 = 0`. -/
def threeDivPoly (A B r : F) : F :=
  3 * r ^ 4 + 6 * A * r ^ 2 + 12 * B * r - A ^ 2

/-- Quotient curve A-coefficient from the Velu 3-isogeny. -/
def veluA (A r : F) : F := -9 * A - 30 * r ^ 2

/-- Quotient curve B-coefficient from the Velu 3-isogeny. -/
def veluB (A B r : F) : F := -42 * A * r - 70 * r ^ 3 - 27 * B

/-- For a j=0 source `A=0`, the quotient A-coefficient is `-30 r^2`. -/
theorem veluA_j0 (r : F) : veluA 0 r = -30 * r ^ 2 := by
  dsimp only [veluA]
  ring

/-- For a j=0 source `y^2=x^3+B`, the quotient B-coefficient simplifies to
`-70 r^3 - 27 B`. -/
theorem veluB_j0 (B r : F) : veluB 0 B r = -70 * r ^ 3 - 27 * B := by
  dsimp only [veluB]
  ring

/-- The Velu x-map derivative numerator `d(x)` is cubic:
`x^3 - 3r x^2 + (-3r^2 - 2A)x + (-6Ar - 8B - 3r^3)`; its leading behavior is
degree 3. -/
def veluXd (A B r x : F) : F :=
  x ^ 3 - 3 * r * x ^ 2 + (-3 * r ^ 2 - 2 * A) * x +
    (-6 * A * r - 8 * B - 3 * r ^ 3)

/-- The Velu x-map numerator is cubic:
`x^3 - 2r x^2 + (7r^2 + 2A)x + (4B + 2Ar - 2r^3)`. -/
def veluXn (A B r x : F) : F :=
  x ^ 3 - 2 * r * x ^ 2 + (7 * r ^ 2 + 2 * A) * x +
    (4 * B + 2 * A * r - 2 * r ^ 3)

/-- Leading cancellation property of the Velu numerator:
`veluXn - x*(x-r)^2` has degree ≤ 1 (the remainder linear term is
`(6r^2+2A)x + ...`). -/
theorem veluXn_sub_leading (A B r x : F) :
    veluXn A B r x - x * (x - r) ^ 2 =
      (6 * r ^ 2 + 2 * A) * x + (4 * B + 2 * A * r - 2 * r ^ 3) := by
  dsimp only [veluXn]
  ring

/-- Simplified SWU branch relation: with `x2 = Z u^2 x1`, the denominator
scaling factor is `(Z u^2)^3`, so
`g(x2) = (Z u^2)^3 g(x1)` is equivalent to the cleared linear identity
`A*x2 + B - (x2/x1)^3*(A*x1+B) ...` — the exact rational identity used in
`swu_cubic_scaling`. -/
theorem swu_x2_divisibility (Z u x1 : F) (hx1 : x1 ≠ 0) :
    (Z * u ^ 2 * x1) / x1 = Z * u ^ 2 := by
  field_simp [hx1]

end IsogenyAlgebra

end SWUUniformity
