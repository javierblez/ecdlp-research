import Mathlib.Tactic

/-!
# Proposal companion: rational parametrization of the unit circle

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) over a field `F` with
`2 ≠ 0` for the stereographic parametrization
`t |-> ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))` of `x^2 + y^2 = 1`.
-/

namespace ECDLP.UnitCircleParam

/-- Polynomial circle identity before dividing by `1 + t^2`. -/
theorem circle_polynomial_identity {R : Type*} [CommRing R] (t : R) :
    (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by
  ring

/-- `x`-coordinate of the stereographic parametrization. -/
def circleX {F : Type*} [Field F] (t : F) : F :=
  (1 - t ^ 2) / (1 + t ^ 2)

/-- `y`-coordinate of the stereographic parametrization. -/
def circleY {F : Type*} [Field F] (t : F) : F :=
  (2 * t) / (1 + t ^ 2)

/-- The parametrized point lies on the unit circle when `1 + t^2 != 0`. -/
theorem on_unit_circle {F : Type*} [Field F] (t : F)
    (ht : 1 + t ^ 2 ≠ 0) :
    circleX t ^ 2 + circleY t ^ 2 = 1 := by
  dsimp only [circleX, circleY]
  field_simp [ht]
  linear_combination circle_polynomial_identity t

/-- Inverse stereographic parameter `t = y/(1 + x)` recovers `(x,y)` from
any unit-circle point with `1 + x != 0` and `2 != 0`. -/
theorem inverse_recovers {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (x y : F) (hx : x ^ 2 + y ^ 2 = 1) (h1x : 1 + x ≠ 0) :
    let t : F := y / (1 + x)
    circleX t = x ∧ circleY t = y := by
  intro t
  have ht : 1 + t ^ 2 ≠ 0 := by
    have hnum : 1 + t ^ 2 = (2 * (1 + x)) / (1 + x) ^ 2 := by
      dsimp only [t]
      field_simp [h1x]
      linear_combination hx
    rw [hnum]
    have hden : (1 + x) ^ 2 ≠ 0 := pow_ne_zero 2 h1x
    exact div_ne_zero (mul_ne_zero h2 h1x) hden
  have htx : 1 - t ^ 2 = x * (1 + t ^ 2) := by
    dsimp only [t]
    field_simp [h1x]
    linear_combination -(1 + x) * hx
  have hty : 2 * t = y * (1 + t ^ 2) := by
    dsimp only [t]
    field_simp [h1x]
    linear_combination -y * hx
  constructor
  · dsimp only [circleX]
    exact (div_eq_iff ht).mpr htx
  · dsimp only [circleY]
    exact (div_eq_iff ht).mpr hty

end ECDLP.UnitCircleParam
