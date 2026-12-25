import Mathlib.Tactic

/-!
# T-9170 (`ECDLP.R394.H3`): Okeya-Sakurai y-recovery identities

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R394

/-- `N_+ = B(yP - y1)^2 - (A+xP+x1)(xP-x1)^2`. -/
def Nplus {R : Type*} [CommRing R] (A B xP yP x1 y1 : R) : R :=
  B * (yP - y1) ^ 2 - (A + xP + x1) * (xP - x1) ^ 2

/-- `N_- = B(yP + y1)^2 - (A+xP+x1)(xP-x1)^2`. -/
def Nminus {R : Type*} [CommRing R] (A B xP yP x1 y1 : R) : R :=
  B * (yP + y1) ^ 2 - (A + xP + x1) * (xP - x1) ^ 2

/-- **`ECDLP.R394.H3`**: Okeya-Sakurai y-recovery identities on two
points of `B y^2 = x^3 + A x^2 + x`:
`L - N_+ = 2 B yP y1` and `L - N_- = -2 B yP y1`, where
`L = (xP x1 + 1)(xP + x1 + 2A) - 2A`. -/
theorem H3 {R : Type*} [CommRing R] :
    ∀ A B xP yP x1 y1 : R,
      B * yP ^ 2 = xP ^ 3 + A * xP ^ 2 + xP →
      B * y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + x1 →
      (xP * x1 + 1) * (xP + x1 + 2 * A) - 2 * A -
          Nplus A B xP yP x1 y1 = 2 * B * yP * y1 ∧
      (xP * x1 + 1) * (xP + x1 + 2 * A) - 2 * A -
          Nminus A B xP yP x1 y1 = -2 * B * yP * y1 := by
  intro A B xP yP x1 y1 hP h1
  constructor
  · unfold Nplus
    linear_combination -hP - h1
  · unfold Nminus
    linear_combination -hP - h1

end ECDLP.R394
