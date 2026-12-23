import Mathlib.Tactic

namespace ECDLP.R355J0

section SimplifiedSWU

variable {F : Type*} [Field F]

/-- Simplified SWU first candidate `x₁ = -(B/A)(1 + 1/(t²+t))`. -/
def swuX1 (A B t : F) : F :=
  -(B / A) * (1 + 1 / (t ^ 2 + t))

/-- Simplified SWU second candidate `x₂ = t x₁`. -/
def swuX2 (A B t : F) : F :=
  t * swuX1 A B t

/-- Cubic map `g(x) = x³ + A x + B` of the isogenous Weierstrass curve `E'`. -/
def swuG (A B x : F) : F :=
  x ^ 3 + A * x + B

/-- `ECDLP.R355J0.H1`: the Simplified SWU scaling identity
`g(t x₁) = t³ g(x₁)` for `x₁ = -(B/A)(1 + 1/(t²+t))`, assuming `A ≠ 0`
and `t² + t ≠ 0`. -/
theorem H1 (A B t : F) (hA : A ≠ 0) (hden : t ^ 2 + t ≠ 0) :
    swuG A B (swuX2 A B t) = t ^ 3 * swuG A B (swuX1 A B t) := by
  have hfac : t * (t + 1) ≠ 0 := by
    simpa [mul_add, pow_two] using hden
  have ht0 : t ≠ 0 := left_ne_zero_of_mul hfac
  have ht1 : t + 1 ≠ 0 := right_ne_zero_of_mul hfac
  have hx : swuX1 A B t = -(B * (t ^ 2 + t + 1)) / (A * (t ^ 2 + t)) := by
    unfold swuX1
    field_simp [hA, ht0, ht1]
  unfold swuG swuX2
  rw [hx]
  field_simp [hA, ht0, ht1]
  ring

/-- The same identity stated directly for `x₁, x₂` with `x₂ = t x₁`. -/
theorem H1_direct (A B t x1 x2 : F) (hA : A ≠ 0)
    (hden : t ^ 2 + t ≠ 0)
    (hx1 : x1 = -(B / A) * (1 + 1 / (t ^ 2 + t)))
    (hx2 : x2 = t * x1) :
    x2 ^ 3 + A * x2 + B = t ^ 3 * (x1 ^ 3 + A * x1 + B) := by
  subst hx1
  subst hx2
  simpa [swuG, swuX2, swuX1] using H1 (F := F) A B t hA hden

end SimplifiedSWU

end ECDLP.R355J0
