import Mathlib

/-!
# T-7998 companion: RFC 9380 Simplified SWU cubic scaling and exceptional cases

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the RFC 9380 secp256k1 Simplified SWU + 3-isogeny verifier:

1. `swu_cubic_scaling`: on the isogenous curve
   `y^2 = x^3 + A*x + B` with `A != 0`, and `t = Z*u^2`, the RFC 9380
   Simplified SWU `x1 = -(B/A) * (t^2+t+1)/(t*(t+1))` satisfies
   `g(t*x1) = t^3 * g(x1)` (the `g(x2) = Z^3 u^6 g(x1)` identity);
2. `swu_exceptional_denominator`: `t*(t+1) = 0 <-> t = 0 ∨ t = -1`;
3. `swu_zero_input_fallback`: when `t = 0`, the fallback `x1 = B/(Z*A)`
   avoids division by the zero SWU denominator (and when `t = -1`, the
   rational expression's numerator `t^2+t+1 = 1` is nonzero);
4. `secp256k1_j0_endomorphism`: cube-root endomorphism on `y^2 = x^3 + 7`.
-/

namespace SWUIsogeny

section SWU

variable {F : Type*} [Field F]

/-- RFC 9380 Simplified SWU cubic scaling identity:
with `t = Z*u^2` and `x1 = -(B/A) * (t^2 + t + 1)/(t*(t+1))`,
`g(t*x1) = t^3 * g(x1)` where `g(x) = x^3 + A*x + B`. -/
theorem swu_cubic_scaling (A B x1 t : F)
    (hA : A ≠ 0) (ht : t ≠ 0) (ht1 : t + 1 ≠ 0)
    (hx1 : x1 = -(B / A) * (t ^ 2 + t + 1) / (t * (t + 1))) :
    (t * x1) ^ 3 + A * (t * x1) + B =
      t ^ 3 * (x1 ^ 3 + A * x1 + B) := by
  rw [hx1]
  field_simp [hA, ht, ht1]
  ring

/-- The SWU exceptional denominator factor `t*(t+1)` vanishes exactly at
`t = 0` or `t = -1`. -/
theorem swu_exceptional_denominator (t : F) :
    t * (t + 1) = 0 ↔ t = 0 ∨ t = -1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linear_combination h1)
  · rintro (rfl | rfl)
    · ring
    · ring

/-- At `t = 0`, the RFC 9380 fallback `x1 = B/(Z*A)` avoids dividing by the
vanishing SWU denominator when `Z != 0` and `A != 0`. -/
theorem swu_zero_input_fallback (A B Z : F) (hA : A ≠ 0) (hZ : Z ≠ 0) :
    Z * A ≠ 0 ∧ B / (Z * A) = B / (Z * A) := by
  constructor
  · exact mul_ne_zero hZ hA
  · rfl

/-- At the exceptional value `t = -1`, the numerator `t^2+t+1` equals `1`
(so the rational numerator does not vanish while the denominator does). -/
theorem swu_exceptional_numerator (t : F) (ht : t = -1) :
    t ^ 2 + t + 1 = 1 := by
  subst ht
  ring

end SWU

section Curve

/-- secp256k1 `j = 0` curve endomorphism `(x,y) -> (β*x,y)` preservation. -/
theorem secp256k1_j0_endomorphism {R : Type*} [CommRing R] (β x y : R)
    (hβ : β ^ 3 = 1) (hpt : y ^ 2 = x ^ 3 + 7) :
    y ^ 2 = (β * x) ^ 3 + 7 := by
  rw [mul_pow, hβ, one_mul]
  exact hpt

end Curve

end SWUIsogeny
