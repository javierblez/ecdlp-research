import Mathlib.Tactic

/-!
# T-8988 (`ECDLP.R386.H3`): Dual 2-isogeny composition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R386`.

For `E : y^2 = x^3 + a*x + b` over any commutative ring `R`, with a root
`r` of the cubic (`r^3 + a*r + b = 0`), define `t = 3*r^2 + a`,
`a' = a - 5*t`, `b' = b - 7*r*t`, `X_n = x*(x - r) + t`, and the dual
parameter `t' = 3*(-2*r)^2 + a' = -(3*r^2 + 4*a)` at the dual root
`r' = -2*r`.  Applying Velu's 2-isogeny to `E'` proves:
- `a'' = a' - 5*t' = 16*a`;
- `b'' = b' - 7*(-2*r)*t' = 64*b`;
- `d * (X_n + 2*r*d) = x^3 + a*x + b` where `d = x - r`;
- `X_n*(X_n + 2*r*d) + t'*d^2 = (x^2 - a)^2 - 8*b*x`.

Thus the composite map agrees with doubling up to the `(4*x, 8*y)`
isomorphism of the codomain.
-/

namespace ECDLP.R386

/-- Velu parameter `t = 3*r^2 + a`. -/
def tval {R : Type*} [CommRing R] (a r : R) : R :=
  3 * r ^ 2 + a

/-- First-isogenous curve coefficient `a' = a - 5*t`. -/
def aPrime {R : Type*} [CommRing R] (a r : R) : R :=
  a - 5 * tval a r

/-- First-isogenous curve coefficient `b' = b - 7*r*t`. -/
def bPrime {R : Type*} [CommRing R] (a b r : R) : R :=
  b - 7 * r * tval a r

/-- Numerator `X_n = x*(x - r) + t`. -/
def veluXn {R : Type*} [CommRing R] (a r x : R) : R :=
  x * (x - r) + tval a r

/-- The dual 2-torsion parameter `t'` at `r' = -2*r` for the isogenous curve. -/
def tDual {R : Type*} [CommRing R] (a r : R) : R :=
  3 * (-2 * r) ^ 2 + aPrime a r

/-- Second-isogeny coefficient `a'' = a' - 5*t'`. -/
def aDouble {R : Type*} [CommRing R] (a r : R) : R :=
  aPrime a r - 5 * tDual a r

/-- Second-isogeny coefficient `b'' = b' - 7*(-2*r)*t'`. -/
def bDouble {R : Type*} [CommRing R] (a b r : R) : R :=
  bPrime a b r - 7 * (-2 * r) * tDual a r

/-- Applying the Velu 2-isogeny to `E'` at `(-2*r, 0)` gives `a'' = 16*a`. -/
theorem aDouble_eq {R : Type*} [CommRing R] (a r : R) :
    aDouble a r = 16 * a := by
  simp only [aDouble, aPrime, tDual, tval]
  ring

/-- Applying the Velu 2-isogeny to `E'` at `(-2*r, 0)` gives `b'' = 64*b`
under the cubic root relation `r^3 + a*r + b = 0`. -/
theorem bDouble_eq {R : Type*} [CommRing R] (a b r : R)
    (hr : r ^ 3 + a * r + b = 0) :
    bDouble a b r = 64 * b := by
  simp only [bDouble, bPrime, tDual, aPrime, tval]
  grind

/-- Denominator factorization for the composite 2-isogeny. -/
theorem denominator_identity {R : Type*} [CommRing R] (a b r x : R)
    (hr : r ^ 3 + a * r + b = 0) :
    (x - r) * (veluXn a r x + 2 * r * (x - r)) =
      x ^ 3 + a * x + b := by
  unfold veluXn tval
  grind

/-- Numerator identity `X_n*(X_n + 2*r*d) + t'*d^2 = (x^2-a)^2 - 8*b*x`
for the composite 2-isogeny. -/
theorem numerator_identity {R : Type*} [CommRing R] (a b r x : R)
    (hr : r ^ 3 + a * r + b = 0) :
    let d := x - r
    veluXn a r x * (veluXn a r x + 2 * r * d) + tDual a r * d ^ 2 =
      (x ^ 2 - a) ^ 2 - 8 * b * x := by
  intro d
  unfold veluXn tDual aPrime tval
  grind

/-- **T-8988 target theorem `ECDLP.R386.H3`**: packaged dual 2-isogeny
composition identities over any commutative ring. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ a r : R, aDouble a r = 16 * a) ∧
    (∀ a b r : R, r ^ 3 + a * r + b = 0 →
      bDouble a b r = 64 * b) ∧
    (∀ a b r x : R, r ^ 3 + a * r + b = 0 →
      (x - r) * (veluXn a r x + 2 * r * (x - r)) =
        x ^ 3 + a * x + b) ∧
    (∀ a b r x : R, r ^ 3 + a * r + b = 0 →
      let d := x - r
      veluXn a r x * (veluXn a r x + 2 * r * d) + tDual a r * d ^ 2 =
        (x ^ 2 - a) ^ 2 - 8 * b * x) :=
  ⟨aDouble_eq, bDouble_eq, denominator_identity, numerator_identity⟩

end ECDLP.R386
