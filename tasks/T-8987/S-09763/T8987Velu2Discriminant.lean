import Mathlib.Tactic

/-!
# T-8987 (`ECDLP.R386.H2`): Velu 2-isogeny discriminant and dual 2-torsion

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R386`.

For `E : y^2 = x^3 + a*x + b` over any commutative ring `R` with a root
`r` of the cubic (`r^3 + a*r + b = 0`), with `t = 3*r^2 + a`,
`a' = a - 5*t`, and `b' = b - 7*r*t`, proves:
- `4*a^3 + 27*b^2 = t^2 * (3*r^2 + 4*a)`;
- `4*(a')^3 + 27*(b')^2 = -16*t*(3*r^2 + 4*a)^2`;
- `(-2*r)^3 + a'*(-2*r) + b' = 0`, i.e. `(-2*r, 0)` is the dual
  rational 2-torsion point on `E'`.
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

/-- Source discriminant factorization `4*a^3 + 27*b^2 = t^2*(3*r^2+4a)`. -/
theorem disc_source_factor {R : Type*} [CommRing R] (a b r : R)
    (hr : r ^ 3 + a * r + b = 0) :
    4 * a ^ 3 + 27 * b ^ 2 =
      (tval a r) ^ 2 * (3 * r ^ 2 + 4 * a) := by
  unfold tval
  grind

/-- Discriminant reciprocity `4*a'^3 + 27*b'^2 = -16*t*(3*r^2+4a)^2`. -/
theorem disc_codom_reciprocity {R : Type*} [CommRing R] (a b r : R)
    (hr : r ^ 3 + a * r + b = 0) :
    4 * (aPrime a r) ^ 3 + 27 * (bPrime a b r) ^ 2 =
      -16 * tval a r * (3 * r ^ 2 + 4 * a) ^ 2 := by
  unfold aPrime bPrime tval
  grind

/-- The dual rational 2-torsion point `(-2*r, 0)` lies on the isogenous
curve `E' : y^2 = x^3 + a'*x + b'`. -/
theorem dual_two_torsion {R : Type*} [CommRing R] (a b r : R)
    (hr : r ^ 3 + a * r + b = 0) :
    (-2 * r) ^ 3 + aPrime a r * (-2 * r) + bPrime a b r = 0 := by
  unfold aPrime bPrime tval
  grind

/-- **T-8987 target theorem `ECDLP.R386.H2`**: packaged discriminant
reciprocity and dual 2-torsion identities over any commutative ring. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ a b r : R, r ^ 3 + a * r + b = 0 →
      4 * a ^ 3 + 27 * b ^ 2 =
        (tval a r) ^ 2 * (3 * r ^ 2 + 4 * a)) ∧
    (∀ a b r : R, r ^ 3 + a * r + b = 0 →
      4 * (aPrime a r) ^ 3 + 27 * (bPrime a b r) ^ 2 =
        -16 * tval a r * (3 * r ^ 2 + 4 * a) ^ 2) ∧
    (∀ a b r : R, r ^ 3 + a * r + b = 0 →
      (-2 * r) ^ 3 + aPrime a r * (-2 * r) + bPrime a b r = 0) :=
  ⟨disc_source_factor, disc_codom_reciprocity, dual_two_torsion⟩

end ECDLP.R386
