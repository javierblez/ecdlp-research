import Mathlib.Tactic

/-!
# T-8986 (`ECDLP.R386.H1`): General Velu 2-isogeny curve preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R386`.

For `E : y^2 = x^3 + a*x + b` over any commutative ring `R`, with a root
`r` of the cubic (`r^3 + a*r + b = 0`), define `t = 3*r^2 + a`,
`a' = a - 5*t`, `b' = b - 7*r*t`, and the Velu 2-isogeny numerators

```
X_n = x*(x - r) + t,
Y_n = y*((x - r)^2 - t).
```

The file proves the cleared-denominator codomain curve identity

```
Y_n^2 = (x - r) * (X_n^3 + a'*X_n*(x - r)^2 + b'*(x - r)^3)
```

for every point `(x, y)` on `E`.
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

/-- Numerator `Y_n = y*((x - r)^2 - t)`. -/
def veluYn {R : Type*} [CommRing R] (a r x y : R) : R :=
  y * ((x - r) ^ 2 - tval a r)

/-- Cleared-denominator curve preservation for the general Velu 2-isogeny. -/
theorem curve_preservation {R : Type*} [CommRing R]
    (a b r x y : R)
    (hr : r ^ 3 + a * r + b = 0)
    (hE : y ^ 2 = x ^ 3 + a * x + b) :
    (veluYn a r x y) ^ 2 =
      (x - r) *
        ((veluXn a r x) ^ 3 +
          aPrime a r * veluXn a r x * (x - r) ^ 2 +
          bPrime a b r * (x - r) ^ 3) := by
  unfold veluYn veluXn aPrime bPrime tval
  grind

/-- **T-8986 target theorem `ECDLP.R386.H1`**: packaged Velu 2-isogeny
cleared-denominator curve preservation over any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] :
    ∀ a b r x y : R,
      r ^ 3 + a * r + b = 0 →
      y ^ 2 = x ^ 3 + a * x + b →
      (veluYn a r x y) ^ 2 =
        (x - r) *
          ((veluXn a r x) ^ 3 +
            aPrime a r * veluXn a r x * (x - r) ^ 2 +
            bPrime a b r * (x - r) ^ 3) :=
  fun a b r x y hr hE => curve_preservation a b r x y hr hE

end ECDLP.R386
