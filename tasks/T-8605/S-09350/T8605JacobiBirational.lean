import Mathlib.Tactic

/-!
# T-8605 (`ECDLP.R377.H3`): degree-1 birational map from Jacobi intersection to Legendre form

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R377`.  For Jacobi intersection coordinates
`s^2 + c^2 = 1`, `k*s^2 + d^2 = 1`, with `X = d + 1`, `Z = 1 - c`,
`Y = (d + 1)(d + c)`, proves over any commutative ring:
`Z * Y^2 = s^2 * X * (X - Z) * (X - k*Z)`.
-/

namespace ECDLP.R377

/-- Core birational map polynomial identity. -/
theorem jacobi_to_legendre {R : Type*} [CommRing R] (s c d k : R)
    (hs : s ^ 2 + c ^ 2 = 1)
    (hd : k * s ^ 2 + d ^ 2 = 1) :
    let X : R := d + 1
    let Z : R := 1 - c
    let Y : R := (d + 1) * (d + c)
    Z * Y ^ 2 = s ^ 2 * X * (X - Z) * (X - k * Z) := by
  intro X Z Y
  dsimp only [X, Z, Y]
  linear_combination
    (-(d + 1) ^ 2 * (d + c)) * hs + ((1 - c) * (d + 1) * (d + c)) * hd

/-- Cleared-denominator form of the Jacobi-to-Legendre identity. -/
theorem jacobi_to_legendre_cleared {R : Type*} [CommRing R] (s c d k : R)
    (hs : s ^ 2 + c ^ 2 = 1)
    (hd : k * s ^ 2 + d ^ 2 = 1) :
    (1 - c) * ((d + 1) * (d + c)) ^ 2 =
      s ^ 2 * (d + 1) * ((d + 1) - (1 - c)) *
        ((d + 1) - k * (1 - c)) := by
  have h := jacobi_to_legendre s c d k hs hd
  simpa using h

/-- **T-8605 target theorem `ECDLP.R377.H3`**: packaged Jacobi-intersection
to Legendre birational curve equation. -/
theorem H3 {R : Type*} [CommRing R] (s c d k : R)
    (hs : s ^ 2 + c ^ 2 = 1)
    (hd : k * s ^ 2 + d ^ 2 = 1) :
    (let X : R := d + 1
     let Z : R := 1 - c
     let Y : R := (d + 1) * (d + c)
     Z * Y ^ 2 = s ^ 2 * X * (X - Z) * (X - k * Z)) :=
  jacobi_to_legendre s c d k hs hd

end ECDLP.R377
