import Mathlib.Tactic

/-!
# T-8976 (`ECDLP.R385.H2`): HWCD d-independent extended doubling

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R385`.

Defines generic HWCD extended addition `add-2008-hwcd` and the
d-independent doubling `dbl-2008-hwcd` over any commutative ring.  Proves
that on an extended twisted Edwards point (`X Y = Z T` and
`a X^2 + Y^2 = Z^2 + d T^2`), `dbl-2008-hwcd` equals
`-add-2008-hwcd(P, P)` coordinatewise (hence the same projective point),
and preserves the twisted Edwards curve equation.
-/

namespace ECDLP.R385

/-- Generic HWCD extended twisted Edwards unified addition. -/
def hwcdAdd {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) : R × R × R × R :=
  let A := X1 * X2
  let B := Y1 * Y2
  let C := d * T1 * T2
  let D := Z1 * Z2
  let E := (X1 + Y1) * (X2 + Y2) - A - B
  let F := D - C
  let G := D + C
  let H := B - a * A
  (E * F, G * H, F * G, E * H)

/-- HWCD d-independent extended doubling `dbl-2008-hwcd`. -/
def hwcdDbl {R : Type*} [CommRing R] (a X Y Z : R) : R × R × R × R :=
  let A := X ^ 2
  let B := Y ^ 2
  let C := 2 * Z ^ 2
  let D := a * A
  let E := (X + Y) ^ 2 - A - B
  let G := D + B
  let F := G - C
  let H := D - B
  (E * F, G * H, F * G, E * H)

/-- On an extended twisted Edwards point, `dbl-2008-hwcd` equals
`-add-2008-hwcd(P, P)` coordinatewise. -/
theorem dbl_eq_neg_add_self {R : Type*} [CommRing R]
    (a d X Y Z T : R)
    (_hT : X * Y = Z * T)
    (hC : a * X ^ 2 + Y ^ 2 = Z ^ 2 + d * T ^ 2) :
    let outD := hwcdDbl a X Y Z
    let outA := hwcdAdd a d X Y Z T X Y Z T
    outD.1 = -outA.1 ∧
      outD.2.1 = -outA.2.1 ∧
      outD.2.2.1 = -outA.2.2.1 ∧
      outD.2.2.2 = -outA.2.2.2 := by
  dsimp only [hwcdAdd, hwcdDbl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · grind
  · grind

/-- Preservation of the extended twisted Edwards curve equation under
`dbl-2008-hwcd`. -/
theorem dbl_curve_preservation {R : Type*} [CommRing R]
    (a d X Y Z T : R)
    (hT : X * Y = Z * T)
    (hC : a * X ^ 2 + Y ^ 2 = Z ^ 2 + d * T ^ 2) :
    let out := hwcdDbl a X Y Z
    a * out.1 ^ 2 + out.2.1 ^ 2 =
      out.2.2.1 ^ 2 + d * out.2.2.2 ^ 2 := by
  dsimp only [hwcdDbl]
  grind

/-- **T-8976 target theorem `ECDLP.R385.H2`**: coordinatewise
`dbl = -add(P,P)` and curve-equation preservation for `dbl-2008-hwcd`
over any commutative ring. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ a d X Y Z T : R, X * Y = Z * T →
      a * X ^ 2 + Y ^ 2 = Z ^ 2 + d * T ^ 2 →
      let outD := hwcdDbl a X Y Z
      let outA := hwcdAdd a d X Y Z T X Y Z T
      outD.1 = -outA.1 ∧
        outD.2.1 = -outA.2.1 ∧
        outD.2.2.1 = -outA.2.2.1 ∧
        outD.2.2.2 = -outA.2.2.2) ∧
    (∀ a d X Y Z T : R, X * Y = Z * T →
      a * X ^ 2 + Y ^ 2 = Z ^ 2 + d * T ^ 2 →
      let out := hwcdDbl a X Y Z
      a * out.1 ^ 2 + out.2.1 ^ 2 =
        out.2.2.1 ^ 2 + d * out.2.2.2 ^ 2) :=
  ⟨dbl_eq_neg_add_self, dbl_curve_preservation⟩

end ECDLP.R385
