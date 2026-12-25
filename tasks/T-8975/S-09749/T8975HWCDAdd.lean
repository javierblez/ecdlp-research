import Mathlib.Tactic

/-!
# T-8975 (`ECDLP.R385.H1`): HWCD extended addition `add-2008-hwcd`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R385`.

For extended twisted Edwards curves
`a X^2 + Y^2 = Z^2 + d T^2`, `X Y = Z T`, this file defines the generic
Hisil-Wong-Carter-Dawson unified addition `add-2008-hwcd` and proves over
any commutative ring:
- unconditional preservation of the Segre invariant `X3 Y3 = Z3 T3`;
- unconditional commutativity;
- preservation of the twisted Edwards curve equation when both inputs
  satisfy the curve equation and Segre relation.
-/

namespace ECDLP.R385

/-- Generic HWCD extended twisted Edwards unified addition
`add-2008-hwcd`, returning `(X3, Y3, Z3, T3)`. -/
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

/-- Unconditional Segre invariant preservation `X3 * Y3 = Z3 * T3`. -/
theorem segre_invariant {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) :
    let out := hwcdAdd a d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    out.1 * out.2.1 = out.2.2.1 * out.2.2.2 := by
  dsimp only [hwcdAdd]
  ring

/-- Coordinatewise commutativity of `add-2008-hwcd`. -/
theorem add_comm {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) :
    hwcdAdd a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 =
      hwcdAdd a d X2 Y2 Z2 T2 X1 Y1 Z1 T1 := by
  dsimp only [hwcdAdd]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

/-- Preservation of the extended twisted Edwards curve equation
`a X^2 + Y^2 = Z^2 + d T^2` under `add-2008-hwcd`. -/
theorem curve_preservation {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R)
    (hT1 : X1 * Y1 = Z1 * T1) (hT2 : X2 * Y2 = Z2 * T2)
    (hC1 : a * X1 ^ 2 + Y1 ^ 2 = Z1 ^ 2 + d * T1 ^ 2)
    (hC2 : a * X2 ^ 2 + Y2 ^ 2 = Z2 ^ 2 + d * T2 ^ 2) :
    let out := hwcdAdd a d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    a * out.1 ^ 2 + out.2.1 ^ 2 = out.2.2.1 ^ 2 + d * out.2.2.2 ^ 2 := by
  dsimp only [hwcdAdd]
  grind

/-- **T-8975 target theorem `ECDLP.R385.H1`**: packaged Segre invariant,
curve equation preservation, and commutativity of `add-2008-hwcd` over
any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R,
      let out := hwcdAdd a d X1 Y1 Z1 T1 X2 Y2 Z2 T2
      out.1 * out.2.1 = out.2.2.1 * out.2.2.2) ∧
    (∀ a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R,
      X1 * Y1 = Z1 * T1 → X2 * Y2 = Z2 * T2 →
      a * X1 ^ 2 + Y1 ^ 2 = Z1 ^ 2 + d * T1 ^ 2 →
      a * X2 ^ 2 + Y2 ^ 2 = Z2 ^ 2 + d * T2 ^ 2 →
      let out := hwcdAdd a d X1 Y1 Z1 T1 X2 Y2 Z2 T2
      a * out.1 ^ 2 + out.2.1 ^ 2 = out.2.2.1 ^ 2 + d * out.2.2.2 ^ 2) ∧
    (∀ a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R,
      hwcdAdd a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 =
        hwcdAdd a d X2 Y2 Z2 T2 X1 Y1 Z1 T1) :=
  ⟨segre_invariant, curve_preservation, add_comm⟩

end ECDLP.R385
