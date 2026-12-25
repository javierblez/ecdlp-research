import Mathlib.Tactic

/-!
# T-8977 (`ECDLP.R385.H3`): Ed25519 a = -1 fast 8M addition and negation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R385`.

Defines generic HWCD extended addition `add-2008-hwcd` and the `a = -1`
fast `8M` addition `add-2008-hwcd-3`.  Over any commutative ring proves:
- `add-2008-hwcd-3` equals `4 * add-2008-hwcd` coordinatewise at `a = -1`;
- adding `(X, Y, Z, T)` to `(-X, Y, Z, -T)` on the `a = -1` curve yields
  `X3 = T3 = 0` and `Y3 = Z3`, i.e. the neutral point `(0 : 1 : 1 : 0)`.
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

/-- HWCD `a = -1` fast `8M` extended addition `add-2008-hwcd-3`. -/
def hwcdAdd3 {R : Type*} [CommRing R]
    (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) : R × R × R × R :=
  let A := (Y1 - X1) * (Y2 - X2)
  let B := (Y1 + X1) * (Y2 + X2)
  let C := 2 * d * T1 * T2
  let D := 2 * Z1 * Z2
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  (E * F, G * H, F * G, E * H)

/-- `add-2008-hwcd-3` is exactly four times `add-2008-hwcd` at `a = -1`
coordinatewise, unconditionally. -/
theorem add3_eq_four_mul_add {R : Type*} [CommRing R]
    (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) :
    let out3 := hwcdAdd3 d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    let outA := hwcdAdd (-1) d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    out3.1 = 4 * outA.1 ∧
      out3.2.1 = 4 * outA.2.1 ∧
      out3.2.2.1 = 4 * outA.2.2.1 ∧
      out3.2.2.2 = 4 * outA.2.2.2 := by
  dsimp only [hwcdAdd3, hwcdAdd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Adding `P = (X,Y,Z,T)` to `-P = (-X,Y,Z,-T)` with the `a = -1`
fast addition yields `X3 = T3 = 0` and `Y3 = Z3` on the curve
`-X^2 + Y^2 = Z^2 + d T^2`. -/
theorem neg_cancel {R : Type*} [CommRing R]
    (d X Y Z T : R)
    (hC : -X ^ 2 + Y ^ 2 = Z ^ 2 + d * T ^ 2) :
    let out := hwcdAdd3 d X Y Z T (-X) Y Z (-T)
    out.1 = 0 ∧ out.2.2.2 = 0 ∧ out.2.1 = out.2.2.1 := by
  dsimp only [hwcdAdd3]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · grind

/-- **T-8977 target theorem `ECDLP.R385.H3`**: packaged `4x` scaling
equivalence of `add-2008-hwcd-3` and `add-2008-hwcd` at `a = -1`, plus
exact negation cancellation to `(0 : 1 : 1 : 0)` on the curve, over any
commutative ring. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R,
      let out3 := hwcdAdd3 d X1 Y1 Z1 T1 X2 Y2 Z2 T2
      let outA := hwcdAdd (-1) d X1 Y1 Z1 T1 X2 Y2 Z2 T2
      out3.1 = 4 * outA.1 ∧
        out3.2.1 = 4 * outA.2.1 ∧
        out3.2.2.1 = 4 * outA.2.2.1 ∧
        out3.2.2.2 = 4 * outA.2.2.2) ∧
    (∀ d X Y Z T : R,
      -X ^ 2 + Y ^ 2 = Z ^ 2 + d * T ^ 2 →
      let out := hwcdAdd3 d X Y Z T (-X) Y Z (-T)
      out.1 = 0 ∧ out.2.2.2 = 0 ∧ out.2.1 = out.2.2.1) :=
  ⟨add3_eq_four_mul_add, neg_cancel⟩

end ECDLP.R385
