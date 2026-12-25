import Mathlib.Tactic

/-!
# T-8735 (`ECDLP.R409J0.H2`): RCB Algorithm 9 complete doubling and equivalence with Algorithm 7

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R409J0`.

For `j = 0` short Weierstrass curves `Y^2 Z = X^3 + b Z^3`:
- RCB Algorithm 7 complete projective addition (`rcbAlg7`) and closed forms;
- RCB Algorithm 9 complete doubling
  `X2 = 2*X*Y*(Y^2 - 9*b*Z^2)`,
  `Y2 = Y^4 + 18*b*Y^2*Z^2 - 27*b^2*Z^4`,
  `Z2 = 8*Y^3*Z`;
- `rcbAlg9_curve_identity` proves the exact factorization of
  `Y2^2*Z2 - (X2^3 + b*Z2^3) = 8*Y^3*(Y^2 - 9*b*Z^2)^3*(Y^2*Z - X^3 - b*Z^3)`;
- `rcbAlg9_preserves_curve` derives `Y2^2*Z2 = X2^3 + b*Z2^3` on the curve;
- `rcbAlg7_eq_rcbAlg9_on_double` proves `rcbAlg7 b X Y Z X Y Z` equals
  Algorithm 9 on the curve;
- `H2` packages curve preservation and Algorithm 7/9 equivalence.
-/

namespace ECDLP.R409J0

/-- Straight-line RCB Algorithm 7 complete projective addition for `a = 0`. -/
def rcbAlg7 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let y3_0 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let t0_1 := (t0 + t0) + t0
  let t2_1 := b3 * t2
  let z3_0 := t1 + t2_1
  let t1_1 := t1 - t2_1
  let y3_1 := b3 * y3_0
  let x3 := t3 * t1_1 - t4 * y3_1
  let y3 := t1_1 * z3_0 + y3_1 * t0_1
  let z3 := z3_0 * t4 + t0_1 * t3
  (x3, y3, z3)

/-- RCB Algorithm 9 complete doubling x-coordinate numerator. -/
def rcbDblX {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2)

/-- RCB Algorithm 9 complete doubling y-coordinate numerator. -/
def rcbDblY {R : Type*} [CommRing R] (b _X Y Z : R) : R :=
  Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4

/-- RCB Algorithm 9 complete doubling z-coordinate. -/
def rcbDblZ {R : Type*} [CommRing R] (_b _X Y Z : R) : R :=
  8 * Y ^ 3 * Z

/-- Exact curve-difference factorization for RCB Algorithm 9. -/
theorem rcbAlg9_curve_identity {R : Type*} [CommRing R] (b X Y Z : R) :
    (rcbDblY b X Y Z) ^ 2 * rcbDblZ b X Y Z -
        ((rcbDblX b X Y Z) ^ 3 + b * (rcbDblZ b X Y Z) ^ 3) =
      8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 *
        (Y ^ 2 * Z - X ^ 3 - b * Z ^ 3) := by
  unfold rcbDblX rcbDblY rcbDblZ
  ring

/-- RCB Algorithm 9 preserves `Y^2 Z = X^3 + b Z^3` identically on the curve. -/
theorem rcbAlg9_preserves_curve {R : Type*} [CommRing R] (b X Y Z : R)
    (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    (rcbDblY b X Y Z) ^ 2 * rcbDblZ b X Y Z =
      (rcbDblX b X Y Z) ^ 3 + b * (rcbDblZ b X Y Z) ^ 3 := by
  have hid := rcbAlg9_curve_identity b X Y Z
  have hz : Y ^ 2 * Z - X ^ 3 - b * Z ^ 3 = 0 := by rw [hE]; ring
  rw [hz, mul_zero] at hid
  exact sub_eq_zero.mp hid

/-- Closed-form RCB Algorithm 7 x-coordinate. -/
def rcbX3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (X1 * Y2 + X2 * Y1) * (Y1 * Y2 - 3 * b * Z1 * Z2) -
    3 * b * (Y1 * Z2 + Y2 * Z1) * (X1 * Z2 + X2 * Z1)

/-- Closed-form RCB Algorithm 7 y-coordinate. -/
def rcbY3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
    9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)

/-- Closed-form RCB Algorithm 7 z-coordinate. -/
def rcbZ3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
    3 * X1 * X2 * (X1 * Y2 + X2 * Y1)

/-- Straight-line RCB Algorithm 7 equals the closed-form projective formulas. -/
theorem rcbAlg7_eq_closed_form {R : Type*} [CommRing R]
    (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2 =
      (rcbX3 b X1 Y1 Z1 X2 Y2 Z2,
       rcbY3 b X1 Y1 Z1 X2 Y2 Z2,
       rcbZ3 b X1 Y1 Z1 X2 Y2 Z2) := by
  dsimp only [rcbAlg7, rcbX3, rcbY3, rcbZ3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Algorithm 7 on `(P,P)` coincides with Algorithm 9 on the curve. -/
theorem rcbAlg7_eq_rcbAlg9_on_double {R : Type*} [CommRing R]
    (b X Y Z : R) (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    rcbAlg7 b X Y Z X Y Z =
      (rcbDblX b X Y Z, rcbDblY b X Y Z, rcbDblZ b X Y Z) := by
  dsimp only [rcbAlg7, rcbDblX, rcbDblY, rcbDblZ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · linear_combination -18 * b * Z * hE
  · linear_combination -6 * Y * hE

/-- **T-8735 target theorem `ECDLP.R409J0.H2`**: RCB Algorithm 9 preserves
`E_b` and matches RCB Algorithm 7 on `(P,P)`. -/
theorem H2 {R : Type*} [CommRing R] (b X Y Z : R)
    (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    ((rcbDblY b X Y Z) ^ 2 * rcbDblZ b X Y Z =
        (rcbDblX b X Y Z) ^ 3 + b * (rcbDblZ b X Y Z) ^ 3) ∧
      rcbAlg7 b X Y Z X Y Z =
        (rcbDblX b X Y Z, rcbDblY b X Y Z, rcbDblZ b X Y Z) := by
  exact ⟨rcbAlg9_preserves_curve b X Y Z hE,
    rcbAlg7_eq_rcbAlg9_on_double b X Y Z hE⟩

end ECDLP.R409J0
