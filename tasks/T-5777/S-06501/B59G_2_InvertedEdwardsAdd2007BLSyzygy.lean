import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B59G_2

def invEdAdd {R : Type*} [CommRing R] (d X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let A := Z1 * Z2
  let B := d * A ^ 2
  let C := X1 * X2
  let D := Y1 * Y2
  let E := C * D
  let H := C - D
  let I := X1 * Y2 + Y1 * X2
  ((E + B) * H, (E - B) * I, A * H * I)

/-- Bernstein-Lange (2007) Inverted Edwards Full Addition `add-2007-bl` (`9M+1S+1d`) on
    `(X^2 + Y^2)*Z^2 = X^2*Y^2 + d*Z^4` over ANY `CommRing R`:
    Exact Pure-`CommRing` Curve Syzygy `E3 = H^2*I^2*(M1*E1 + M2*E2)`, Bihomogeneity, Commutativity & Negation. -/
theorem inverted_edwards_add2007bl_syzygy {R : Type*} [CommRing R]
    (d X1 Y1 Z1 X2 Y2 Z2 c1 c2 : R) :
    let (X3, Y3, Z3) := invEdAdd d X1 Y1 Z1 X2 Y2 Z2
    let A := Z1 * Z2
    let B := d * A ^ 2
    let C := X1 * X2
    let D := Y1 * Y2
    let E := C * D
    let H := C - D
    let I := X1 * Y2 + Y1 * X2
    let L1 := (X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2
    let S1 := X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4
    let E1 := L1 - S1
    let L2 := (X2 ^ 2 + Y2 ^ 2) * Z2 ^ 2
    let S2 := X2 ^ 2 * Y2 ^ 2 + d * Z2 ^ 4
    let E2 := L2 - S2
    ((X3 ^ 2 + Y3 ^ 2) * Z3 ^ 2 - X3 ^ 2 * Y3 ^ 2 - d * Z3 ^ 4 =
      H ^ 2 * I ^ 2 *
        (((E ^ 2 + B ^ 2) * L2 - d * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 4 * (L1 + S1)) * E1 +
         ((E ^ 2 + B ^ 2) * S1 - d * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 4 * (L2 + S2)) * E2)) ∧
    (invEdAdd d (c1 * X1) (c1 * Y1) (c1 * Z1) (c2 * X2) (c2 * Y2) (c2 * Z2) =
      (c1 ^ 3 * c2 ^ 3 * X3, c1 ^ 3 * c2 ^ 3 * Y3, c1 ^ 3 * c2 ^ 3 * Z3)) ∧
    (invEdAdd d X2 Y2 Z2 X1 Y1 Z1 = (X3, Y3, Z3)) ∧
    (invEdAdd d (-X1) Y1 Z1 (-X2) Y2 Z2 = (X3, -Y3, -Z3)) := by
  unfold invEdAdd; dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B59G_2
